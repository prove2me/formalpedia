-- Prove2me | solution 1 for WernerNondistill.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:45:33.249798+00:00
-- url     : https://prove2.me/submissions/292e7a1c-bfdd-4126-b4fe-b420d3b686c8

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm

open Matrix

open WernerNondistill

namespace L81aux

section general

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Take the copies in `J` from `a` and the others from `b`. -/
def mix (J : Finset κ) (a b : ∀ i, ι i) : ∀ i, ι i := fun i => if i ∈ J then a i else b i

lemma merge_mix (J : Finset κ) (z z' : ∀ i : {i // i ∈ J}, ι i) (x y : ∀ i : {i // i ∉ J}, ι i) :
    mix J (merge J z x) (merge J z' y) = merge J z y := by
  funext i
  by_cases h : i ∈ J <;> simp [mix, merge, h]

lemma merge_symm (J : Finset κ) (z : ∀ i : {i // i ∈ J}, ι i) (x : ∀ i : {i // i ∉ J}, ι i) :
    merge J z x = (Equiv.piEquivPiSubtypeProd (· ∈ J) ι).symm (z, x) := rfl

/-- The squared Hilbert–Schmidt norm of a partial trace as a sum over pairs of configurations. -/
lemma frobSq_ptrace (J : Finset κ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) :
    ((frobSq (ptraceJ J C) : ℝ) : ℂ) =
      ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) := by
  have hn : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * star w := by
    intro w
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  set e := Equiv.piEquivPiSubtypeProd (· ∈ J) ι with he
  set G : (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∉ J}, ι i) → (∀ i : {i // i ∈ J}, ι i) →
      (∀ i : {i // i ∈ J}, ι i) → ℂ :=
    fun x y z z' => C (merge J z x) (merge J z y) * star (C (merge J z' x) (merge J z' y)) with hG
  have hL : ((frobSq (ptraceJ J C) : ℝ) : ℂ) = ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' := by
    unfold frobSq ptraceJ
    simp only [Complex.ofReal_sum, hn, Matrix.of_apply, star_sum, Finset.sum_mul, Finset.mul_sum,
      hG]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => Finset.sum_comm
  have hR : ∑ a, ∑ b, C a (mix J a b) * star (C (mix J b a) b) =
      ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := by
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun x _ => ?_
    rw [← Fintype.sum_equiv e.symm _ _ (fun _ => rfl)]
    simp only [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun z' _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← merge_symm, ← merge_symm, merge_mix, merge_mix]
  rw [hL, hR]
  calc ∑ x, ∑ y, ∑ z, ∑ z', G x y z z' = ∑ x, ∑ z, ∑ y, ∑ z', G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_comm
    _ = ∑ x, ∑ z, ∑ z', ∑ y, G x y z z' :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ z, ∑ x, ∑ z', ∑ y, G x y z z' := Finset.sum_comm

end general

section swap

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ι : κ → Type*} [∀ i, Fintype (ι i)]
  [∀ i, DecidableEq (ι i)]

/-- Swap the copies in `J` between the two configurations of a pair. -/
def sw (J : Finset κ) (p : (∀ i, ι i) × (∀ i, ι i)) : (∀ i, ι i) × (∀ i, ι i) :=
  (mix J p.2 p.1, mix J p.1 p.2)

lemma sw_sw (J : Finset κ) (p : (∀ i, ι i) × (∀ i, ι i)) : sw J (sw J p) = p := by
  obtain ⟨a, b⟩ := p
  simp only [sw, Prod.mk.injEq]
  constructor <;> funext i <;> by_cases h : i ∈ J <;> simp [mix, h]

lemma sw_comp (J J' : Finset κ) (p : (∀ i, ι i) × (∀ i, ι i)) :
    sw J' (sw J p) = sw (symmDiff J J') p := by
  obtain ⟨a, b⟩ := p
  simp only [sw, Prod.mk.injEq]
  constructor <;> funext i <;> by_cases h : i ∈ J <;> by_cases h' : i ∈ J' <;>
    simp [mix, h, h', Finset.mem_symmDiff]

lemma sum_sw (J : Finset κ) (f : (∀ i, ι i) × (∀ i, ι i) → ℂ) :
    ∑ p, f (sw J p) = ∑ p, f p :=
  Fintype.sum_equiv (Function.Involutive.toPerm (sw J) (sw_sw J)) _ _ (fun _ => rfl)

/-- `S(J) = ⟨Φ, Φ ∘ s_J⟩`. -/
noncomputable def S (Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ) (J : Finset κ) : ℂ :=
  ∑ p, Φ p * star (Φ (sw J p))

/-- Characters of the swap group. -/
def eps (T J : Finset κ) : ℂ := ∏ i ∈ T, (if i ∈ J then -1 else 1)

lemma eps_mul (T J J' : Finset κ) : eps T J * eps T J' = eps T (symmDiff J J') := by
  unfold eps
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ J <;> by_cases h' : i ∈ J' <;> simp [h, h', Finset.mem_symmDiff]

/-- `Ψ_T = Σ_J ε_T(J) Φ ∘ s_J` (unnormalized projection onto a joint eigenspace). -/
noncomputable def Psi (Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ) (T : Finset κ)
    (p : (∀ i, ι i) × (∀ i, ι i)) : ℂ :=
  ∑ J : Finset κ, eps T J * Φ (sw J p)

lemma star_eps (T J : Finset κ) : star (eps T J) = eps T J := by
  unfold eps
  rw [star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

lemma norm_Psi (Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ) (T : Finset κ) :
    ∑ p, Psi Φ T p * star (Psi Φ T p) =
      (2 : ℂ) ^ Fintype.card κ * ∑ K : Finset κ, eps T K * S Φ K := by
  have h1 : ∀ J J' : Finset κ, ∑ p, Φ (sw J p) * star (Φ (sw J' p)) = S Φ (symmDiff J J') := by
    intro J J'
    have h := sum_sw J (fun q => Φ q * star (Φ (sw J' (sw J q))))
    simp only [sw_sw] at h
    rw [h]
    unfold S
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [sw_comp]
  calc ∑ p, Psi Φ T p * star (Psi Φ T p)
      = ∑ J : Finset κ, ∑ J' : Finset κ, eps T J * eps T J' *
          ∑ p, Φ (sw J p) * star (Φ (sw J' p)) := by
        simp only [Psi, star_sum, star_mul', star_eps, Finset.sum_mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun J' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
    _ = ∑ J : Finset κ, ∑ J' : Finset κ, eps T (symmDiff J J') * S Φ (symmDiff J J') := by
        simp only [h1, eps_mul]
    _ = ∑ _J : Finset κ, ∑ K : Finset κ, eps T K * S Φ K := by
        refine Finset.sum_congr rfl fun J _ => ?_
        exact Fintype.sum_equiv
          { toFun := fun J' => symmDiff J J', invFun := fun K => symmDiff J K,
            left_inv := fun J' => symmDiff_symmDiff_cancel_left J J',
            right_inv := fun K => symmDiff_symmDiff_cancel_left J K } _ _ (fun _ => rfl)
    _ = (2 : ℂ) ^ Fintype.card κ * ∑ K : Finset κ, eps T K * S Φ K := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset, nsmul_eq_mul]
        push_cast; ring

/-- Weights `w_T = (1-α)^{|T|} (1+α)^{n-|T|}`. -/
noncomputable def wt (α : ℝ) (T : Finset κ) : ℝ := (∏ _i ∈ T, (1 - α)) * ∏ _i ∈ Finset.univ \ T, (1 + α)

lemma wt_nonneg (α : ℝ) (h1 : -1 ≤ α) (h2 : α ≤ 1) (T : Finset κ) : 0 ≤ wt α T := by
  unfold wt
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => by linarith)
    (Finset.prod_nonneg fun _ _ => by linarith)

lemma weights (α : ℝ) (K : Finset κ) :
    ∑ T : Finset κ, ((wt α T : ℝ) : ℂ) * eps T K = (2 : ℂ) ^ Fintype.card κ * (α : ℂ) ^ K.card := by
  have h : ∀ T : Finset κ, ((wt α T : ℝ) : ℂ) * eps T K =
      (∏ i ∈ T, ((1 - α : ℝ) : ℂ) * (if i ∈ K then -1 else 1)) *
        ∏ i ∈ Finset.univ \ T, ((1 + α : ℝ) : ℂ) := by
    intro T
    unfold wt eps
    push_cast
    rw [Finset.prod_mul_distrib]
    ring
  simp only [h]
  rw [← Finset.powerset_univ, ← Finset.prod_add]
  have h2 : ∀ i, ((1 - α : ℝ) : ℂ) * (if i ∈ K then -1 else 1) + ((1 + α : ℝ) : ℂ) =
      2 * (if i ∈ K then (α : ℂ) else 1) := by
    intro i
    split_ifs <;> push_cast <;> ring
  simp only [h2, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]

lemma main_identity (α : ℝ) (Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ) :
    (4 : ℂ) ^ Fintype.card κ * ∑ K : Finset κ, (α : ℂ) ^ K.card * S Φ K =
      ∑ T : Finset κ, ((wt α T : ℝ) : ℂ) * ∑ p, Psi Φ T p * star (Psi Φ T p) := by
  simp only [norm_Psi, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K _ => ?_
  have hw := weights α K
  calc (4 : ℂ) ^ Fintype.card κ * ((α : ℂ) ^ K.card * S Φ K)
      = (2 : ℂ) ^ Fintype.card κ * (((2 : ℂ) ^ Fintype.card κ * (α : ℂ) ^ K.card) * S Φ K) := by
        rw [show (4 : ℂ) = 2 * 2 by norm_num, mul_pow]; ring
    _ = (2 : ℂ) ^ Fintype.card κ * ((∑ T : Finset κ, ((wt α T : ℝ) : ℂ) * eps T K) * S Φ K) := by
        rw [hw]
    _ = ∑ T : Finset κ, ((wt α T : ℝ) : ℂ) * ((2 : ℂ) ^ Fintype.card κ * (eps T K * S Φ K)) := by
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun T _ => ?_
        ring

lemma rank_one_form (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 1) :
    ∃ u w : (∀ i, ι i) → ℂ, ∀ x y, C x y = u x * w y := by
  unfold Matrix.rank at hC
  obtain ⟨v, hv⟩ := finrank_le_one_iff.mp hC
  choose c hc using fun y : (∀ i, ι i) =>
    hv ⟨C.mulVecLin (Pi.single y 1), LinearMap.mem_range_self _ _⟩
  refine ⟨fun x => (v : (∀ i, ι i) → ℂ) x, c, fun x y => ?_⟩
  have h := congrArg (fun w : LinearMap.range C.mulVecLin => (w : (∀ i, ι i) → ℂ) x) (hc y)
  simp only [Submodule.coe_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply] at h
  rw [mul_comm, h]
  simp [Matrix.mulVec, dotProduct, Pi.single_apply]

lemma qForm_eq (α : ℝ) (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (u w : (∀ i, ι i) → ℂ)
    (hC : ∀ x y, C x y = u x * w y) :
    ((qForm α C : ℝ) : ℂ) = ∑ K : Finset κ, (α : ℂ) ^ K.card *
      S (fun p => u p.1 * star (w p.2)) K := by
  unfold qForm
  push_cast
  simp only [frobSq_ptrace]
  refine Finset.sum_congr rfl fun K _ => ?_
  congr 1
  unfold S
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  simp only [hC, sw, star_mul', star_star]
  ring

end swap

end L81aux

open L81aux in
/-- **Lemma 8.1** (rank-one witnesses). For `k ≥ 1`, `α ∈ [−1, 1]` and `C ∈ L(H1 ⊗ ⋯ ⊗ Hk)` of rank
at most one, `q_k(α, C) ≥ 0`. -/
theorem solution (k : ℕ) (hk : 1 ≤ k) {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (α : ℝ) (hα1 : -1 ≤ α) (hα2 : α ≤ 1)
    (C : Matrix (∀ i, ι i) (∀ i, ι i) ℂ) (hC : C.rank ≤ 1) : 0 ≤ qForm α C := by
  obtain ⟨u, w, huw⟩ := rank_one_form C hC
  set Φ : (∀ i, ι i) × (∀ i, ι i) → ℂ := fun p => u p.1 * star (w p.2) with hΦ
  have hq := qForm_eq α C u w huw
  have hm := main_identity (κ := Fin k) α Φ
  rw [← hq] at hm
  have hn : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    intro z
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [hn] at hm
  have hreal : (4 : ℝ) ^ Fintype.card (Fin k) * qForm α C =
      ∑ T : Finset (Fin k), wt α T * ∑ p, ‖Psi Φ T p‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast at hm ⊢
    rw [hm]
  have hnn : 0 ≤ ∑ T : Finset (Fin k), wt α T * ∑ p, ‖Psi Φ T p‖ ^ 2 :=
    Finset.sum_nonneg fun T _ => mul_nonneg (wt_nonneg α hα1 hα2 T)
      (Finset.sum_nonneg fun p _ => sq_nonneg _)
  rw [← hreal] at hnn
  have h4 : (0 : ℝ) < 4 ^ Fintype.card (Fin k) := by positivity
  by_contra hneg
  push Not at hneg
  have := mul_neg_of_pos_of_neg h4 hneg
  linarith
