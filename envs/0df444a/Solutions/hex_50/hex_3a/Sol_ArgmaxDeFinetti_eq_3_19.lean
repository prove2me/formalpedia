-- Prove2me | solution 1 for ArgmaxDeFinetti.eq_3_19
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T10:09:33.10448+00:00
-- url     : https://prove2.me/submissions/7a4447c0-99a5-4c6c-9d2f-5a0b654fe087

import Mathlib
import Definitions.hex_f9.hex_db.Def_ArgmaxDeFinetti_vnorm
import Definitions.hex_68.hex_fd.Def_ArgmaxDeFinetti_IsSym
import Definitions.hex_ef.hex_6d.Def_ArgmaxDeFinetti_liftN
import Definitions.hex_29.hex_33.Def_ArgmaxDeFinetti_IsSymWitness
import Definitions.hex_d9.hex_6d.Def_ArgmaxDeFinetti_lamMaxSym
import Definitions.hex_44.hex_24.Def_ArgmaxDeFinetti_etaU

set_option autoImplicit false

open Matrix

namespace ArgmaxDeFinetti

lemma permOp_mulVec {n d : ℕ} (π : Equiv.Perm (Fin n)) (ψ : Vec n d) (x : Fin n → Fin d) :
    (OptimalSpectrum.Entangled.permOp (ι := Fin d) π *ᵥ ψ) x = ψ (x ∘ π) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (x ∘ π)]
  · have : (x ∘ π) ∘ π.symm = x := by funext k; simp
    simp [OptimalSpectrum.Entangled.permOp, this]
  · intro y _ hy
    simp only [OptimalSpectrum.Entangled.permOp, of_apply]
    rw [if_neg, zero_mul]
    rintro rfl
    apply hy
    funext k
    simp
  · simp

lemma isSym_iff {n d : ℕ} (ψ : Vec n d) :
    IsSym ψ ↔ ∀ (π : Equiv.Perm (Fin n)) (x : Fin n → Fin d), ψ (x ∘ π) = ψ x := by
  unfold IsSym
  constructor
  · intro h π x
    rw [← permOp_mulVec π ψ x, h π]
  · intro h π
    funext x
    rw [permOp_mulVec, h]

/-- Precomposition with a permutation, as an equivalence of index tuples. -/
def precomp {N d : ℕ} (σ : Equiv.Perm (Fin N)) : (Fin N → Fin d) ≃ (Fin N → Fin d) where
  toFun a := a ∘ σ
  invFun a := a ∘ σ.symm
  left_inv a := by funext k; simp
  right_inv a := by funext k; simp

lemma siteOp_perm {N d : ℕ} (M : Op 2 d) (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (a b : Fin N → Fin d) :
    siteOp M (σ i) (σ j) a b = siteOp M i j (a ∘ σ) (b ∘ σ) := by
  unfold siteOp
  congr 1
  rw [Finset.prod_filter, Finset.prod_filter, ← Equiv.prod_comp σ]
  refine Finset.prod_congr rfl fun k _ => ?_
  simp only [Function.comp_apply, σ.injective.ne_iff]

lemma tensorPow_sym {N d : ℕ} (u : Fin d → ℂ) (π : Equiv.Perm (Fin N)) (x : Fin N → Fin d) :
    tensorPow u N (x ∘ π) = tensorPow u N x :=
  Equiv.prod_comp π (fun k => u (x k))

/-- `(S_{σi,σj} ψ)(a) = (S_{ij} ψ)(a ∘ σ)` for symmetric `ψ`. -/
lemma siteOp_mulVec_perm {N d : ℕ} (M : Op 2 d) (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (ψ : Vec N d) (hψ : ∀ (π : Equiv.Perm (Fin N)) x, ψ (x ∘ π) = ψ x) (a : Fin N → Fin d) :
    (siteOp M (σ i) (σ j) *ᵥ ψ) a = (siteOp M i j *ᵥ ψ) (a ∘ σ) := by
  simp only [Matrix.mulVec, dotProduct, siteOp_perm]
  rw [← Equiv.sum_comp (precomp (d := d) σ.symm)]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [precomp, Equiv.coe_fn_mk]
  have : (b ∘ ⇑σ.symm) ∘ ⇑σ = b := by funext k; simp
  rw [this, hψ]

lemma vinner_siteOp_perm {N d : ℕ} (M : Op 2 d) (σ : Equiv.Perm (Fin N)) (i j : Fin N)
    (x ψ : Vec N d) (hx : ∀ (π : Equiv.Perm (Fin N)) y, x (y ∘ π) = x y)
    (hψ : ∀ (π : Equiv.Perm (Fin N)) y, ψ (y ∘ π) = ψ y) :
    vinner x (siteOp M (σ i) (σ j) *ᵥ ψ) = vinner x (siteOp M i j *ᵥ ψ) := by
  unfold vinner
  simp only [siteOp_mulVec_perm M σ i j ψ hψ]
  rw [← Equiv.sum_comp (precomp (d := d) σ.symm)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [precomp, Equiv.coe_fn_mk]
  have : (a ∘ ⇑σ.symm) ∘ ⇑σ = a := by funext k; simp
  rw [this, hx]

lemma exists_perm_01 {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin N), σ ⟨0, by omega⟩ = i ∧ σ ⟨1, by omega⟩ = j := by
  set z : Fin N := ⟨0, by omega⟩
  set o : Fin N := ⟨1, by omega⟩
  have hzo : z ≠ o := by simp [z, o, Fin.ext_iff]
  set τ := Equiv.swap z i
  have hτo : τ o ≠ i := by
    intro h
    have : o = τ.symm i := by rw [← h]; simp
    rw [Equiv.symm_swap, Equiv.swap_apply_right] at this
    exact hzo this.symm
  refine ⟨Equiv.swap (τ o) j * τ, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, show τ z = i from Equiv.swap_apply_left z i,
      Equiv.swap_apply_of_ne_of_ne (Ne.symm hτo) hij]
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

lemma vinner_add_right {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    vinner x (y + z) = vinner x y + vinner x z := by
  simp [vinner, mul_add, Finset.sum_add_distrib]

lemma vinner_smul_right {ι : Type} [Fintype ι] (c : ℂ) (x y : ι → ℂ) :
    vinner x (c • y) = c * vinner x y := by
  simp only [vinner, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma vinner_sum_right {ι κ : Type} [Fintype ι] (s : Finset κ) (x : ι → ℂ) (y : κ → ι → ℂ) :
    vinner x (∑ p ∈ s, y p) = ∑ p ∈ s, vinner x (y p) := by
  simp only [vinner, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma sum_mulVec' {ι κ : Type} [Fintype ι] (s : Finset κ) (A : κ → Matrix ι ι ℂ) (v : ι → ℂ) :
    (∑ p ∈ s, A p) *ᵥ v = ∑ p ∈ s, A p *ᵥ v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

/-- The pairs `i < j` in `Fin N`. -/
def pairs (N : ℕ) : Finset (Fin N × Fin N) := Finset.univ.filter fun p => p.1 < p.2

lemma card_pairs (N : ℕ) : (pairs N).card = N.choose 2 := by
  have h1 : (pairs N).card = ∑ j : Fin N, (Finset.univ.filter fun i : Fin N => i < j).card := by
    rw [pairs, Finset.card_filter, Fintype.sum_prod_type, Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => (Finset.card_filter _ _).symm
  have h2 : ∀ j : Fin N, (Finset.univ.filter fun i : Fin N => i < j).card = j.val := by
    intro j
    rw [show (Finset.univ.filter fun i : Fin N => i < j) = Finset.Iio j by ext; simp]
    exact Fin.card_Iio j
  rw [h1, Finset.sum_congr rfl fun j _ => h2 j, Fin.sum_univ_eq_sum_range (fun i => i) N,
    Nat.choose_two_right, ← Finset.sum_range_id_mul_two, Nat.mul_div_cancel _ two_pos]

lemma liftN_eq (N : ℕ) {d : ℕ} (M : Op 2 d) :
    liftN N M = ((N.choose 2 : ℂ))⁻¹ • ∑ p ∈ pairs N, siteOp M p.1 p.2 := rfl

/-- Part 1 of (3.19). -/
lemma part_A {m d : ℕ} (M : Op 2 d) (ψ : Vec (2 + m) d) (hψ : IsSym ψ) (u : Fin d → ℂ) :
    vinner (tensorPow u (2 + m)) (liftN (2 + m) M *ᵥ ψ) =
      vinner (tensorPow u (2 + m)) (siteOp M ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ ψ) := by
  rw [isSym_iff] at hψ
  rw [liftN_eq, Matrix.smul_mulVec, sum_mulVec', vinner_smul_right, vinner_sum_right]
  have hconst : ∀ p ∈ pairs (2 + m), vinner (tensorPow u (2 + m)) (siteOp M p.1 p.2 *ᵥ ψ) =
      vinner (tensorPow u (2 + m)) (siteOp M ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ ψ) := by
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.1 hp).2
    obtain ⟨σ, h0, h1⟩ := exists_perm_01 (by omega) p.1 p.2 hlt.ne
    rw [← h0, ← h1]
    exact vinner_siteOp_perm M σ _ _ _ ψ (tensorPow_sym u) hψ
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, card_pairs, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀, one_mul]
  exact Nat.cast_ne_zero.2 (Nat.choose_pos (by omega)).ne'


lemma sum_append {m d : ℕ} (f : (Fin (2 + m) → Fin d) → ℂ) :
    ∑ a, f a = ∑ a2 : Fin 2 → Fin d, ∑ c : Fin m → Fin d, f (Fin.append a2 c) := by
  let e : (Fin 2 → Fin d) × (Fin m → Fin d) ≃ (Fin (2 + m) → Fin d) :=
    { toFun := fun p => Fin.append p.1 p.2
      invFun := fun a => (fun i => a (Fin.castAdd m i), fun j => a (Fin.natAdd 2 j))
      left_inv := fun p => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right]
      right_inv := fun a => Fin.append_castAdd_natAdd }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  rfl

lemma vec2_append {m d : ℕ} (a2 : Fin 2 → Fin d) (c : Fin m → Fin d) :
    ![Fin.append a2 c ⟨0, by omega⟩, Fin.append a2 c ⟨1, by omega⟩] = a2 := by
  rw [show (⟨0, by omega⟩ : Fin (2 + m)) = Fin.castAdd m (0 : Fin 2) from rfl,
    show (⟨1, by omega⟩ : Fin (2 + m)) = Fin.castAdd m (1 : Fin 2) from rfl,
    Fin.append_left, Fin.append_left]
  funext i
  fin_cases i <;> rfl

lemma siteOp01_append {m d : ℕ} (M : Op 2 d) (a2 b2 : Fin 2 → Fin d) (c c' : Fin m → Fin d) :
    siteOp M ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.append a2 c) (Fin.append b2 c') =
      M a2 b2 * (if c = c' then 1 else 0) := by
  classical
  unfold siteOp
  rw [vec2_append, vec2_append]
  congr 1
  rw [Finset.prod_filter, Fin.prod_univ_add]
  have h1 : ∀ i : Fin 2, ¬ (Fin.castAdd m i ≠ (⟨0, by omega⟩ : Fin (2 + m)) ∧
      Fin.castAdd m i ≠ (⟨1, by omega⟩ : Fin (2 + m))) := by
    intro i
    fin_cases i
    · simp [Fin.ext_iff]
    · simp [Fin.ext_iff]
  have h2 : ∀ j : Fin m, (Fin.natAdd 2 j ≠ (⟨0, by omega⟩ : Fin (2 + m)) ∧
      Fin.natAdd 2 j ≠ (⟨1, by omega⟩ : Fin (2 + m))) := by
    intro j
    constructor <;> simp [Fin.ext_iff] <;> omega
  rw [Finset.prod_eq_one (fun i _ => if_neg (h1 i)), one_mul]
  rw [Finset.prod_congr rfl (fun j _ => by rw [if_pos (h2 j), Fin.append_right, Fin.append_right])]
  by_cases hcc : c = c'
  · subst hcc; simp
  · rw [if_neg hcc]
    obtain ⟨j, hj⟩ : ∃ j, c j ≠ c' j := by
      by_contra hn; exact hcc (funext fun j => not_not.1 fun h => hn ⟨j, h⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

lemma tensorPow_append {m d : ℕ} (u : Fin d → ℂ) (a2 : Fin 2 → Fin d) (c : Fin m → Fin d) :
    tensorPow u (2 + m) (Fin.append a2 c) = tensorPow u 2 a2 * ∏ k, u (c k) := by
  unfold tensorPow
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

/-- Part 2 of (3.19). -/
lemma part_B {m d : ℕ} (M : Op 2 d) (hM : M.IsHermitian) (ψ : Vec (2 + m) d) (u : Fin d → ℂ) :
    vinner (tensorPow u (2 + m)) (siteOp M ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ ψ) =
      vinner (M *ᵥ tensorPow u 2) (etaU u ψ) := by
  classical
  unfold vinner etaU
  simp only [Matrix.mulVec, dotProduct]
  rw [sum_append]
  simp only [sum_append (m := m) (d := d), siteOp01_append, tensorPow_append]
  have hcol : ∀ (a2 b2 : Fin 2 → Fin d) (c : Fin m → Fin d),
      ∑ c' : Fin m → Fin d, M a2 b2 * (if c = c' then 1 else 0) * ψ (Fin.append b2 c') =
        M a2 b2 * ψ (Fin.append b2 c) := by
    intro a2 b2 c
    simp only [mul_ite, ite_mul, mul_one, mul_zero, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, if_true]
  simp only [hcol]
  simp only [star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  have e1 : ∀ F : (Fin 2 → Fin d) → (Fin m → Fin d) → (Fin 2 → Fin d) → ℂ,
      ∑ a, ∑ c, ∑ b, F a c b = ∑ b, ∑ c, ∑ a, F a c b := by
    intro F
    rw [Finset.sum_comm, Finset.sum_congr rfl fun c _ => Finset.sum_comm, Finset.sum_comm]
  refine (e1 _).trans ?_
  refine Finset.sum_congr rfl fun b2 _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun a2 _ => ?_
  have hh : star (M b2 a2) = M a2 b2 := by
    have := congrFun (congrFun hM a2) b2
    simpa [Matrix.conjTranspose_apply] using this
  rw [hh, star_prod]
  ring

/-! ### Part 4: a top eigenvector on `Sym^N` -/

lemma permOp_mul_apply {d : ℕ} (π : Equiv.Perm (Fin 2)) (M : Op 2 d) (x y : Fin 2 → Fin d) :
    (OptimalSpectrum.Entangled.permOp (ι := Fin d) π * M) x y = M (x ∘ π) y := by
  have := permOp_mulVec π (fun z => M z y) x
  rw [← this]
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct]

lemma mul_permOp_apply {d : ℕ} (π : Equiv.Perm (Fin 2)) (M : Op 2 d) (x y : Fin 2 → Fin d) :
    (M * OptimalSpectrum.Entangled.permOp (ι := Fin d) π) x y = M x (y ∘ π.symm) := by
  simp only [Matrix.mul_apply, OptimalSpectrum.Entangled.permOp, of_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

lemma siteOp_comm {N d : ℕ} (M : Op 2 d) (hMw : IsSymWitness M) (i j : Fin N)
    (a b : Fin N → Fin d) : siteOp M j i a b = siteOp M i j a b := by
  obtain ⟨-, hπ⟩ := hMw
  obtain ⟨h1, h2⟩ := hπ (Equiv.swap 0 1)
  have hl : ∀ x y, M (x ∘ Equiv.swap 0 1) y = M x y := fun x y => by
    have := permOp_mul_apply (Equiv.swap 0 1) M x y
    rw [h1] at this
    exact this.symm
  have hr : ∀ x y, M x (y ∘ Equiv.swap 0 1) = M x y := fun x y => by
    have := mul_permOp_apply (Equiv.swap 0 1) M x y
    rw [h2, Equiv.symm_swap] at this
    exact this.symm
  have hv : ∀ c : Fin N → Fin d, ![c j, c i] = ![c i, c j] ∘ Equiv.swap 0 1 := by
    intro c; funext t; fin_cases t <;> simp
  unfold siteOp
  rw [hv a, hv b, hl, hr]
  congr 1
  exact Finset.prod_congr (by ext k; simp [and_comm]) fun _ _ => rfl

lemma siteOp_herm {N d : ℕ} (M : Op 2 d) (hM : M.IsHermitian) (i j : Fin N) :
    (siteOp M i j)ᴴ = siteOp M i j := by
  funext a b
  rw [Matrix.conjTranspose_apply]
  unfold siteOp
  rw [star_mul', star_prod]
  have hh : star (M ![b i, b j] ![a i, a j]) = M ![a i, a j] ![b i, b j] := by
    have := congrFun (congrFun hM ![a i, a j]) ![b i, b j]
    simpa [Matrix.conjTranspose_apply] using this
  rw [hh]
  congr 1
  refine Finset.prod_congr rfl fun k _ => ?_
  by_cases h : a k = b k
  · simp [h]
  · simp [h, Ne.symm h]

lemma liftN_herm (N : ℕ) {d : ℕ} (M : Op 2 d) (hM : M.IsHermitian) :
    (liftN N M)ᴴ = liftN N M := by
  rw [liftN_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [siteOp_herm M hM]
  congr 1
  simp

lemma vinner_herm {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (hA : Aᴴ = A) (x y : ι → ℂ) :
    vinner x (A *ᵥ y) = star (vinner y (A *ᵥ x)) := by
  have hA' : ∀ i j, star (A j i) = A i j := fun i j => by
    have := congrFun (congrFun hA i) j
    simpa [Matrix.conjTranspose_apply] using this
  simp only [vinner, Matrix.mulVec, dotProduct, star_sum, star_mul', star_star, Finset.mul_sum,
    hA']
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

lemma vinner_comm_star {ι : Type} [Fintype ι] (x y : ι → ℂ) :
    vinner x y = star (vinner y x) := by
  simp only [vinner, star_sum, star_mul', star_star]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma vinner_self {ι : Type} [Fintype ι] (w : ι → ℂ) :
    vinner w w = ((∑ i, ‖w i‖ ^ 2 : ℝ) : ℂ) := by
  unfold vinner
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Complex.conj_mul']
  rfl

lemma vinner_add_left {ι : Type} [Fintype ι] (x y z : ι → ℂ) :
    vinner (x + y) z = vinner x z + vinner y z := by
  simp [vinner, add_mul, Finset.sum_add_distrib]

lemma vinner_smul_left {ι : Type} [Fintype ι] (a : ℂ) (x y : ι → ℂ) :
    vinner (a • x) y = star a * vinner x y := by
  unfold vinner
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, smul_eq_mul, star_mul']
  ring

lemma vnorm_sq {ι : Type} [Fintype ι] (w : ι → ℂ) : vnorm w ^ 2 = ∑ i, ‖w i‖ ^ 2 := by
  unfold vnorm
  rw [Real.sq_sqrt (by positivity)]

lemma symm_closed {N d : ℕ} :
    IsClosed {ψ : Vec N d | ∀ (π : Equiv.Perm (Fin N)) (x : Fin N → Fin d), ψ (x ∘ π) = ψ x} := by
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun π => isClosed_iInter fun x =>
    isClosed_eq (continuous_apply _) (continuous_apply _)

/-- `liftN` commutes with the permutation action on symmetric vectors. -/
lemma liftN_sym {N d : ℕ} (M : Op 2 d) (hMw : IsSymWitness M) (ψ : Vec N d)
    (hψ : ∀ (π : Equiv.Perm (Fin N)) x, ψ (x ∘ π) = ψ x) :
    ∀ (π : Equiv.Perm (Fin N)) x, (liftN N M *ᵥ ψ) (x ∘ π) = (liftN N M *ᵥ ψ) x := by
  classical
  intro σ a
  rw [liftN_eq, Matrix.smul_mulVec, sum_mulVec', Pi.smul_apply, Pi.smul_apply,
    Finset.sum_apply, Finset.sum_apply]
  congr 1
  set T : Fin N → Fin N → ℂ := fun i j => (siteOp M i j *ᵥ ψ) a with hT
  have hTs : ∀ i j, T i j = T j i := by
    intro i j
    simp only [hT, Matrix.mulVec, dotProduct, siteOp_comm M hMw i j]
  have hlhs : ∀ p : Fin N × Fin N, (siteOp M p.1 p.2 *ᵥ ψ) (a ∘ σ) = T (σ p.1) (σ p.2) := by
    intro p
    simp only [hT]
    rw [siteOp_mulVec_perm M σ p.1 p.2 ψ hψ a]
  simp only [hlhs]
  -- sums over `i < j` of symmetric functions are invariant under relabelling
  have key : ∀ S : Fin N → Fin N → ℂ, (∀ i j, S i j = S j i) →
      2 * ∑ p ∈ pairs N, S p.1 p.2 = ∑ p : Fin N × Fin N, if p.1 ≠ p.2 then S p.1 p.2 else 0 := by
    intro S hS
    have hsplit : ∀ p : Fin N × Fin N, (if p.1 ≠ p.2 then S p.1 p.2 else 0) =
        (if p.1 < p.2 then S p.1 p.2 else 0) + (if p.2 < p.1 then S p.2 p.1 else 0) := by
      intro p
      rcases lt_trichotomy p.1 p.2 with h | h | h
      · simp [h, h.ne, not_lt.2 h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.2 h.le, hS]
    rw [Finset.sum_congr rfl fun p _ => hsplit p, Finset.sum_add_distrib, pairs,
      Finset.sum_filter]
    have hsw : ∑ p : Fin N × Fin N, (if p.2 < p.1 then S p.2 p.1 else 0) =
        ∑ p : Fin N × Fin N, (if p.1 < p.2 then S p.1 p.2 else 0) :=
      Equiv.sum_comp (Equiv.prodComm (Fin N) (Fin N)) (fun p => if p.1 < p.2 then S p.1 p.2 else 0)
    rw [hsw]
    ring
  have hinv : ∑ p : Fin N × Fin N, (if p.1 ≠ p.2 then T (σ p.1) (σ p.2) else 0) =
      ∑ p : Fin N × Fin N, (if p.1 ≠ p.2 then T p.1 p.2 else 0) := by
    have := Equiv.sum_comp (Equiv.prodCongr σ σ) (fun p => if p.1 ≠ p.2 then T p.1 p.2 else 0)
    rw [← this]
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [σ.injective.ne_iff]
  have h1 := key (fun i j => T (σ i) (σ j)) (fun i j => hTs _ _)
  have h2 := key T hTs
  have : 2 * ∑ p ∈ pairs N, T (σ p.1) (σ p.2) = 2 * ∑ p ∈ pairs N, T p.1 p.2 := by
    rw [h1, h2, hinv]
  exact mul_left_cancel₀ two_ne_zero this

lemma part_D (m d : ℕ) (hd : 2 ≤ d) (M : Op 2 d) (hMw : IsSymWitness M) :
    ∃ ψ : Vec (2 + m) d, IsSym ψ ∧ vnorm ψ = 1 ∧
      liftN (2 + m) M *ᵥ ψ = ((lamMaxSym (2 + m) M : ℝ) : ℂ) • ψ := by
  classical
  set N := 2 + m
  set A := liftN N M with hAdef
  have hA : Aᴴ = A := liftN_herm N M hMw.1
  set R : Vec N d → ℝ := fun ψ => (vinner ψ (A *ᵥ ψ)).re with hR
  set T : Set (Vec N d) :=
    {ψ | (∀ (π : Equiv.Perm (Fin N)) (x : Fin N → Fin d), ψ (x ∘ π) = ψ x) ∧ vnorm ψ = 1}
  have hvc : Continuous (fun v : Vec N d => vnorm v) := by unfold vnorm; fun_prop
  have hRc : Continuous R := by
    simp only [hR, vinner, Matrix.mulVec, dotProduct]; fun_prop
  have hTc : IsCompact T := by
    refine Metric.isCompact_of_isClosed_isBounded
      (symm_closed.inter (isClosed_eq hvc continuous_const)) ?_
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun v hv => ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    have hv' : ∑ j, ‖v j‖ ^ 2 = 1 := by
      rw [← vnorm_sq, hv.2, one_pow]
    have hi : ‖v i‖ ^ 2 ≤ 1 := by
      rw [← hv']
      exact Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
    nlinarith [norm_nonneg (v i)]
  have hTne : T.Nonempty := by
    let e : Fin d → ℂ := Pi.single ⟨0, by omega⟩ 1
    refine ⟨tensorPow e N, tensorPow_sym e, ?_⟩
    have he : ∑ j, ‖e j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (⟨0, by omega⟩ : Fin d) (fun b _ hb => by simp [e, hb]) (by simp)]
      simp [e]
    have : ∑ x, ‖tensorPow e N x‖ ^ 2 = 1 := by
      have hp := Fintype.sum_pow (fun j => ‖e j‖ ^ 2) N
      rw [he, one_pow] at hp
      rw [hp]
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [tensorPow, norm_prod, Finset.prod_pow]
    unfold vnorm
    rw [this, Real.sqrt_one]
  obtain ⟨ψ, hψT, hmax⟩ := hTc.exists_isMaxOn hTne hRc.continuousOn
  set lam := R ψ with hlam
  have hlamS : lamMaxSym N M = lam := by
    unfold lamMaxSym
    refine IsGreatest.csSup_eq ⟨⟨ψ, (isSym_iff ψ).2 hψT.1, hψT.2, rfl⟩, ?_⟩
    rintro r ⟨φ, hφ, hφn, rfl⟩
    exact hmax ⟨(isSym_iff φ).1 hφ, hφn⟩
  -- Rayleigh bound on all symmetric vectors
  have hray : ∀ w : Vec N d, (∀ (π : Equiv.Perm (Fin N)) x, w (x ∘ π) = w x) →
      R w ≤ lam * (vinner w w).re := by
    intro w hw
    by_cases h0 : vnorm w = 0
    · have hw0 : w = 0 := by
        funext i
        have hs : ∑ j, ‖w j‖ ^ 2 = 0 := by rw [← vnorm_sq, h0]; ring
        rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by positivity)] at hs
        simpa using hs i (Finset.mem_univ i)
      subst hw0
      simp [hR, vinner]
    · have hpos : 0 < vnorm w := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      set s := vnorm w
      set w' : Vec N d := ((s⁻¹ : ℝ) : ℂ) • w
      have hw'T : w' ∈ T := by
        refine ⟨fun π x => by simp [w', hw π x], ?_⟩
        unfold vnorm
        have : ∑ i, ‖w' i‖ ^ 2 = s⁻¹ ^ 2 * ∑ i, ‖w i‖ ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [w', Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_pos (inv_pos.2 hpos)]
          ring
        rw [this, ← vnorm_sq, ← mul_pow, inv_mul_cancel₀ hpos.ne', one_pow, Real.sqrt_one]
      have hmw := hmax hw'T
      simp only [Set.mem_setOf_eq] at hmw
      have hRw' : R w' = s⁻¹ ^ 2 * R w := by
        simp only [hR, w', Matrix.mulVec_smul, vinner_smul_left, vinner_smul_right,
          Complex.star_def, Complex.conj_ofReal]
        rw [← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
        ring
      have hww : (vinner w w).re = s ^ 2 := by
        rw [vinner_self, Complex.ofReal_re, ← vnorm_sq]
      rw [hww]
      rw [hRw'] at hmw
      have hs2 : 0 < s ^ 2 := by positivity
      have : R w ≤ lam * s ^ 2 := by
        have h3 : s⁻¹ ^ 2 * R w ≤ lam := hmw
        rw [inv_pow] at h3
        rwa [inv_mul_le_iff₀ hs2, mul_comm] at h3
      exact this
  -- first variation
  set w : Vec N d := A *ᵥ ψ - (lam : ℂ) • ψ with hw
  have hAψ : ∀ (π : Equiv.Perm (Fin N)) x, (A *ᵥ ψ) (x ∘ π) = (A *ᵥ ψ) x :=
    liftN_sym M hMw ψ hψT.1
  have hwsym : ∀ (π : Equiv.Perm (Fin N)) x, w (x ∘ π) = w x := by
    intro π x
    simp only [hw, Pi.sub_apply, Pi.smul_apply, hAψ π x, hψT.1 π x]
  have hψψ : (vinner ψ ψ).re = 1 := by
    rw [vinner_self, Complex.ofReal_re, ← vnorm_sq, hψT.2, one_pow]
  -- quadratic inequality in `t`
  have hquad : ∀ t : ℝ, t * (2 * (vinner w w).re) + t ^ 2 * (R w - lam * (vinner w w).re) ≤ 0 := by
    intro t
    have hsym_t : ∀ (π : Equiv.Perm (Fin N)) x, (ψ + (t : ℂ) • w) (x ∘ π) = (ψ + (t : ℂ) • w) x := by
      intro π x
      simp only [Pi.add_apply, Pi.smul_apply, hψT.1 π x, hwsym π x]
    have h := hray _ hsym_t
    simp only [hR, Matrix.mulVec_add, Matrix.mulVec_smul, vinner_add_left, vinner_add_right,
      vinner_smul_left, vinner_smul_right, Complex.star_def, Complex.conj_ofReal] at h
    -- cross terms
    have hc1 : (vinner ψ (A *ᵥ w)).re = (vinner w (A *ᵥ ψ)).re := by
      rw [vinner_herm A hA, Complex.star_def, Complex.conj_re]
    have hc2 : (vinner ψ w).re = (vinner w ψ).re := by
      rw [vinner_comm_star, Complex.star_def, Complex.conj_re]
    have hwA : vinner w (A *ᵥ ψ) = vinner w w + (lam : ℂ) * vinner w ψ := by
      rw [hw, show A *ᵥ ψ = (A *ᵥ ψ - (lam : ℂ) • ψ) + (lam : ℂ) • ψ by abel, vinner_add_right,
        vinner_smul_right]
      simp
    have hre := congrArg Complex.re hwA
    simp only [Complex.add_re, Complex.re_ofReal_mul] at hre
    simp only [Complex.add_re, Complex.re_ofReal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] at h
    have hRψ : (vinner ψ (A *ᵥ ψ)).re = lam := rfl
    rw [hRψ, hψψ, hc1, hc2, hre] at h
    simp only [hR]
    linear_combination h
  have hww0 : (vinner w w).re = 0 := by
    set B := 2 * (vinner w w).re
    set C := R w - lam * (vinner w w).re
    have hB0 : 0 ≤ B := by
      simp only [B]; rw [vinner_self, Complex.ofReal_re]; positivity
    by_contra hne
    have hBpos : 0 < B := lt_of_le_of_ne hB0 (by
      intro h; apply hne; simp only [B] at h; linarith)
    set t := B / (2 * (|C| + 1))
    have ht : 0 < t := by positivity
    have := hquad t
    have hC : t * C ≥ -(B / 2) := by
      have : t * |C| ≤ B / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith [abs_nonneg C]
      nlinarith [neg_abs_le C]
    nlinarith
  have hw0 : w = 0 := by
    rw [vinner_self, Complex.ofReal_re, Finset.sum_eq_zero_iff_of_nonneg
      (fun j _ => by positivity)] at hww0
    funext i
    simpa using hww0 i (Finset.mem_univ i)
  refine ⟨ψ, (isSym_iff ψ).2 hψT.1, hψT.2, ?_⟩
  rw [hlamS]
  exact sub_eq_zero.1 hw0

end ArgmaxDeFinetti

open ArgmaxDeFinetti in
theorem solution (m d : ℕ) (hd : 2 ≤ d) (M : Op 2 d) (hMw : IsSymWitness M) :
    (∀ ψ : Vec (2 + m) d, IsSym ψ → ∀ u : Fin d → ℂ,
      vinner (tensorPow u (2 + m)) (liftN (2 + m) M *ᵥ ψ) =
          vinner (tensorPow u (2 + m)) (siteOp M ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ ψ) ∧
      vinner (tensorPow u (2 + m)) (siteOp M ⟨0, by omega⟩ ⟨1, by omega⟩ *ᵥ ψ) =
          vinner (M *ᵥ tensorPow u 2) (etaU u ψ) ∧
      ∀ lam : ℂ, liftN (2 + m) M *ᵥ ψ = lam • ψ →
        lam * vinner (tensorPow u (2 + m)) ψ = vinner (tensorPow u (2 + m)) (liftN (2 + m) M *ᵥ ψ)) ∧
    ∃ ψ : Vec (2 + m) d, IsSym ψ ∧ vnorm ψ = 1 ∧
      liftN (2 + m) M *ᵥ ψ = ((lamMaxSym (2 + m) M : ℝ) : ℂ) • ψ := by
  refine ⟨fun ψ hψ u => ⟨part_A M ψ hψ u, part_B M hMw.1 ψ u, fun lam h => ?_⟩,
    part_D m d hd M hMw⟩
  rw [h, vinner_smul_right]

#print axioms solution
