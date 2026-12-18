-- Prove2me | solution 1 for QAdviceGoodCodes.lemma_6_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T23:12:25.954273+00:00
-- url     : https://prove2.me/submissions/cee2b576-3fb3-47ad-91b9-adaa412320a6

import Mathlib
import Definitions.hex_03.hex_78.Def_QAdviceGoodCodes_QueryModel

set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open scoped Matrix

section seq

variable {X : Type} [Fintype X] [DecidableEq X]

/-- the prefix set `{T j : j < i}` -/
def pre {m : ℕ} (T : Fin m → X) (i : Fin m) : Finset X :=
  (Finset.univ.filter fun j : Fin m => j < i).image T

lemma mem_pre {m : ℕ} (T : Fin m → X) (i : Fin m) (x : X) :
    x ∈ pre T i ↔ ∃ j, j < i ∧ T j = x := by
  simp [pre]

lemma pre_snoc_castSucc {m : ℕ} (T' : Fin m → X) (y : X) (i : Fin m) :
    pre (Fin.snoc T' y : Fin (m + 1) → X) (Fin.castSucc i) = pre T' i := by
  ext x
  rw [mem_pre, mem_pre]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hj)
    refine ⟨j', ?_, ?_⟩
    · exact Fin.castSucc_lt_castSucc_iff.1 hj
    · rw [Fin.snoc_castSucc]
  · rintro ⟨j, hj, rfl⟩
    refine ⟨Fin.castSucc j, ?_, Fin.snoc_castSucc (α := fun _ => X) _ _ _⟩
    rw [Fin.lt_def] at hj ⊢; simpa using hj

lemma pre_snoc_last {m : ℕ} (T' : Fin m → X) (y : X) :
    pre (Fin.snoc T' y : Fin (m + 1) → X) (Fin.last m) = Finset.univ.image T' := by
  ext x
  rw [mem_pre]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, rfl⟩
    obtain ⟨j', rfl⟩ := Fin.exists_castSucc_eq.2 (Fin.ne_last_of_lt hj)
    exact ⟨j', by rw [Fin.snoc_castSucc]⟩
  · rintro ⟨j, rfl⟩
    refine ⟨Fin.castSucc j, Fin.castSucc_lt_last j, Fin.snoc_castSucc (α := fun _ => X) _ _ _⟩

lemma sum_snoc {m : ℕ} (F : (Fin (m + 1) → X) → ℝ) :
    ∑ T : Fin (m + 1) → X, F T = ∑ T' : Fin m → X, ∑ y : X, F (Fin.snoc T' y) := by
  rw [← (Fin.snocEquiv (fun _ => X)).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

lemma prod_snoc {m : ℕ} (r : Finset X → X → ℝ) (T' : Fin m → X) (y : X) :
    ∏ i : Fin (m + 1), r (pre (Fin.snoc T' y : Fin (m + 1) → X) i) ((Fin.snoc T' y : Fin (m + 1) → X) i) =
      (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y := by
  rw [Fin.prod_univ_castSucc]
  congr 1
  · apply Finset.prod_congr rfl
    intro i _
    rw [pre_snoc_castSucc, Fin.snoc_castSucc]
  · rw [pre_snoc_last, Fin.snoc_last]

lemma seq_upper (r : Finset X → X → ℝ) (hr0 : ∀ Δ x, 0 ≤ r Δ x) (hr1 : ∀ Δ, ∑ x, r Δ x ≤ 1) :
    ∀ m : ℕ, ∑ T : Fin m → X, ∏ i, r (pre T i) (T i) ≤ 1 := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_snoc]
    simp_rw [prod_snoc]
    calc ∑ T' : Fin m → X, ∑ y, (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y
        = ∑ T' : Fin m → X, (∏ i : Fin m, r (pre T' i) (T' i)) * ∑ y, r (Finset.univ.image T') y := by
          apply Finset.sum_congr rfl; intro T' _; rw [Finset.mul_sum]
      _ ≤ ∑ T' : Fin m → X, (∏ i : Fin m, r (pre T' i) (T' i)) * 1 := by
          apply Finset.sum_le_sum; intro T' _
          apply mul_le_mul_of_nonneg_left (hr1 _)
          exact Finset.prod_nonneg (fun i _ => hr0 _ _)
      _ ≤ 1 := by simpa using ih

/-- the "good" event: every entry is a new point of `R` -/
def goodT {m : ℕ} (R : Finset X) (T : Fin m → X) : Prop := ∀ i, T i ∈ R ∧ T i ∉ pre T i

instance {m : ℕ} (R : Finset X) (T : Fin m → X) : Decidable (goodT R T) := by
  unfold goodT; infer_instance

lemma goodT_snoc {m : ℕ} (R : Finset X) (T' : Fin m → X) (y : X) :
    goodT R (Fin.snoc T' y : Fin (m + 1) → X) ↔ goodT R T' ∧ y ∈ R ∧ y ∉ Finset.univ.image T' := by
  unfold goodT
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · have := h (Fin.castSucc i)
      rwa [pre_snoc_castSucc, Fin.snoc_castSucc] at this
    · have := h (Fin.last m)
      rwa [pre_snoc_last, Fin.snoc_last] at this
  · rintro ⟨h1, h2, h3⟩ i
    induction i using Fin.lastCases with
    | last => rw [pre_snoc_last, Fin.snoc_last]; exact ⟨h2, h3⟩
    | cast i => rw [pre_snoc_castSucc, Fin.snoc_castSucc]; exact h1 i

lemma goodT_card {m : ℕ} (R : Finset X) (T : Fin m → X) (h : goodT R T) :
    Finset.univ.image T ⊆ R ∧ (Finset.univ.image T).card ≤ m := by
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hx
    obtain ⟨i, rfl⟩ := hx
    exact (h i).1
  · exact (Finset.card_image_le).trans (by simp)

lemma goodT_inj {m : ℕ} (R : Finset X) (T : Fin m → X) (h : goodT R T) : Function.Injective T := by
  intro i j hij
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact (h j).2 ((mem_pre T j (T j)).2 ⟨i, hlt, hij⟩)
  · exact (h i).2 ((mem_pre T i (T i)).2 ⟨j, hlt, hij.symm⟩)

lemma seq_step (r : Finset X → X → ℝ) (hr0 : ∀ Δ x, 0 ≤ r Δ x) (R : Finset X) (c : ℝ)
    (hc : 0 ≤ c) (m : ℕ) (hrc : ∀ Δ ⊆ R, Δ.card ≤ m → c ≤ ∑ x ∈ R \ Δ, r Δ x) :
    c * ∑ T : Fin m → X, (if goodT R T then ∏ i, r (pre T i) (T i) else 0) ≤
      ∑ T : Fin (m + 1) → X, (if goodT R T then ∏ i, r (pre T i) (T i) else 0) := by
  rw [sum_snoc]
  simp_rw [goodT_snoc, prod_snoc]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro T' _
  by_cases hg : goodT R T'
  · rw [if_pos hg]
    obtain ⟨hsub, hcard⟩ := goodT_card R T' hg
    have hc' := hrc _ hsub hcard
    have hP : 0 ≤ ∏ i, r (pre T' i) (T' i) := Finset.prod_nonneg (fun i _ => hr0 _ _)
    calc c * ∏ i, r (pre T' i) (T' i)
        ≤ (∏ i, r (pre T' i) (T' i)) * ∑ x ∈ R \ Finset.univ.image T', r (Finset.univ.image T') x := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left hc' hP
      _ = ∑ y, (if goodT R T' ∧ y ∈ R ∧ y ∉ Finset.univ.image T' then
            (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y else 0) := by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          apply Finset.sum_congr
          · ext y; simp [Finset.mem_sdiff, hg]
          · intro y _; rfl
  · rw [if_neg hg, mul_zero]
    apply Finset.sum_nonneg
    intro y _
    rw [if_neg (by tauto)]

lemma seq_lower (r : Finset X → X → ℝ) (hr0 : ∀ Δ x, 0 ≤ r Δ x) (R : Finset X) (c : ℝ)
    (hc : 0 ≤ c) (ℓ : ℕ) (hrc : ∀ Δ ⊆ R, Δ.card < ℓ → c ≤ ∑ x ∈ R \ Δ, r Δ x) :
    ∀ m : ℕ, m ≤ ℓ → c ^ m ≤ ∑ T : Fin m → X, (if goodT R T then ∏ i, r (pre T i) (T i) else 0) := by
  intro m
  induction m with
  | zero => intro _; simp [goodT]
  | succ m ih =>
    intro hm
    have ih' := ih (by omega)
    rw [sum_snoc]
    simp_rw [goodT_snoc, prod_snoc]
    have key : ∀ T' : Fin m → X,
        (if goodT R T' then ∏ i, r (pre T' i) (T' i) else 0) * c ≤
          ∑ y, (if goodT R T' ∧ y ∈ R ∧ y ∉ Finset.univ.image T' then
            (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y else 0) := by
      intro T'
      by_cases hg : goodT R T'
      · rw [if_pos hg]
        obtain ⟨hsub, hcard⟩ := goodT_card R T' hg
        have hc' := hrc _ hsub (by omega)
        have hP : 0 ≤ ∏ i, r (pre T' i) (T' i) := Finset.prod_nonneg (fun i _ => hr0 _ _)
        calc (∏ i, r (pre T' i) (T' i)) * c
            ≤ (∏ i, r (pre T' i) (T' i)) * ∑ x ∈ R \ Finset.univ.image T', r (Finset.univ.image T') x :=
              mul_le_mul_of_nonneg_left hc' hP
          _ = ∑ y, (if goodT R T' ∧ y ∈ R ∧ y ∉ Finset.univ.image T' then
                (∏ i : Fin m, r (pre T' i) (T' i)) * r (Finset.univ.image T') y else 0) := by
              rw [Finset.mul_sum, ← Finset.sum_filter]
              apply Finset.sum_congr
              · ext y; simp [Finset.mem_sdiff, hg]
              · intro y _; rfl
      · rw [if_neg hg, zero_mul]
        apply Finset.sum_nonneg
        intro y _
        rw [if_neg (by tauto)]
    calc c ^ (m + 1) = c ^ m * c := pow_succ _ _
      _ ≤ (∑ T' : Fin m → X, (if goodT R T' then ∏ i, r (pre T' i) (T' i) else 0)) * c :=
          mul_le_mul_of_nonneg_right ih' hc
      _ = ∑ T' : Fin m → X, (if goodT R T' then ∏ i, r (pre T' i) (T' i) else 0) * c := by
          rw [Finset.sum_mul]
      _ ≤ _ := Finset.sum_le_sum (fun T' _ => key T')

end seq

section quantum

open ClonableQMASep.Main

variable {X R W : Type} [Fintype X] [Fintype R] [Fintype W] [DecidableEq X] [DecidableEq R]
  [DecidableEq W] [AddCommGroup R]

lemma re_star_mul (z : ℂ) : (star z * z).re = Complex.normSq z := by
  simp [Complex.normSq_apply, Complex.mul_re]

lemma sum_normSq_eq {ι : Type} [Fintype ι] (v : ι → ℂ) :
    ∑ p, Complex.normSq (v p) = (star v ⬝ᵥ v).re := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, re_star_mul]

lemma normSq_unitary {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℂ)
    (hU : U ∈ Matrix.unitaryGroup ι ℂ) (v : ι → ℂ) :
    ∑ p, Complex.normSq ((U *ᵥ v) p) = ∑ p, Complex.normSq (v p) := by
  rw [sum_normSq_eq, sum_normSq_eq, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
  have : Uᴴ * U = 1 := by
    have := (Matrix.mem_unitaryGroup_iff').1 hU
    simpa [Matrix.star_eq_conjTranspose] using this
  rw [this, Matrix.one_mulVec]

lemma normSq_oracleApply (f : X → R) (ψ : X × R × W → ℂ) :
    ∑ p, Complex.normSq (oracleApply f ψ p) = ∑ p, Complex.normSq (ψ p) := by
  let e : X × R × W ≃ X × R × W :=
    { toFun := fun p => (p.1, p.2.1 - f p.1, p.2.2)
      invFun := fun p => (p.1, p.2.1 + f p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  exact e.sum_comp (fun q => Complex.normSq (ψ q))

lemma stepState_norm (A : QueryAlgo X R W) (f : X → R) (ψ₀ : X × R × W → ℂ) :
    ∀ k, ∑ p, Complex.normSq (stepState A f ψ₀ k p) = ∑ p, Complex.normSq (ψ₀ p) := by
  intro k
  induction k with
  | zero =>
    simp only [stepState]
    exact normSq_unitary _ (A.unitary 0) _
  | succ k ih =>
    simp only [stepState]
    split_ifs with h
    · rw [normSq_unitary _ (A.unitary _) _, normSq_oracleApply, ih]
    · exact ih

lemma qw_single_sum (φ : X × R × W → ℂ) :
    ∑ pt : X, queryWeight {pt} φ = ∑ p, Complex.normSq (φ p) := by
  classical
  simp only [queryWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_eq_single p.1]
  · rw [if_pos (Set.mem_singleton _)]
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Set.mem_singleton_iff.1 h).symm
  · simp

lemma qw_finset (F : Finset X) (φ : X × R × W → ℂ) :
    ∑ pt ∈ F, queryWeight {pt} φ = queryWeight (↑F : Set X) φ := by
  classical
  simp only [queryWeight]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : p.1 ∈ F
  · rw [Finset.sum_eq_single p.1]
    · rw [if_pos (Set.mem_singleton _), if_pos (Finset.mem_coe.2 hp)]
    · intro b _ hb
      rw [if_neg]
      intro h
      exact hb (Set.mem_singleton_iff.1 h).symm
    · intro h; exact absurd hp h
  · rw [if_neg (fun h => hp (Finset.mem_coe.1 h))]
    apply Finset.sum_eq_zero
    intro b hb
    rw [if_neg]
    intro h
    rw [Set.mem_singleton_iff] at h
    rw [h] at hp
    exact hp hb

lemma qw_nonneg (S : Set X) (φ : X × R × W → ℂ) : 0 ≤ queryWeight S φ := by
  classical
  simp only [queryWeight]
  apply Finset.sum_nonneg
  intro p _
  split_ifs
  · exact Complex.normSq_nonneg _
  · exact le_rfl

end quantum

section hybrid

open ClonableQMASep.Main

variable {X R W : Type} [Fintype X] [Fintype R] [Fintype W] [DecidableEq X] [DecidableEq R]
  [DecidableEq W] [AddCommGroup R]

noncomputable def nv {ι : Type} [Fintype ι] (v : ι → ℂ) : ℝ :=
  ‖(WithLp.toLp 2 v : EuclideanSpace ℂ ι)‖

lemma nv_sq {ι : Type} [Fintype ι] (v : ι → ℂ) : nv v ^ 2 = ∑ p, Complex.normSq (v p) := by
  unfold nv
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro p _
  rw [Complex.normSq_eq_norm_sq]

lemma nv_nonneg {ι : Type} [Fintype ι] (v : ι → ℂ) : 0 ≤ nv v := norm_nonneg _

lemma nv_eq_of_sq {ι : Type} [Fintype ι] (u v : ι → ℂ)
    (h : ∑ p, Complex.normSq (u p) = ∑ p, Complex.normSq (v p)) : nv u = nv v := by
  have h1 := nv_sq u
  have h2 := nv_sq v
  exact (pow_left_inj₀ (nv_nonneg u) (nv_nonneg v) two_ne_zero).1 (by rw [h1, h2, h])

lemma nv_add_le {ι : Type} [Fintype ι] (u v : ι → ℂ) : nv (u + v) ≤ nv u + nv v := by
  unfold nv
  rw [WithLp.toLp_add]
  exact norm_add_le _ _

lemma nv_zero {ι : Type} [Fintype ι] : nv (0 : ι → ℂ) = 0 := by
  unfold nv
  rw [WithLp.toLp_zero, norm_zero]

lemma hybrid (A : QueryAlgo X R W) (f g : X → R) (ψ₀ : X × R × W → ℂ) :
    ∀ k, k ≤ A.T → nv (stepState A g ψ₀ k - stepState A f ψ₀ k) ≤
      ∑ j ∈ Finset.range k,
        nv (oracleApply g (stepState A f ψ₀ j) - oracleApply f (stepState A f ψ₀ j)) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [stepState, sub_self, nv_zero, Finset.range_zero, Finset.sum_empty, le_refl]
  | succ k ih =>
    intro hk
    have ih' := ih (by omega)
    simp only [stepState, hk, dif_pos]
    rw [← Matrix.mulVec_sub]
    rw [nv_eq_of_sq _ _ (normSq_unitary _ (A.unitary _) _)]
    have hsplit : oracleApply g (stepState A g ψ₀ k) - oracleApply f (stepState A f ψ₀ k) =
        oracleApply g (stepState A g ψ₀ k - stepState A f ψ₀ k) +
          (oracleApply g (stepState A f ψ₀ k) - oracleApply f (stepState A f ψ₀ k)) := by
      funext p
      simp only [oracleApply, Pi.sub_apply, Pi.add_apply]
      ring
    rw [hsplit, Finset.sum_range_succ]
    refine (nv_add_le _ _).trans ?_
    rw [nv_eq_of_sq _ _ (normSq_oracleApply g _)]
    linarith

lemma qw_shift (S : Set X) (c : X → R) (φ : X × R × W → ℂ) [DecidablePred (· ∈ S)] :
    (∑ p : X × R × W, if p.1 ∈ S then Complex.normSq (φ (p.1, p.2.1 - c p.1, p.2.2)) else 0) =
      queryWeight S φ := by
  classical
  let e : X × R × W ≃ X × R × W :=
    { toFun := fun p => (p.1, p.2.1 - c p.1, p.2.2)
      invFun := fun p => (p.1, p.2.1 + c p.1, p.2.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  unfold queryWeight
  apply Fintype.sum_equiv e
  intro p
  by_cases hp : p.1 ∈ S
  · rw [if_pos hp, if_pos (show (e p).1 ∈ S from hp)]; rfl
  · rw [if_neg hp, if_neg (show ¬ (e p).1 ∈ S from hp)]

lemma normSq_sub_le (a b : ℂ) : Complex.normSq (a - b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  have := norm_sub_le a b
  have h0 : 0 ≤ ‖a - b‖ := norm_nonneg _
  nlinarith [norm_nonneg a, norm_nonneg b, sq_nonneg (‖a‖ - ‖b‖)]

lemma oracle_diff_le (f g : X → R) (φ : X × R × W → ℂ) :
    nv (oracleApply g φ - oracleApply f φ) ≤ 2 * Real.sqrt (queryWeight {x | f x ≠ g x} φ) := by
  classical
  set S : Set X := {x | f x ≠ g x} with hS
  have h1 : nv (oracleApply g φ - oracleApply f φ) ^ 2 ≤ 4 * queryWeight S φ := by
    rw [nv_sq]
    have hterm : ∀ p : X × R × W, Complex.normSq ((oracleApply g φ - oracleApply f φ) p) ≤
        (if p.1 ∈ S then 2 * Complex.normSq (φ (p.1, p.2.1 - g p.1, p.2.2)) else 0) +
          (if p.1 ∈ S then 2 * Complex.normSq (φ (p.1, p.2.1 - f p.1, p.2.2)) else 0) := by
      intro p
      simp only [Pi.sub_apply, oracleApply]
      by_cases hp : p.1 ∈ S
      · rw [if_pos hp, if_pos hp]; exact normSq_sub_le _ _
      · rw [if_neg hp, if_neg hp]
        have : f p.1 = g p.1 := by
          by_contra hne; exact hp hne
        rw [this, sub_self, Complex.normSq_zero]; norm_num
    calc ∑ p, Complex.normSq ((oracleApply g φ - oracleApply f φ) p)
        ≤ ∑ p : X × R × W, ((if p.1 ∈ S then 2 * Complex.normSq (φ (p.1, p.2.1 - g p.1, p.2.2)) else 0) +
          (if p.1 ∈ S then 2 * Complex.normSq (φ (p.1, p.2.1 - f p.1, p.2.2)) else 0)) :=
          Finset.sum_le_sum (fun p _ => hterm p)
      _ = 2 * queryWeight S φ + 2 * queryWeight S φ := by
          have eg := qw_shift S g φ
          have ef := qw_shift S f φ
          rw [Finset.sum_add_distrib]
          have e1 : ∑ p : X × R × W, (if p.1 ∈ S then 2 * Complex.normSq (φ (p.1, p.2.1 - g p.1, p.2.2)) else 0) =
              2 * ∑ p : X × R × W, (if p.1 ∈ S then Complex.normSq (φ (p.1, p.2.1 - g p.1, p.2.2)) else 0) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
          have e2 : ∑ p : X × R × W, (if p.1 ∈ S then 2 * Complex.normSq (φ (p.1, p.2.1 - f p.1, p.2.2)) else 0) =
              2 * ∑ p : X × R × W, (if p.1 ∈ S then Complex.normSq (φ (p.1, p.2.1 - f p.1, p.2.2)) else 0) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro p _; split_ifs <;> simp
          rw [e1, e2, eg, ef]
      _ = 4 * queryWeight S φ := by ring
  have hq : 0 ≤ queryWeight S φ := qw_nonneg _ _
  have h2 : Real.sqrt (nv (oracleApply g φ - oracleApply f φ) ^ 2) ≤ Real.sqrt (4 * queryWeight S φ) :=
    Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (nv_nonneg _), Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]] at h2
  exact h2

lemma prob_diff {ι : Type} [Fintype ι] (a b : ι → ℂ) (ha : ∑ p, Complex.normSq (a p) = 1)
    (hb : ∑ p, Complex.normSq (b p) = 1) (P : ι → Prop) [DecidablePred P] :
    (∑ p, if P p then Complex.normSq (a p) else 0) - (∑ p, if P p then Complex.normSq (b p) else 0) ≤
      2 * nv (a - b) := by
  set x : ι → ℝ := fun p => ‖a p - b p‖ with hx
  set y : ι → ℝ := fun p => ‖a p‖ + ‖b p‖ with hy
  have h1 : (∑ p, if P p then Complex.normSq (a p) else 0) - (∑ p, if P p then Complex.normSq (b p) else 0) ≤
      ∑ p, x p * y p := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p _
    have hab : Complex.normSq (a p) - Complex.normSq (b p) ≤ x p * y p := by
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      have h3 : ‖a p‖ - ‖b p‖ ≤ ‖a p - b p‖ := norm_sub_norm_le _ _
      have h4 : 0 ≤ ‖a p‖ + ‖b p‖ := by positivity
      simp only [hx, hy]
      nlinarith
    split_ifs
    · exact hab
    · simp only [sub_self]; exact mul_nonneg (norm_nonneg _) (by positivity)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hx2 : ∑ p, x p ^ 2 = nv (a - b) ^ 2 := by
    rw [nv_sq]; apply Finset.sum_congr rfl; intro p _
    simp only [hx, Pi.sub_apply]; rw [Complex.normSq_eq_norm_sq]
  have hy2 : ∑ p, y p ^ 2 ≤ 4 := by
    have : ∀ p, y p ^ 2 ≤ 2 * Complex.normSq (a p) + 2 * Complex.normSq (b p) := by
      intro p
      simp only [hy]
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
      nlinarith [sq_nonneg (‖a p‖ - ‖b p‖)]
    calc ∑ p, y p ^ 2 ≤ ∑ p, (2 * Complex.normSq (a p) + 2 * Complex.normSq (b p)) :=
          Finset.sum_le_sum (fun p _ => this p)
      _ = 4 := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ha, hb]; norm_num
  have hS0 : 0 ≤ ∑ p, x p * y p :=
    Finset.sum_nonneg (fun p _ => mul_nonneg (norm_nonneg _) (by positivity))
  have hN := nv_nonneg (a - b)
  have h5 : (∑ p, x p * y p) ^ 2 ≤ (2 * nv (a - b)) ^ 2 := by
    rw [hx2] at hCS
    nlinarith
  have h6 : ∑ p, x p * y p ≤ 2 * nv (a - b) := by
    nlinarith [sq_nonneg (∑ p, x p * y p - 2 * nv (a - b)), sq_nonneg (∑ p, x p * y p + 2 * nv (a - b))]
  linarith

end hybrid

open QAdviceGoodCodes ClonableQMASep.Main

lemma round_bound {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin t → Bool) Aux Bool) (hQ : 1 ≤ A.alg.T)
    (H : Hash lam) (w : Fin t → Bool) (Rf Δ : Finset (Xc lam))
    (hRf : ∀ y, y ∈ Rf ↔ (pad y.1, y.2) ∈ codeRel (codeFam lam) H)
    (hΔ : Δ ⊆ Rf)
    (hyes : 2 / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true))
    (hno : A.outProb (toZ2 (cissOracle lam H (↑Δ : Set (Xc lam)))) w (· = true) ≤ 1 / 3) :
    1 / (144 * (A.alg.T : ℝ) ^ 2) ≤ ∑ y ∈ Rf \ Δ, guessRound A w Δ y := by
  classical
  set T := A.alg.T with hTdef
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  set f : Xc lam → ZMod 2 := fun x => if x ∈ Δ then 1 else 0 with hfdef
  set g : Xc lam → ZMod 2 := toZ2 (cissOracle lam H Set.univ) with hgdef
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  have hf : toZ2 (cissOracle lam H (↑Δ : Set (Xc lam))) = f := by
    funext y
    simp only [toZ2, cissOracle, cissOracleQ, hfdef]
    by_cases hy : y ∈ Δ
    · have hv := (hRf y).1 (hΔ hy)
      simp [hy, hv]
    · simp [hy]
  have hS : {x | f x ≠ g x} = (↑(Rf \ Δ) : Set (Xc lam)) := by
    ext y
    simp only [Set.mem_setOf_eq, Finset.coe_sdiff, Set.mem_diff, Finset.mem_coe, hfdef, hgdef,
      toZ2, cissOracle, cissOracleQ, Set.mem_univ, and_true]
    by_cases hy : y ∈ Δ
    · have hv := (hRf y).1 (hΔ hy)
      have hv' := hΔ hy
      simp [hy, hv]
    · by_cases hv : (pad y.1, y.2) ∈ codeRel (codeFam lam) H
      · have hv' := (hRf y).2 hv
        simp [hy, hv, hv', h10]
      · have hv' : y ∉ Rf := fun h => hv ((hRf y).1 h)
        simp [hy, hv, hv']
  -- normalization
  have hinit : ∑ p, Complex.normSq (A.init w p) = 1 := by
    simp only [InputQueryAlg.init]
    rw [Finset.sum_eq_single (A.x₀, 0, (w, A.a₀))]
    · rw [if_pos rfl, Complex.normSq_one]
    · intro b _ hb; rw [if_neg hb, Complex.normSq_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hnorm : ∀ (h : Xc lam → ZMod 2) k,
      ∑ p, Complex.normSq (stepState A.alg h (A.init w) k p) = 1 := by
    intro h k; rw [stepState_norm, hinit]
  -- the acceptance gap
  have hgap : (1 : ℝ) / 3 ≤ 2 * nv (stepState A.alg g (A.init w) T - stepState A.alg f (A.init w) T) := by
    have := prob_diff (stepState A.alg g (A.init w) T) (stepState A.alg f (A.init w) T)
      (hnorm g T) (hnorm f T) (fun p => A.out p = true)
    have h1 : A.outProb g w (· = true) = ∑ p, if A.out p = true then
        Complex.normSq (stepState A.alg g (A.init w) T p) else 0 := by
      unfold InputQueryAlg.outProb
      apply Finset.sum_congr rfl; intro p _
      by_cases h : A.out p = true
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    have h2 : A.outProb f w (· = true) = ∑ p, if A.out p = true then
        Complex.normSq (stepState A.alg f (A.init w) T p) else 0 := by
      unfold InputQueryAlg.outProb
      apply Finset.sum_congr rfl; intro p _
      by_cases h : A.out p = true
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]
    rw [hf] at hno
    rw [← h1, ← h2] at this
    linarith
  -- hybrid argument
  set m : ℕ → ℝ := fun j => queryWeight (↑(Rf \ Δ) : Set (Xc lam)) (stepState A.alg f (A.init w) j)
    with hmdef
  have hm0 : ∀ j, 0 ≤ m j := fun j => qw_nonneg _ _
  have hhyb := hybrid A.alg f g (A.init w) T le_rfl
  have hsq : nv (stepState A.alg g (A.init w) T - stepState A.alg f (A.init w) T) ≤
      ∑ j ∈ Finset.range T, 2 * Real.sqrt (m j) := by
    refine hhyb.trans (Finset.sum_le_sum (fun j _ => ?_))
    have := oracle_diff_le f g (stepState A.alg f (A.init w) j)
    rw [hS] at this
    exact this
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range T) (fun _ => (1 : ℝ)) (fun j => Real.sqrt (m j))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hCS
  have hsqm : ∀ j, Real.sqrt (m j) ^ 2 = m j := fun j => Real.sq_sqrt (hm0 j)
  simp only [hsqm] at hCS
  have hsum_sqrt : (1 : ℝ) / 12 ≤ ∑ j ∈ Finset.range T, Real.sqrt (m j) := by
    rw [← Finset.mul_sum] at hsq
    linarith
  have hM : 1 / (144 * (T : ℝ)) ≤ ∑ j ∈ Finset.range T, m j := by
    have h1 : ((1 : ℝ) / 12) ^ 2 ≤ (∑ j ∈ Finset.range T, Real.sqrt (m j)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hsum_sqrt 2
    have h2 : ((1 : ℝ) / 12) ^ 2 ≤ T * ∑ j ∈ Finset.range T, m j := h1.trans hCS
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  -- the round probability
  have hround : ∑ y ∈ Rf \ Δ, guessRound A w Δ y = (1 / (T : ℝ)) * ∑ j ∈ Finset.range T, m j := by
    simp only [guessRound]
    rw [← Finset.mul_sum, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    simp only [InputQueryAlg.qmass]
    exact qw_finset _ _
  rw [hround]
  calc 1 / (144 * (T : ℝ) ^ 2) = (1 / (T : ℝ)) * (1 / (144 * (T : ℝ))) := by field_simp
    _ ≤ (1 / (T : ℝ)) * ∑ j ∈ Finset.range T, m j := mul_le_mul_of_nonneg_left hM (by positivity)

/-- **Claim 6.5 (proof of Lemma 6.4)** (arXiv:2602.09385v2, p. 21). Let `𝒜` be a quantum query
algorithm with `t`-bit classical witnesses making `Q ≥ 1` queries that decides the code
intersection subset size problem at size `λ` (Definition 6.1), `H ∈ Good`, `ℓ ≤ 2^λ/3`, and run
the Guesser of Figure 2 on `𝒜`. With `G` the event that the sampled witness is good for `H` and
`E_i` the event that round `i` appends a new point of `R_{C_λ,H}`: for every `i ∈ [ℓ]`,
`Pr[E_i | E_{i−1} ∧ ⋯ ∧ E_1 ∧ G] ≥ 1/(144Q(λ)²)`, written multiplicatively as
`Pr[E_1 ∧ ⋯ ∧ E_i ∧ G] ≥ (1/(144Q²)) · Pr[E_1 ∧ ⋯ ∧ E_{i−1} ∧ G]`. -/
theorem claim65 {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (Good : Set (Hash lam)) (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin t → Bool) Aux Bool)
    (hQ : 1 ≤ A.alg.T) (hA : DecidesCISS Good A) (H : Hash lam) (hH : H ∈ Good) (ℓ : ℕ)
    (hℓ : (ℓ : ℝ) ≤ (2 : ℝ) ^ lam / 3) (i : ℕ) (hi1 : 1 ≤ i) (hiℓ : i ≤ ℓ) :
    (1 / (144 * (A.alg.T : ℝ) ^ 2)) * guessEventPr A H (i - 1) ≤ guessEventPr A H i := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  set c := 1 / (144 * (A.alg.T : ℝ) ^ 2) with hc
  have hc0 : 0 ≤ c := by positivity
  let Rf : Finset (Xc lam) := Finset.univ.filter
    (fun y : Xc lam => (pad y.1, y.2) ∈ codeRel (codeFam lam) H)
  have hRf : ∀ y, y ∈ Rf ↔ (pad y.1, y.2) ∈ codeRel (codeFam lam) H := by
    intro y; simp [Rf]
  have hcond : ∀ {k : ℕ} (ps : Fin k → Xc lam),
      (∀ i : Fin k, ps i ∉ (Finset.univ.filter fun j : Fin k => j < i).image ps ∧
        (pad (ps i).1, (ps i).2) ∈ codeRel (codeFam lam) H) ↔ goodT Rf ps := by
    intro k ps
    unfold goodT
    constructor
    · intro h i; exact ⟨(hRf _).2 (h i).2, (h i).1⟩
    · intro h i; exact ⟨(h i).2, (hRf _).1 (h i).1⟩
  have hr0 : ∀ w Δ x, 0 ≤ guessRound A w Δ x := by
    intro w Δ x
    unfold guessRound
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro j _
    exact qw_nonneg _ _
  have hinner : ∀ (k : ℕ) (w : Fin t → Bool),
      ∑ ps : Fin k → Xc lam, guessW A w ps *
        (if ∀ i : Fin k, ps i ∉ (Finset.univ.filter fun j : Fin k => j < i).image ps ∧
            (pad (ps i).1, (ps i).2) ∈ codeRel (codeFam lam) H then 1 else 0) =
      ∑ ps : Fin k → Xc lam, (if goodT Rf ps then ∏ i, guessRound A w (pre ps i) (ps i) else 0) := by
    intro k w
    apply Finset.sum_congr rfl
    intro ps _
    by_cases h : goodT Rf ps
    · rw [if_pos ((hcond ps).2 h), if_pos h, mul_one]; rfl
    · rw [if_neg (fun h' => h ((hcond ps).1 h')), if_neg h, mul_zero]
  unfold guessEventPr
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro w _
  rw [hinner m w, hinner (m + 1) w]
  by_cases hw : (2 : ℝ) / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true)
  · rw [if_pos hw, mul_one]
    have hstep := seq_step (guessRound A w) (hr0 w) Rf c hc0 m (fun Δ hΔ hcard => by
      apply round_bound A hQ H w Rf Δ hRf hΔ hw
      apply hA.2 H hH _ _ w
      rw [Set.ncard_coe_finset]
      have : (Δ.card : ℝ) ≤ m := by exact_mod_cast hcard
      have : ((m : ℕ) : ℝ) + 1 ≤ ℓ := by exact_mod_cast hiℓ
      linarith)
    calc c * (((2 : ℝ) ^ t)⁻¹ * ∑ ps : Fin m → Xc lam,
          (if goodT Rf ps then ∏ i, guessRound A w (pre ps i) (ps i) else 0))
        = ((2 : ℝ) ^ t)⁻¹ * (c * ∑ ps : Fin m → Xc lam,
          (if goodT Rf ps then ∏ i, guessRound A w (pre ps i) (ps i) else 0)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hstep (by positivity)
  · rw [if_neg hw, mul_zero, zero_mul, zero_mul, mul_zero]


/-- **Lemma 6.4 (Good guessers from QCMA algorithms)** (arXiv:2602.09385v2, p. 21). Assume a
quantum query algorithm `𝒜` takes a `t(λ)`-bit classical witness, makes `Q(λ) ≥ 1` oracle queries
and decides the instances of size `λ` of the code intersection subset size problem
(Definition 6.1). Then for all `ℓ ≤ 2^λ/3` there is an algorithm `Guesser` which makes no queries
(a distribution on `ℓ`-tuples that does not depend on `H`) such that for every `H ∈ Good`,
`Pr[{(x_i, v_i)}_{i=1}^ℓ ← Guesser(1^ℓ) are pairwise distinct with (x_i ‖ 0^{q−λ}, v_i) ∈ R_{C_λ,H}]
≥ 2^{−t(λ)} · (1/(144Q(λ)²))^ℓ`. -/
theorem solution {lam t : ℕ} {Aux : Type} [Fintype Aux] [DecidableEq Aux]
    (Good : Set (Hash lam)) (A : InputQueryAlg (Xc lam) (ZMod 2) (Fin t → Bool) Aux Bool)
    (hQ : 1 ≤ A.alg.T) (hA : DecidesCISS Good A) :
    ∀ ℓ : ℕ, (ℓ : ℝ) ≤ (2 : ℝ) ^ lam / 3 → ∃ D : (Fin ℓ → Xc lam) → ℝ, IsSubDist D ∧
      ∀ H ∈ Good, ((2 : ℝ) ^ t)⁻¹ * (1 / (144 * (A.alg.T : ℝ) ^ 2)) ^ ℓ ≤
        guessSuccQ (qOf lam) lam D H := by
  classical
  intro ℓ hℓ
  set T := A.alg.T with hTdef
  have hT0 : (0 : ℝ) < T := by exact_mod_cast (by omega : 0 < T)
  have hr0 : ∀ w Δ x, 0 ≤ guessRound A w Δ x := by
    intro w Δ x
    unfold guessRound
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg; intro j _
    exact qw_nonneg _ _
  have hr1 : ∀ w Δ, ∑ x, guessRound A w Δ x ≤ 1 := by
    intro w Δ
    have hinit : ∑ p, Complex.normSq (A.init w p) = 1 := by
      simp only [InputQueryAlg.init]
      rw [Finset.sum_eq_single (A.x₀, 0, (w, A.a₀))]
      · rw [if_pos rfl, Complex.normSq_one]
      · intro b _ hb; rw [if_neg hb, Complex.normSq_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have h1 : ∀ j, ∑ x, A.qmass (fun y => if y ∈ Δ then (1 : ZMod 2) else 0) w j {x} = 1 := by
      intro j
      simp only [InputQueryAlg.qmass]
      rw [qw_single_sum, stepState_norm, hinit]
    have : ∑ x, guessRound A w Δ x = 1 := by
      unfold guessRound
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      exact one_div_mul_cancel (ne_of_gt (by exact_mod_cast (by omega : 0 < A.alg.T)))
    linarith
  have hW0 : ∀ w (ps : Fin ℓ → Xc lam), 0 ≤ guessW A w ps := fun w ps =>
    Finset.prod_nonneg (fun i _ => hr0 _ _ _)
  let D : (Fin ℓ → Xc lam) → ℝ := fun ps => ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ * guessW A w ps
  have hD0 : ∀ ps, 0 ≤ D ps := fun ps =>
    Finset.sum_nonneg (fun w _ => mul_nonneg (by positivity) (hW0 w ps))
  refine ⟨D, ⟨hD0, ?_⟩, ?_⟩
  · have hcard : (Fintype.card (Fin t → Bool) : ℝ) = (2 : ℝ) ^ t := by
      simp [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    calc ∑ ps, D ps = ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ * ∑ ps : Fin ℓ → Xc lam, guessW A w ps := by
          simp only [D]; rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro w _; rw [Finset.mul_sum]
      _ ≤ ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ * 1 := by
          apply Finset.sum_le_sum; intro w _
          exact mul_le_mul_of_nonneg_left (seq_upper (guessRound A w) (hr0 w) (hr1 w) ℓ)
            (by positivity)
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard, mul_one]
          field_simp
  · intro H hH
    set c := 1 / (144 * (T : ℝ) ^ 2) with hc
    have hc0 : 0 ≤ c := by positivity
    -- iterate Claim 6.5
    have hiter : ∀ i, i ≤ ℓ → c ^ i * guessEventPr A H 0 ≤ guessEventPr A H i := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have h1 := claim65 Good A hQ hA H hH ℓ hℓ (i + 1) (by omega) hi
        simp only [Nat.add_sub_cancel] at h1
        have h2 := ih (by omega)
        calc c ^ (i + 1) * guessEventPr A H 0 = c * (c ^ i * guessEventPr A H 0) := by ring
          _ ≤ c * guessEventPr A H i := mul_le_mul_of_nonneg_left h2 hc0
          _ ≤ guessEventPr A H (i + 1) := h1
    -- the empty event: a good witness exists
    have h0 : ((2 : ℝ) ^ t)⁻¹ ≤ guessEventPr A H 0 := by
      obtain ⟨w₀, hw₀⟩ := hA.1 H hH
      unfold guessEventPr
      have hterm : ∀ w : Fin t → Bool, 0 ≤ ((2 : ℝ) ^ t)⁻¹ *
          (if (2 : ℝ) / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true) then 1 else 0) *
          ∑ ps : Fin 0 → Xc lam, guessW A w ps *
            (if ∀ i : Fin 0, ps i ∉ (Finset.univ.filter fun j : Fin 0 => j < i).image ps ∧
                (pad (ps i).1, (ps i).2) ∈ codeRel (codeFam lam) H then 1 else 0) := by
        intro w
        apply mul_nonneg (mul_nonneg (by positivity) (by split_ifs <;> norm_num))
        apply Finset.sum_nonneg; intro ps _
        exact mul_nonneg (Finset.prod_nonneg (fun i _ => hr0 _ _ _)) (by split_ifs <;> norm_num)
      refine le_trans ?_ (Finset.single_le_sum (fun w _ => hterm w) (Finset.mem_univ w₀))
      rw [if_pos hw₀]
      have hps : ∑ ps : Fin 0 → Xc lam, guessW A w₀ ps *
          (if ∀ i : Fin 0, ps i ∉ (Finset.univ.filter fun j : Fin 0 => j < i).image ps ∧
              (pad (ps i).1, (ps i).2) ∈ codeRel (codeFam lam) H then 1 else 0) = 1 := by
        rw [Fintype.sum_unique]
        simp [guessW]
      rw [hps]; simp
    -- the event is contained in the success event
    have hle : guessEventPr A H ℓ ≤ guessSuccQ (qOf lam) lam D H := by
      unfold guessEventPr guessSuccQ
      simp only [D]
      calc ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ *
            (if (2 : ℝ) / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true) then 1 else 0) *
            ∑ ps : Fin ℓ → Xc lam, guessW A w ps *
              (if ∀ i : Fin ℓ, ps i ∉ (Finset.univ.filter fun j : Fin ℓ => j < i).image ps ∧
                  (pad (ps i).1, (ps i).2) ∈ codeRel (codeFam lam) H then 1 else 0)
          ≤ ∑ w : Fin t → Bool, ∑ ps : Fin ℓ → Xc lam,
              (if ValidTupleQ (qOf lam) lam H ps then ((2 : ℝ) ^ t)⁻¹ * guessW A w ps else 0) := by
            apply Finset.sum_le_sum; intro w _
            rw [Finset.mul_sum]
            apply Finset.sum_le_sum; intro ps _
            by_cases hc' : ∀ i : Fin ℓ, ps i ∉ (Finset.univ.filter fun j : Fin ℓ => j < i).image ps ∧
                (pad (ps i).1, (ps i).2) ∈ codeRel (codeFam lam) H
            · have hval : ValidTupleQ (qOf lam) lam H ps := by
                refine ⟨?_, fun i => (hc' i).2⟩
                intro a b hab
                by_contra hne
                rcases lt_or_gt_of_ne hne with hlt | hlt
                · exact (hc' b).1 (Finset.mem_image.2 ⟨a, by simp [hlt], hab⟩)
                · exact (hc' a).1 (Finset.mem_image.2 ⟨b, by simp [hlt], hab.symm⟩)
              rw [if_pos hc', if_pos hval, mul_one]
              have hg : (if (2 : ℝ) / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true)
                  then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
              have hg0 : 0 ≤ (if (2 : ℝ) / 3 ≤ A.outProb (toZ2 (cissOracle lam H Set.univ)) w (· = true)
                  then (1 : ℝ) else 0) := by split_ifs <;> norm_num
              have h2 : (0 : ℝ) < ((2 : ℝ) ^ t)⁻¹ := by positivity
              have h3 := mul_nonneg h2.le (hW0 w ps)
              nlinarith [mul_nonneg h3 (sub_nonneg.2 hg)]
            · rw [if_neg hc', mul_zero, mul_zero]
              split_ifs
              · exact mul_nonneg (by positivity) (hW0 w ps)
              · exact le_rfl
        _ = ∑ ps : Fin ℓ → Xc lam, (if ValidTupleQ (qOf lam) lam H ps then
              ∑ w : Fin t → Bool, ((2 : ℝ) ^ t)⁻¹ * guessW A w ps else 0) := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro ps _
            split_ifs <;> simp
    calc ((2 : ℝ) ^ t)⁻¹ * c ^ ℓ ≤ c ^ ℓ * guessEventPr A H 0 := by
          rw [mul_comm]; exact mul_le_mul_of_nonneg_left h0 (pow_nonneg hc0 _)
      _ ≤ guessEventPr A H ℓ := hiter ℓ le_rfl
      _ ≤ _ := hle
