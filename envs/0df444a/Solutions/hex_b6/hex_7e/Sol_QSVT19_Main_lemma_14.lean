-- Prove2me | solution 1 for QSVT19.Main.lemma_14
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:32:36.69897+00:00
-- url     : https://prove2.me/submissions/3e517410-40ea-4177-9220-32c7edc06c6c

import Definitions.hex_5f.hex_de.Def_QSVT19_Main_Setting

set_option autoImplicit false

open scoped ComplexOrder
open Polynomial Matrix
open QSVT19.Main

set_option linter.unusedSectionVars false

namespace P2M_b67e6255

noncomputable section

structure Gen (ι : Type*) [Fintype ι] [DecidableEq ι] where
  V : Matrix ι ι ℂ
  W : Matrix ι ι ℂ
  P : Matrix ι ι ℂ
  Q : Matrix ι ι ℂ
  p : ℕ
  q : ℕ
  m : ℕ
  φ : Fin p → ι → ℂ
  χ : Fin q → ι → ℂ
  s : Fin m → ℝ
  hmp : m ≤ p
  hmq : m ≤ q
  hWV : W * V = 1
  hVW : V * W = 1
  hW : W = Vᴴ
  hV : V = Wᴴ
  P_herm : Pᴴ = P
  P_idem : P * P = P
  Q_herm : Qᴴ = Q
  Q_idem : Q * Q = Q
  orth_φ : ∀ i j, star (φ i) ⬝ᵥ φ j = if i = j then 1 else 0
  orth_χ : ∀ i j, star (χ i) ⬝ᵥ χ j = if i = j then 1 else 0
  span_φ : P = ∑ i, vecMulVec (φ i) (star (φ i))
  span_χ : Q = ∑ i, vecMulVec (χ i) (star (χ i))
  s_nonneg : ∀ i, 0 ≤ s i
  rel : P * V * Q = ∑ i : Fin m, (s i : ℂ) •
    vecMulVec (φ (Fin.castLE hmp i)) (star (χ (Fin.castLE hmq i)))

namespace Gen

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

lemma inner_mulVec (M : Matrix ι ι ℂ) (x y : ι → ℂ) :
    star x ⬝ᵥ (M *ᵥ y) = star (Mᴴ *ᵥ x) ⬝ᵥ y := by
  rw [star_mulVec, conjTranspose_conjTranspose, dotProduct_mulVec]

lemma conj_inner (x y : ι → ℂ) : star (star x ⬝ᵥ y) = star y ⬝ᵥ x := by
  rw [star_dotProduct, star_star]

lemma rel_swap (G : Gen ι) : G.Q * G.W * G.P = ∑ i : Fin G.m, (G.s i : ℂ) •
    vecMulVec (G.χ (Fin.castLE G.hmq i)) (star (G.φ (Fin.castLE G.hmp i))) := by
  have h := congrArg Matrix.conjTranspose G.rel
  rw [conjTranspose_mul, conjTranspose_mul, G.Q_herm, G.P_herm, ← G.hW,
    conjTranspose_sum] at h
  rw [← Matrix.mul_assoc] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [conjTranspose_smul, conjTranspose_vecMulVec, star_star]
  congr 1
  simp

/-- Swap the two sides. -/
def swap (G : Gen ι) : Gen ι where
  V := G.W
  W := G.V
  P := G.Q
  Q := G.P
  p := G.q
  q := G.p
  m := G.m
  φ := G.χ
  χ := G.φ
  s := G.s
  hmp := G.hmq
  hmq := G.hmp
  hWV := G.hVW
  hVW := G.hWV
  hW := G.hV
  hV := G.hW
  P_herm := G.Q_herm
  P_idem := G.Q_idem
  Q_herm := G.P_herm
  Q_idem := G.P_idem
  orth_φ := G.orth_χ
  orth_χ := G.orth_φ
  span_φ := G.span_χ
  span_χ := G.span_φ
  s_nonneg := G.s_nonneg
  rel := G.rel_swap

variable (G : Gen ι)

def sext (j : Fin G.q) : ℝ := if h : j.val < G.m then G.s ⟨j.val, h⟩ else 0

def perp (i : Fin G.m) : ι → ℂ :=
  ((Real.sqrt (1 - G.s i ^ 2) : ℂ))⁻¹ • ((1 - G.P) *ᵥ (G.V *ᵥ G.χ (Fin.castLE G.hmq i)))

def fam : Fin G.p ⊕ {i : Fin G.m // 0 < G.s i ∧ G.s i < 1} ⊕ {j : Fin G.q // G.sext j = 0} →
    ι → ℂ
  | .inl i => G.φ i
  | .inr (.inl i) => G.perp i.1
  | .inr (.inr j) => G.V *ᵥ G.χ j.1

lemma inner_V (x y : ι → ℂ) : star (G.V *ᵥ x) ⬝ᵥ (G.V *ᵥ y) = star x ⬝ᵥ y := by
  rw [inner_mulVec, mulVec_mulVec, ← G.hW, G.hWV, one_mulVec]

lemma inner_W (x y : ι → ℂ) : star (G.W *ᵥ x) ⬝ᵥ (G.W *ᵥ y) = star x ⬝ᵥ y := by
  rw [inner_mulVec, mulVec_mulVec, ← G.hV, G.hVW, one_mulVec]

lemma inner_P (x y : ι → ℂ) : star x ⬝ᵥ (G.P *ᵥ y) = star (G.P *ᵥ x) ⬝ᵥ y := by
  rw [inner_mulVec, G.P_herm]

lemma P_φ (i : Fin G.p) : G.P *ᵥ G.φ i = G.φ i := by
  rw [G.span_φ, sum_mulVec]
  simp_rw [vecMulVec_mulVec, G.orth_φ]
  simp

lemma Q_χ (j : Fin G.q) : G.Q *ᵥ G.χ j = G.χ j := by
  rw [G.span_χ, sum_mulVec]
  simp_rw [vecMulVec_mulVec, G.orth_χ]
  simp

lemma PVχ (k : Fin G.q) : G.P *ᵥ (G.V *ᵥ G.χ k) = ∑ i : Fin G.m,
    (if Fin.castLE G.hmq i = k then (G.s i : ℂ) • G.φ (Fin.castLE G.hmp i) else 0) := by
  have : G.P *ᵥ (G.V *ᵥ G.χ k) = (G.P * G.V * G.Q) *ᵥ G.χ k := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, G.Q_χ]
  rw [this, G.rel, sum_mulVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mulVec, vecMulVec_mulVec, G.orth_χ]
  split_ifs <;> simp


lemma sext_castLE (i : Fin G.m) : G.sext (Fin.castLE G.hmq i) = G.s i := by
  simp [sext]

lemma PVχ_castLE (i : Fin G.m) :
    G.P *ᵥ (G.V *ᵥ G.χ (Fin.castLE G.hmq i)) = (G.s i : ℂ) • G.φ (Fin.castLE G.hmp i) := by
  rw [G.PVχ, Finset.sum_eq_single i]
  · simp
  · intro b _ hb
    rw [if_neg]
    intro h
    exact hb (Fin.castLE_injective _ h)
  · simp

lemma PVχ_of_sext (k : Fin G.q) (hk : G.sext k = 0) : G.P *ᵥ (G.V *ᵥ G.χ k) = 0 := by
  rw [G.PVχ]
  refine Finset.sum_eq_zero fun i _ => ?_
  split_ifs with h
  · subst h
    rw [sext_castLE] at hk
    simp [hk]
  · rfl

lemma inner_PP (x y : ι → ℂ) : star (G.P *ᵥ x) ⬝ᵥ (G.P *ᵥ y) = star x ⬝ᵥ (G.P *ᵥ y) := by
  rw [← inner_P, mulVec_mulVec, G.P_idem]

lemma inner_one_sub_P (x y : ι → ℂ) : star ((1 - G.P) *ᵥ x) ⬝ᵥ ((1 - G.P) *ᵥ y) =
    star x ⬝ᵥ y - star (G.P *ᵥ x) ⬝ᵥ (G.P *ᵥ y) := by
  have h1 := G.inner_PP x y
  have h2 := G.inner_P x y
  simp only [sub_mulVec, one_mulVec, star_sub, sub_dotProduct, dotProduct_sub]
  rw [h1, ← h2]
  ring

lemma inner_one_sub_P' (x y : ι → ℂ) : star ((1 - G.P) *ᵥ x) ⬝ᵥ y =
    star x ⬝ᵥ y - star (G.P *ᵥ x) ⬝ᵥ y := by
  simp only [sub_mulVec, one_mulVec, star_sub, sub_dotProduct]

lemma φ_one_sub_P (i : Fin G.p) (x : ι → ℂ) : star (G.φ i) ⬝ᵥ ((1 - G.P) *ᵥ x) = 0 := by
  rw [inner_mulVec, conjTranspose_sub, conjTranspose_one, G.P_herm, sub_mulVec, one_mulVec,
    G.P_φ, sub_self, star_zero, zero_dotProduct]

lemma inner_perp_raw (i i' : Fin G.m) :
    star ((1 - G.P) *ᵥ (G.V *ᵥ G.χ (Fin.castLE G.hmq i))) ⬝ᵥ
      ((1 - G.P) *ᵥ (G.V *ᵥ G.χ (Fin.castLE G.hmq i'))) =
      if i = i' then 1 - (G.s i : ℂ) ^ 2 else 0 := by
  rw [inner_one_sub_P, inner_V, PVχ_castLE, PVχ_castLE, star_smul, smul_dotProduct,
    dotProduct_smul, G.orth_χ, G.orth_φ]
  by_cases h : i = i'
  · subst h
    simp [sq]
  · have h' : Fin.castLE G.hmq i ≠ Fin.castLE G.hmq i' := fun e => h (Fin.castLE_injective _ e)
    have h'' : Fin.castLE G.hmp i ≠ Fin.castLE G.hmp i' := fun e => h (Fin.castLE_injective _ e)
    simp [h, h', h'']

lemma s_sq_le_one (i : Fin G.m) : G.s i ^ 2 ≤ 1 := by
  have h := G.inner_perp_raw i i
  rw [if_pos rfl] at h
  have h0 := dotProduct_star_self_nonneg ((1 - G.P) *ᵥ (G.V *ᵥ G.χ (Fin.castLE G.hmq i)))
  rw [h] at h0
  have h1 : (0:ℂ) ≤ ((1 - G.s i ^ 2 : ℝ) : ℂ) := by push_cast; exact h0
  have := Complex.zero_le_real.mp h1
  linarith

lemma s_le_one (i : Fin G.m) : G.s i ≤ 1 := by
  nlinarith [G.s_sq_le_one i, G.s_nonneg i]

lemma one_sub_P_V_χ_eq (i : Fin G.m) : (1 - G.P) *ᵥ (G.V *ᵥ G.χ (Fin.castLE G.hmq i)) =
    ((Real.sqrt (1 - G.s i ^ 2) : ℂ)) • G.perp i := by
  by_cases h : Real.sqrt (1 - G.s i ^ 2) = 0
  · have hs : 1 - G.s i ^ 2 = 0 := by
      have := Real.sqrt_eq_zero'.mp h
      linarith [G.s_sq_le_one i]
    rw [h, Complex.ofReal_zero, zero_smul]
    have hn := G.inner_perp_raw i i
    rw [if_pos rfl] at hn
    have : (1:ℂ) - (G.s i : ℂ) ^ 2 = 0 := by exact_mod_cast hs
    rw [this] at hn
    exact dotProduct_star_self_eq_zero.mp hn
  · unfold perp
    rw [smul_smul, mul_inv_cancel₀ (by exact_mod_cast h), one_smul]

lemma V_χ_decomp (i : Fin G.m) : G.V *ᵥ G.χ (Fin.castLE G.hmq i) =
    (G.s i : ℂ) • G.φ (Fin.castLE G.hmp i) + ((Real.sqrt (1 - G.s i ^ 2) : ℂ)) • G.perp i := by
  rw [← G.PVχ_castLE, ← G.one_sub_P_V_χ_eq, sub_mulVec, one_mulVec]
  abel

lemma V_χ_of_one (i : Fin G.m) (h1 : G.s i = 1) :
    G.V *ᵥ G.χ (Fin.castLE G.hmq i) = G.φ (Fin.castLE G.hmp i) := by
  rw [G.V_χ_decomp, h1]
  simp

lemma W_perp (i : Fin G.m) (hi : G.s i < 1) : G.W *ᵥ G.perp i =
    ((Real.sqrt (1 - G.s i ^ 2) : ℂ)) • G.χ (Fin.castLE G.hmq i) - (G.s i : ℂ) • G.swap.perp i := by
  have hWφ : G.W *ᵥ G.φ (Fin.castLE G.hmp i) =
      (G.s i : ℂ) • G.χ (Fin.castLE G.hmq i) + ((Real.sqrt (1 - G.s i ^ 2) : ℂ)) • G.swap.perp i :=
    G.swap.V_χ_decomp i
  have hc : 0 < Real.sqrt (1 - G.s i ^ 2) := Real.sqrt_pos.mpr (by nlinarith [G.s_nonneg i])
  have hc2 : Real.sqrt (1 - G.s i ^ 2) ^ 2 = 1 - G.s i ^ 2 :=
    Real.sq_sqrt (by nlinarith [G.s_nonneg i])
  have hWV : G.W *ᵥ (G.V *ᵥ G.χ (Fin.castLE G.hmq i)) = G.χ (Fin.castLE G.hmq i) := by
    rw [mulVec_mulVec, G.hWV, one_mulVec]
  have hP := G.PVχ_castLE i
  generalize G.swap.perp i = sp at hWφ ⊢
  have hperp : G.perp i = ((Real.sqrt (1 - G.s i ^ 2) : ℂ))⁻¹ •
      ((1 - G.P) *ᵥ (G.V *ᵥ G.χ (Fin.castLE G.hmq i))) := rfl
  rw [hperp, mulVec_smul, sub_mulVec, one_mulVec, mulVec_sub, hWV, hP, mulVec_smul, hWφ]
  have hc0 : (Real.sqrt (1 - G.s i ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have hc2' : (Real.sqrt (1 - G.s i ^ 2) : ℂ) ^ 2 = 1 - (G.s i : ℂ) ^ 2 := by exact_mod_cast hc2
  have hinv : ((Real.sqrt (1 - G.s i ^ 2) : ℂ))⁻¹ * (Real.sqrt (1 - G.s i ^ 2) : ℂ) = 1 :=
    inv_mul_cancel₀ hc0
  ext k
  simp only [Pi.smul_apply, Pi.sub_apply, Pi.add_apply, smul_eq_mul]
  linear_combination (-((Real.sqrt (1 - G.s i ^ 2) : ℂ))⁻¹ * G.χ (Fin.castLE G.hmq i) k) * hc2' +
    ((Real.sqrt (1 - G.s i ^ 2) : ℂ) * G.χ (Fin.castLE G.hmq i) k - (G.s i : ℂ) * sp k) * hinv

lemma φ_perp (i : Fin G.p) (i' : Fin G.m) : star (G.φ i) ⬝ᵥ G.perp i' = 0 := by
  unfold perp
  rw [dotProduct_smul, φ_one_sub_P, smul_zero]

lemma φ_Vχ (i : Fin G.p) (j : Fin G.q) (hj : G.sext j = 0) :
    star (G.φ i) ⬝ᵥ (G.V *ᵥ G.χ j) = 0 := by
  rw [← G.P_φ i, ← inner_P, G.PVχ_of_sext j hj, dotProduct_zero]

lemma perp_perp (i i' : Fin G.m) (hi : G.s i < 1) :
    star (G.perp i) ⬝ᵥ G.perp i' = if i = i' then 1 else 0 := by
  unfold perp
  rw [star_smul, smul_dotProduct, dotProduct_smul, inner_perp_raw]
  by_cases h : i = i'
  · subst h
    rw [if_pos rfl, if_pos rfl]
    have hc : 0 < Real.sqrt (1 - G.s i ^ 2) := Real.sqrt_pos.mpr (by nlinarith [G.s_nonneg i])
    have hc2 : Real.sqrt (1 - G.s i ^ 2) ^ 2 = 1 - G.s i ^ 2 :=
      Real.sq_sqrt (by nlinarith [G.s_nonneg i])
    have hc0 : (Real.sqrt (1 - G.s i ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
    have hc2' : (Real.sqrt (1 - G.s i ^ 2) : ℂ) ^ 2 = 1 - (G.s i : ℂ) ^ 2 := by
      exact_mod_cast hc2
    rw [← hc2']
    simp only [smul_eq_mul, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    field_simp
  · rw [if_neg h, if_neg h, smul_zero, smul_zero]

lemma perp_Vχ (i : Fin G.m) (hi : 0 < G.s i) (j : Fin G.q) (hj : G.sext j = 0) :
    star (G.perp i) ⬝ᵥ (G.V *ᵥ G.χ j) = 0 := by
  have hne : Fin.castLE G.hmq i ≠ j := by
    intro h
    rw [← h, sext_castLE] at hj
    linarith
  unfold perp
  rw [star_smul, smul_dotProduct, inner_one_sub_P', inner_V, G.orth_χ, if_neg hne, ← inner_P,
    G.PVχ_of_sext j hj, dotProduct_zero, sub_zero, smul_zero]

lemma Vχ_Vχ (j j' : Fin G.q) :
    star (G.V *ᵥ G.χ j) ⬝ᵥ (G.V *ᵥ G.χ j') = if j = j' then 1 else 0 := by
  rw [inner_V, G.orth_χ]

theorem fam_orth (a b) : star (G.fam a) ⬝ᵥ G.fam b = if a = b then 1 else 0 := by
  rcases a with i | ⟨i, hi⟩ | ⟨j, hj⟩ <;> rcases b with i' | ⟨i', hi'⟩ | ⟨j', hj'⟩ <;>
    simp only [fam]
  · rw [G.orth_φ]; simp
  · rw [G.φ_perp]; simp
  · rw [G.φ_Vχ _ _ hj']; simp
  · rw [← conj_inner, G.φ_perp]; simp
  · rw [G.perp_perp i i' hi.2]; simp
  · rw [G.perp_Vχ i hi.1 j' hj']; simp
  · rw [← conj_inner, G.φ_Vχ _ _ hj]; simp
  · rw [← conj_inner, G.perp_Vχ _ hi'.1 _ hj]; simp
  · rw [G.Vχ_Vχ]; simp

lemma P_perp (i : Fin G.m) : G.P *ᵥ G.perp i = 0 := by
  unfold perp
  rw [mulVec_smul, mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, G.P_idem, sub_self,
    zero_mulVec, smul_zero]

theorem orth_imp (v : ι → ℂ) (h : ∀ a, star (G.fam a) ⬝ᵥ v = 0) :
    ∀ b, star (G.swap.fam b) ⬝ᵥ (G.W *ᵥ v) = 0 := by
  intro b
  rcases b with j | ⟨i, hi⟩ | ⟨j, hj⟩
  · show star (G.χ j) ⬝ᵥ (G.W *ᵥ v) = 0
    rw [inner_mulVec, ← G.hV]
    by_cases hj : G.sext j = 0
    · exact h (.inr (.inr ⟨j, hj⟩))
    · have hjm : j.val < G.m := by
        by_contra hc
        apply hj
        simp [sext, hc]
      have hji : Fin.castLE G.hmq ⟨j.val, hjm⟩ = j := Fin.ext rfl
      have hsi : G.s ⟨j.val, hjm⟩ ≠ 0 := by
        rw [← sext_castLE, hji]
        exact hj
      have hpos : 0 < G.s ⟨j.val, hjm⟩ := lt_of_le_of_ne (G.s_nonneg _) (Ne.symm hsi)
      rw [← hji, G.V_χ_decomp, star_add, add_dotProduct, star_smul, star_smul, smul_dotProduct,
        smul_dotProduct]
      have h1 : star (G.φ (Fin.castLE G.hmp ⟨j.val, hjm⟩)) ⬝ᵥ v = 0 := h (.inl _)
      rw [h1, smul_zero, zero_add]
      by_cases hlt : G.s ⟨j.val, hjm⟩ < 1
      · have h2 : star (G.perp ⟨j.val, hjm⟩) ⬝ᵥ v = 0 := h (.inr (.inl ⟨_, hpos, hlt⟩))
        rw [h2, smul_zero]
      · have h3 : G.s ⟨j.val, hjm⟩ = 1 := le_antisymm (G.s_le_one _) (not_lt.mp hlt)
        rw [h3]
        simp
  · show star (G.swap.perp i) ⬝ᵥ (G.W *ᵥ v) = 0
    rw [inner_mulVec, ← G.hV]
    have hW := G.swap.W_perp i hi.2
    change G.V *ᵥ G.swap.perp i = ((Real.sqrt (1 - G.s i ^ 2) : ℂ)) • G.φ (Fin.castLE G.hmp i) -
      (G.s i : ℂ) • G.perp i at hW
    have h1 : star (G.φ (Fin.castLE G.hmp i)) ⬝ᵥ v = 0 := h (.inl _)
    have h2 : star (G.perp i) ⬝ᵥ v = 0 := h (.inr (.inl ⟨i, hi⟩))
    rw [hW, star_sub, sub_dotProduct, star_smul, star_smul, smul_dotProduct, smul_dotProduct, h1,
      h2, smul_zero, smul_zero, sub_zero]
  · show star (G.W *ᵥ G.φ j) ⬝ᵥ (G.W *ᵥ v) = 0
    rw [G.inner_W]
    exact h (.inl j)

theorem orth_iff (v : ι → ℂ) :
    (∀ a, star (G.fam a) ⬝ᵥ v = 0) ↔ (∀ b, star (G.swap.fam b) ⬝ᵥ (G.W *ᵥ v) = 0) := by
  refine ⟨G.orth_imp v, fun h a => ?_⟩
  have hVW : G.V *ᵥ (G.W *ᵥ v) = v := by rw [mulVec_mulVec, G.hVW, one_mulVec]
  have key := G.swap.orth_imp (G.W *ᵥ v) h
  change ∀ b, star (G.swap.swap.fam b) ⬝ᵥ (G.V *ᵥ (G.W *ᵥ v)) = 0 at key
  rw [hVW] at key
  rcases a with i | ⟨i, hi⟩ | ⟨j, hj⟩
  · exact key (.inl i)
  · exact key (.inr (.inl ⟨i, hi⟩))
  · exact key (.inr (.inr ⟨j, hj⟩))

/-- The tilde-side generic data of an SVD. -/
def ofSVD {U Proj Projt : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (hProj : IsStarProjection Proj) (hProjt : IsStarProjection Projt)
    (S : ProjUnitarySVD U Proj Projt) : Gen ι where
  V := U
  W := Uᴴ
  P := Projt
  Q := Proj
  p := S.dt
  q := S.d
  m := min S.d S.dt
  φ := S.ψt
  χ := S.ψ
  s := S.ς
  hmp := min_le_right S.d S.dt
  hmq := min_le_left S.d S.dt
  hWV := by
    have := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  hVW := by
    have := Matrix.mem_unitaryGroup_iff.mp hU
    rwa [Matrix.star_eq_conjTranspose] at this
  hW := rfl
  hV := (conjTranspose_conjTranspose U).symm
  P_herm := by
    have := hProjt.isSelfAdjoint
    rwa [IsSelfAdjoint, Matrix.star_eq_conjTranspose] at this
  P_idem := hProjt.isIdempotentElem
  Q_herm := by
    have := hProj.isSelfAdjoint
    rwa [IsSelfAdjoint, Matrix.star_eq_conjTranspose] at this
  Q_idem := hProj.isIdempotentElem
  orth_φ := S.orthonormal_ψt
  orth_χ := S.orthonormal_ψ
  span_φ := S.span_ψt
  span_χ := S.span_ψ
  s_nonneg := S.ς_nonneg
  rel := S.svd

end Gen

end

end P2M_b67e6255


theorem solution {ι : Type*} [Fintype ι] [DecidableEq ι] (U Proj Projt : Matrix ι ι ℂ) (hU : U ∈ Matrix.unitaryGroup ι ℂ) (hProj : IsStarProjection Proj) (hProjt : IsStarProjection Projt) (S : ProjUnitarySVD U Proj Projt) :
    (∀ i, S.ς i = 1 → U *ᵥ S.ψmin i = S.ψtmin i) ∧ (∀ i, 0 < S.ς i → S.ς i < 1 → U *ᵥ S.ψmin i = (S.ς i : ℂ) • S.ψtmin i + (Real.sqrt (1 - S.ς i ^ 2) : ℂ) • S.ψtperp i ∧ U *ᵥ S.ψperp i = (Real.sqrt (1 - S.ς i ^ 2) : ℂ) • S.ψtmin i - (S.ς i : ℂ) • S.ψtperp i) ∧ (∀ v : ι → ℂ, (∀ a, star (S.orthoFamily a) ⬝ᵥ v = 0) ↔ (∀ b, star (S.orthoFamilyTilde b) ⬝ᵥ (U *ᵥ v) = 0)) ∧ (∀ i, 0 < S.ς i → S.ς i < 1 → Proj *ᵥ S.ψperp i = 0 ∧ Projt *ᵥ S.ψtperp i = 0) ∧ (∀ j : Fin S.dt, S.ςextT j = 0 → Proj *ᵥ (Uᴴ *ᵥ S.ψt j) = 0) ∧ (∀ j : Fin S.d, S.ςext j = 0 → Projt *ᵥ (U *ᵥ S.ψ j) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i h1
    exact (P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).V_χ_of_one i h1
  · intro i _ hlt
    exact ⟨(P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).V_χ_decomp i,
      (P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).swap.W_perp i hlt⟩
  · intro v
    have key := (P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).swap.orth_iff v
    constructor
    · intro h b
      have h' : ∀ a, star ((P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).swap.fam a) ⬝ᵥ v = 0 := by
        intro a
        rcases a with i | ⟨i, hi⟩ | ⟨j, hj⟩
        · exact h (.inl i)
        · exact h (.inr (.inl ⟨i, hi⟩))
        · exact h (.inr (.inr ⟨j, hj⟩))
      have h'' := key.mp h'
      rcases b with j | ⟨i, hi⟩ | ⟨j, hj⟩
      · exact h'' (.inl j)
      · exact h'' (.inr (.inl ⟨i, hi⟩))
      · exact h'' (.inr (.inr ⟨j, hj⟩))
    · intro h a
      have h' : ∀ b, star ((P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).swap.swap.fam b) ⬝ᵥ
          ((P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).swap.W *ᵥ v) = 0 := by
        intro b
        rcases b with j | ⟨i, hi⟩ | ⟨j, hj⟩
        · exact h (.inl j)
        · exact h (.inr (.inl ⟨i, hi⟩))
        · exact h (.inr (.inr ⟨j, hj⟩))
      have h'' := key.mpr h'
      rcases a with i | ⟨i, hi⟩ | ⟨j, hj⟩
      · exact h'' (.inl i)
      · exact h'' (.inr (.inl ⟨i, hi⟩))
      · exact h'' (.inr (.inr ⟨j, hj⟩))
  · intro i _ _
    exact ⟨(P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).swap.P_perp i,
      (P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).P_perp i⟩
  · intro j hj
    exact (P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).swap.PVχ_of_sext j hj
  · intro j hj
    exact (P2M_b67e6255.Gen.ofSVD hU hProj hProjt S).PVχ_of_sext j hj
