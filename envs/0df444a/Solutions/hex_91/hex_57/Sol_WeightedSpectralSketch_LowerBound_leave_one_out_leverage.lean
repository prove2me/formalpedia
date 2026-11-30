-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.leave_one_out_leverage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:12:24.011683+00:00
-- url     : https://prove2.me/submissions/bfe64220-993e-4b38-8061-334f259df9cf

import Mathlib
import Definitions.hex_d0.hex_58.Def_WeightedSpectralSketch_LowerBound_Leverage

open Matrix
open scoped ENNReal

namespace WeightedSpectralSketch.LowerBound.LEVAux

lemma decomp {ι : Type*} [Fintype ι] (K : Submodule ℝ (ι → ℝ)) (c : ι → ℝ) :
    ∃ y ∈ K, ∀ k ∈ K, (c - y) ⬝ᵥ k = 0 := by
  let e := WithLp.linearEquiv 2 ℝ (ι → ℝ)
  let K' : Submodule ℝ (EuclideanSpace ℝ ι) := K.comap e.toLinearMap
  obtain ⟨y, hy, z, hz, hc⟩ := K'.exists_add_mem_mem_orthogonal (WithLp.toLp 2 c)
  refine ⟨e y, hy, fun k hk => ?_⟩
  have hk' : WithLp.toLp 2 k ∈ K' := by simpa [K', e] using hk
  have h1 := (Submodule.mem_orthogonal K' z).1 hz _ hk'
  have h2 : c - e y = WithLp.ofLp z := by
    have := congrArg WithLp.ofLp hc
    simp [e] at this ⊢
    rw [this]; simp
  rw [h2]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
  simpa using h1

lemma sq_split {ι : Type*} [Fintype ι] (p c : ι → ℝ) (h : p ⬝ᵥ (c - p) = 0) :
    ∑ i, c i ^ 2 = ∑ i, p i ^ 2 + ∑ i, (c i - p i) ^ 2 := by
  have key : ∀ i, c i ^ 2 = p i ^ 2 + (c i - p i) ^ 2 + 2 * (p i * (c i - p i)) := by
    intro i; ring
  simp_rw [key, Finset.sum_add_distrib, ← Finset.mul_sum]
  have : ∑ i, p i * (c i - p i) = 0 := by simpa [dotProduct] using h
  rw [this]; ring

lemma sq_le_of_orth {ι : Type*} [Fintype ι] (p c : ι → ℝ) (h : p ⬝ᵥ (c - p) = 0) :
    ∑ i, p i ^ 2 ≤ ∑ i, c i ^ 2 := by
  rw [sq_split p c h]
  have : 0 ≤ ∑ i, (c i - p i) ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

lemma lev_eq_top {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : ¬ ∃ c : ι → ℝ, ∑ i, c i • U i = v) : lev U v = ⊤ := by
  unfold lev
  simp only [iInf_eq_top]
  intro c hc
  exact absurd ⟨c, hc⟩ h

lemma exists_rep_of_lev_ne_top {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : lev U v ≠ ⊤) : ∃ c : ι → ℝ, ∑ i, c i • U i = v := by
  by_contra h'
  exact h (lev_eq_top U v h')

lemma lev_le_of_rep {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ) (c : ι → ℝ)
    (hc : ∑ i, c i • U i = v) : lev U v ≤ ENNReal.ofReal (∑ i, c i ^ 2) := by
  unfold lev
  exact iInf₂_le c hc

lemma lev_eq_of_min {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ) (c : ι → ℝ)
    (hc : ∑ i, c i • U i = v)
    (hmin : ∀ c' : ι → ℝ, ∑ i, c' i • U i = v → ∑ i, c i ^ 2 ≤ ∑ i, c' i ^ 2) :
    lev U v = ENNReal.ofReal (∑ i, c i ^ 2) := by
  apply le_antisymm (lev_le_of_rep U v c hc)
  unfold lev
  exact le_iInf₂ fun c' hc' => ENNReal.ofReal_le_ofReal (hmin c' hc')

/-- Existence of a minimizer (general target type). -/
lemma exists_min {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : ∃ c : ι → ℝ, ∑ i, c i • U i = v) :
    ∃ c : ι → ℝ, ∑ i, c i • U i = v ∧
      ∀ c' : ι → ℝ, ∑ i, c' i • U i = v → ∑ i, c i ^ 2 ≤ ∑ i, c' i ^ 2 := by
  obtain ⟨c0, hc0⟩ := h
  let L : (ι → ℝ) →ₗ[ℝ] (m → ℝ) := Fintype.linearCombination ℝ U
  have hL : ∀ c, L c = ∑ i, c i • U i := fun c => Fintype.linearCombination_apply ℝ U c
  obtain ⟨y, hy, horth⟩ := decomp (LinearMap.ker L) c0
  have hy0 : ∑ i, y i • U i = 0 := by rw [← hL]; exact hy
  have hp : ∑ i, (c0 - y) i • U i = v := by
    rw [← hL, map_sub, hL, hL, hc0, hy0, sub_zero]
  refine ⟨c0 - y, hp, fun c' hc' => sq_le_of_orth _ _ (horth _ ?_)⟩
  rw [LinearMap.mem_ker, map_sub, hL, hL, hc', hp, sub_self]

lemma colMat_mulVec {ι d : Type*} [Fintype ι] (U : ι → d → ℝ) (c : ι → ℝ) :
    colMat U *ᵥ c = ∑ i, c i • U i := by
  funext r
  simp [colMat, mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma tmul_dot {ι d : Type*} [Fintype ι] [Fintype d] (M : Matrix d ι ℝ) (x : d → ℝ)
    (w : ι → ℝ) : (Mᵀ *ᵥ x) ⬝ᵥ w = x ⬝ᵥ (M *ᵥ w) := by
  rw [dotProduct_mulVec, mulVec_transpose]

/-- Key lemma: a representable target has a representation in the row space. -/
lemma exists_rowspace_rep {ι d : Type*} [Fintype ι] [Fintype d] (M : Matrix d ι ℝ)
    (v : d → ℝ) (h : ∃ c, M *ᵥ c = v) : ∃ x : d → ℝ, M *ᵥ (Mᵀ *ᵥ x) = v := by
  obtain ⟨c0, hc0⟩ := h
  obtain ⟨y, hy, horth⟩ := decomp (LinearMap.range Mᵀ.mulVecLin) c0
  obtain ⟨x, rfl⟩ := hy
  refine ⟨x, ?_⟩
  have hz : M *ᵥ (c0 - Mᵀ.mulVecLin x) = 0 := by
    have h1 := horth (Mᵀ *ᵥ (M *ᵥ (c0 - Mᵀ.mulVecLin x))) ⟨_, rfl⟩
    rw [dotProduct_comm, tmul_dot] at h1
    exact dotProduct_self_eq_zero.1 h1
  rw [mulVec_sub, sub_eq_zero] at hz
  rw [← hc0, hz]; rfl

/-- The row-space representation is a minimizer. -/
lemma rowspace_min {ι d : Type*} [Fintype ι] [Fintype d] (M : Matrix d ι ℝ) (x : d → ℝ)
    (c : ι → ℝ) (hc : M *ᵥ c = M *ᵥ (Mᵀ *ᵥ x)) :
    (Mᵀ *ᵥ x) ⬝ᵥ (c - Mᵀ *ᵥ x) = 0 := by
  rw [tmul_dot, mulVec_sub, hc, sub_self, dotProduct_zero]


lemma claimA {d : Type*} [Fintype d] {m : ℕ} (U : Fin m → d → ℝ) (i : Fin m) (p : Fin m → ℝ)
    (hrep : ∑ j, p j • U j = U i) (hdiag : ∑ j, p j ^ 2 = p i) (ha : p i ≤ 1 / 2) :
    lev (fun j : {j : Fin m // j ≠ i} => U j.1) (U i) ≤ 1 := by
  have h1a : 0 < 1 - p i := by linarith
  have hsplit := Fintype.sum_eq_add_sum_subtype_ne (fun j => p j • U j) i
  have hsplit2 := Fintype.sum_eq_add_sum_subtype_ne (fun j => p j ^ 2) i
  have hrest : ∑ j : {j : Fin m // j ≠ i}, p j.1 • U j.1 = (1 - p i) • U i := by
    rw [hrep] at hsplit
    rw [sub_smul, one_smul, eq_sub_iff_add_eq, add_comm]; exact hsplit.symm
  let c : {j : Fin m // j ≠ i} → ℝ := fun j => p j.1 / (1 - p i)
  have hc : ∑ j, c j • U j.1 = U i := by
    have : ∑ j, c j • U j.1 = (1 - p i)⁻¹ • ∑ j : {j : Fin m // j ≠ i}, p j.1 • U j.1 := by
      rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
      simp only [c, div_eq_inv_mul, mul_smul]
    rw [this, hrest, smul_smul, inv_mul_cancel₀ h1a.ne', one_smul]
  refine le_trans (lev_le_of_rep _ _ c hc) ?_
  apply ENNReal.ofReal_le_one.2
  have hsq : ∑ j, c j ^ 2 = (∑ j : {j : Fin m // j ≠ i}, p j.1 ^ 2) / (1 - p i) ^ 2 := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun j _ => ?_
    simp only [c, div_pow]
  rw [hsq, div_le_one (by positivity)]
  have : ∑ j : {j : Fin m // j ≠ i}, p j.1 ^ 2 = p i - p i ^ 2 := by linarith
  rw [this]
  nlinarith

end WeightedSpectralSketch.LowerBound.LEVAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.LEVAux

theorem solution {d : Type*} [Fintype d] {m : ℕ} (U : Fin m → d → ℝ) :
    (((Finset.univ.filter fun i : Fin m =>
        1 < lev (fun j : {j : Fin m // j ≠ i} => U j.1) (U i)).card : ℕ) : ℝ) / m ≤
      2 * ((colMat U).rank : ℝ) / m := by
  classical
  set M := colMat U with hM
  have hUi : ∀ i, M *ᵥ (Pi.single i 1 : Fin m → ℝ) = U i := by
    intro i; rw [colMat_mulVec]; simp [Pi.single_apply]
  have hx : ∀ i, ∃ x : d → ℝ, M *ᵥ (Mᵀ *ᵥ x) = U i :=
    fun i => exists_rowspace_rep M (U i) ⟨_, hUi i⟩
  choose x hx using hx
  set p : Fin m → Fin m → ℝ := fun i => Mᵀ *ᵥ x i with hp
  have hrep : ∀ i, ∑ j, p i j • U j = U i := fun i => by rw [← colMat_mulVec, ← hM]; exact hx i
  have hdiag : ∀ i, ∑ j, p i j ^ 2 = p i i := by
    intro i
    have h := rowspace_min M (x i) (Pi.single i 1) (by rw [hUi, hx])
    rw [dotProduct_sub, dotProduct_single, mul_one, sub_eq_zero] at h
    show ∑ j, (Mᵀ *ᵥ x i) j ^ 2 = (Mᵀ *ᵥ x i) i
    rw [h]; simp [dotProduct, sq]
  -- the projection
  let P : Matrix (Fin m) (Fin m) ℝ := Matrix.of fun j i => p i j
  have hPc : ∀ c, P *ᵥ c = Mᵀ *ᵥ ∑ i, c i • x i := by
    intro c
    rw [mulVec_sum]
    funext j
    simp [P, p, mulVec_smul, mulVec, dotProduct, Finset.sum_apply, mul_comm]
  set W := LinearMap.range Mᵀ.mulVecLin
  have hproj : LinearMap.IsProj W P.mulVecLin := by
    constructor
    · intro c; exact ⟨_, (hPc c).symm⟩
    · intro w hw
      obtain ⟨y, rfl⟩ := hw
      set w := Mᵀ.mulVecLin y
      have hz1 : P *ᵥ w - w = Mᵀ *ᵥ (∑ i, w i • x i - y) := by
        rw [mulVec_sub, hPc]; rfl
      have hz2 : M *ᵥ (P *ᵥ w - w) = 0 := by
        have e : M *ᵥ (Mᵀ *ᵥ ∑ i, w i • x i) = M *ᵥ w := by
          rw [mulVec_sum, mulVec_sum]
          simp only [mulVec_smul, hx]
          rw [hM, colMat_mulVec]
        rw [hPc, mulVec_sub, e, sub_self]
      have hzz : (P *ᵥ w - w) ⬝ᵥ (P *ᵥ w - w) = 0 := by
        conv_lhs => arg 1; rw [hz1]
        rw [tmul_dot, hz2, dotProduct_zero]
      have := dotProduct_self_eq_zero.1 hzz
      show P *ᵥ w = w
      exact sub_eq_zero.1 this
  have htr := hproj.trace
  have htr2 : LinearMap.trace ℝ _ P.mulVecLin = P.trace := Matrix.trace_toLin'_eq P
  have hrank : (Module.finrank ℝ W : ℝ) = (M.rank : ℝ) := by
    rw [← rank_transpose M]; rfl
  have hsum : ∑ i, p i i = (M.rank : ℝ) := by
    rw [← hrank, ← htr, htr2]; rfl
  -- counting
  have hsub : (Finset.univ.filter fun i : Fin m =>
        1 < lev (fun j : {j : Fin m // j ≠ i} => U j.1) (U i)) ⊆
      Finset.univ.filter fun i : Fin m => 1 / 2 < p i i := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    by_contra hcon
    push Not at hcon
    exact absurd (claimA U i (p i) (hrep i) (hdiag i) hcon) (not_le.2 hi)
  have hnn : ∀ i, 0 ≤ p i i := fun i => by
    rw [← hdiag]; exact Finset.sum_nonneg fun j _ => sq_nonneg _
  have hcardT : ((Finset.univ.filter fun i : Fin m => 1 / 2 < p i i).card : ℝ) * (1 / 2) ≤
      (M.rank : ℝ) := by
    rw [← hsum]
    calc ((Finset.univ.filter fun i : Fin m => 1 / 2 < p i i).card : ℝ) * (1 / 2)
        = ∑ i ∈ Finset.univ.filter (fun i : Fin m => 1 / 2 < p i i), (1 / 2 : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin m => 1 / 2 < p i i), p i i :=
          Finset.sum_le_sum fun i hi => (Finset.mem_filter.1 hi).2.le
      _ ≤ ∑ i, p i i := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun i _ _ => hnn i
  have hcard := Finset.card_le_card hsub
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg m)
  have : ((Finset.univ.filter fun i : Fin m =>
        1 < lev (fun j : {j : Fin m // j ≠ i} => U j.1) (U i)).card : ℝ) ≤
      ((Finset.univ.filter fun i : Fin m => 1 / 2 < p i i).card : ℝ) := by exact_mod_cast hcard
  linarith
