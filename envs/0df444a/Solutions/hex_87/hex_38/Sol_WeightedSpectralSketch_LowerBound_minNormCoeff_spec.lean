-- Prove2me | solution 1 for WeightedSpectralSketch.LowerBound.minNormCoeff_spec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T04:18:53.983827+00:00
-- url     : https://prove2.me/submissions/25c23657-f2e8-4fba-bd56-00d643a26c76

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

end WeightedSpectralSketch.LowerBound.LEVAux

open WeightedSpectralSketch.LowerBound WeightedSpectralSketch.LowerBound.LEVAux

theorem solution {ι m : Type*} [Fintype ι] (U : ι → m → ℝ) (v : m → ℝ)
    (h : ∃ c : ι → ℝ, ∑ i, c i • U i = v) :
    ∑ i, minNormCoeff U v i • U i = v ∧
      lev U v = ENNReal.ofReal (∑ i, minNormCoeff U v i ^ 2) := by
  have hex : ∃ c : ι → ℝ, ∑ i, c i • U i = v ∧
      ∀ c' : ι → ℝ, ∑ i, c' i • U i = v → ∑ i, c i ^ 2 ≤ ∑ i, c' i ^ 2 := exists_min U v h
  have hdef : minNormCoeff U v = hex.choose := by
    unfold minNormCoeff
    rw [dif_pos hex]
  rw [hdef]
  exact ⟨hex.choose_spec.1, lev_eq_of_min U v _ hex.choose_spec.1 hex.choose_spec.2⟩
