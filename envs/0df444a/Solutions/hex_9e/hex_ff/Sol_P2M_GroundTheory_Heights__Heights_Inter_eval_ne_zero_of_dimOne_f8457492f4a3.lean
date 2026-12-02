-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_eval_ne_zero_of_dimOne_f8457492f4a3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T15:48:05.617605+00:00
-- url     : https://prove2.me/submissions/bfe6ff67-3816-496c-96d1-46b322676785

import Mathlib
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_f4.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsArith
import Definitions.hex_1b.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsMultiHomogTwoXc
import Definitions.hex_af.hex_c4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_MultAtHorizontalEqZero
import Definitions.hex_bb.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsHorizontalOfDimOne
import Theorems.hex_cd.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_Inter_not_isHorizontal_of_dimOne_554e14cba4bd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GroundTheory.Heights₂.Heights.Inter
theorem _root_.solution (h0 : ArithVarZeroStatement) {P : Ideal (MRing ι)} {A : HermLine ι}
    {s : MRing ι} (hP : IsArithVar P 1) (hs : IsSectionOn P A s) {z : (Σ k, ι k) → ℂ}
    (hz : z ∈ mcPts P) : eval z (map (Int.castRingHom ℂ) s) ≠ 0 := by
  intro hzero
  let φ : MRing ι →+* ℂ := (eval z).comp (map (Int.castRingHom ℂ))
  have hQ : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  have hle : P ⊔ Ideal.span {s} ≤ RingHom.ker φ := by
    refine sup_le (fun f hf => ?_) ?_
    · rw [RingHom.mem_ker]
      exact hz.2 f hf
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      exact hzero
  obtain ⟨W, hW, hWQ⟩ := Ideal.exists_minimalPrimes_le hle
  have hrel : IsRelevant W := fun k => by
    obtain ⟨i, hi⟩ := hz.1 k
    refine ⟨i, fun hX => hi ?_⟩
    have h1 := hWQ hX
    rw [RingHom.mem_ker] at h1
    simpa [φ] using h1
  have hhor : IsHorizontal W := by
    unfold IsHorizontal
    refine eq_bot_iff.mpr fun n hn => ?_
    rw [Ideal.mem_comap] at hn
    have h1 := hWQ hn
    rw [RingHom.mem_ker] at h1
    simp [φ] at h1
    simp [h1]
  exact not_isHorizontal_of_dimOne h0 hP hs ⟨hW, hrel⟩ hhor
end GroundTheory.Heights₂.Heights.Inter
