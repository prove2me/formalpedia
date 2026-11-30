-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_mem_mcPts_iff_gens_8365827ba6a6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:16:35.615549+00:00
-- url     : https://prove2.me/submissions/b099d2da-396d-44a0-a016-9e9d4f5a639b

import Mathlib
import Definitions.hex_99.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsAnResToAnalyticRes
import Definitions.hex_a0.hex_90.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNonvanishingDense
import Definitions.hex_01.hex_24.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_EvalEqZeroOfAevalEqZero
import Definitions.hex_06.hex_38.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiSymMeasure
import Definitions.hex_ad.hex_62.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_MemCoordIdealOfIsHomogeneous
import Definitions.hex_e3.hex_e1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridgeB
import Definitions.hex_67.hex_f2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_CNormSt
import Definitions.hex_0d.hex_45.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_DegreeIntB
import Definitions.hex_c2.hex_f4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PAnResToAnalyticRes
import Theorems.hex_a5.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_AnResToAnalyticRes_blockNonzero_iff_eea1b039da32

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry ReciprocityTheory.AnForm.M MeasureTheory Filter Topology
open scoped Manifold ContDiff ComplexConjugate
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
set_option linter.unusedSectionVars false
variable {κ : Type} [Fintype κ]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
theorem _root_.solution {J : Ideal (MRing (GlobalTheory κ))} {r : ℕ} {g : Fin r → MRing (GlobalTheory κ)}
    (hg : J = Ideal.span (Set.range g)) {z : Ix κ → ℂ} (hz : z ≠ 0) :
    z ∈ mcPts (ι := GlobalTheory κ) J ↔ ∀ j, eval z (map (Int.castRingHom ℂ) (g j)) = 0 := by
  constructor
  · exact fun h j => h.2 _ (hg ▸ Ideal.subset_span ⟨j, rfl⟩)
  · intro h
    refine ⟨blockNonzero_iff.2 hz, fun f hf => ?_⟩
    have hle : J ≤ RingHom.ker ((eval z).comp (map (Int.castRingHom ℂ))) := by
      rw [hg, Ideal.span_le]
      rintro _ ⟨j, rfl⟩
      exact RingHom.mem_ker.2 (h j)
    exact RingHom.mem_ker.1 (hle hf)
end GroundTheory.Heights₂.Heights.HilbertSamuel.AnResToAnalyticRes
