-- Prove2me | solution 2 for GlobalTheory.MatrixDescent.mem_span_iff_vecMul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:45:40.868854+00:00
-- url     : https://prove2.me/submissions/9e10611d-a5e4-4f31-b9a4-653f21501340

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_10.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsRegularFnIffOfIsAffineOpen
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_29.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableLatticeDescentUnramified
import Definitions.hex_19.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixDescentUnramifiedDvr
import Theorems.hex_98.hex_e9.Thm_GlobalTheory_MatrixDescent_vecMul_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.MatrixDescent
namespace GlobalTheory.MatrixDescent
theorem _root_.solution {W : Type} [CommRing W] {n : ℕ} (g : Matrix (Fin n) (Fin n) W)
    (v : Fin n → W) : v ∈ Submodule.span W (Set.range g) ↔ ∃ a, Matrix.vecMul a g = v := by
  constructor
  · intro hv
    have : v ∈ LinearMap.range g.vecMulLinear := by rw [range_vecMulLinear]; exact hv
    obtain ⟨a, ha⟩ := this
    exact ⟨a, ha⟩
  · rintro ⟨a, rfl⟩; exact vecMul_mem_span g a
end GlobalTheory.MatrixDescent
