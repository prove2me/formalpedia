-- Prove2me | solution 1 for Formalism.MainNotions.N.KLat.fgTop_continuous_linearMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:36:46.888614+00:00
-- url     : https://prove2.me/submissions/89b3c887-7159-4acb-a790-27d6b5f3353b

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_6a.hex_fc.Def_Formalism_AdmissibleDesigns_FgTopContinuousLinearMap
import Theorems.hex_38.hex_d8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_t2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLat
open Matrix
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.FIN Formalism.RepresentationBoundsCohomology.LocallyConstantCohomology ReciprocityTheory.Gal
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff FracTop IsFGTop)
namespace Formalism.MainNotions.N.KLat
theorem _root_.solution {ℓ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] {M N : Type} [AddCommGroup M] [Module O M] [TopologicalSpace M] [ContinuousAdd M]
    [AddCommGroup N] [Module O N] [TopologicalSpace N] [ContinuousAdd N] [ContinuousSMul O N]
    (hR : IsFGTop O M) (hO : PadicCoeff ℓ O) (f : M →ₗ[O] N) : Continuous f := by
  haveI := hO.compact
  haveI := hR.t2
  haveI := hR.csmul
  haveI := hR.fg
  obtain ⟨k, π, hπ⟩ := Module.Finite.exists_fin' O M
  have hπc : Continuous π := LinearMap.continuous_on_pi π
  have hq : Topology.IsQuotientMap π := hπc.isClosedMap.isQuotientMap hπc hπ
  rw [hq.continuous_iff]
  exact LinearMap.continuous_on_pi (f.comp π)
end Formalism.MainNotions.N.KLat
