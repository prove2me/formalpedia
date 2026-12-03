-- Prove2me | solution 1 for Formalism.MainNotions.N.K.lin_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:37:07.544503+00:00
-- url     : https://prove2.me/submissions/e51fba8f-e420-4f74-9511-3ff5416903ce

import Definitions.hex_ee.hex_40.Def_Formalism_WachLatticeTwists_RealDisplaySplitting_GaloisTheoremThirdForms
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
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
open Finset Classical
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.K
open Formalism.NG Formalism.RepresentationBoundsCohomology.BR Formalism.RepresentationBoundsCohomology.SF
open ReciprocityTheory.ChartRestriction.T2 (PadicCoeff IsFGTop)
variable {ℓ : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [TopologicalSpace O]
  {A : Type} [Ring A] [Algebra O A] [TopologicalSpace A] [IsTopologicalAddGroup A]
namespace Formalism.MainNotions.N.K
theorem _root_.solution (hO : PadicCoeff ℓ O) (hA : IsFGTop O A) {N : Type} [AddCommGroup N] [Module O N] [TopologicalSpace N]
    [ContinuousAdd N] [ContinuousSMul O N] (g : A →ₗ[O] N) : Continuous g := by
  have := hO.ring; have := hO.compact; have := hA.t2; have := hA.csmul; have := hA.fg
  obtain ⟨k, f, hf⟩ := Module.Finite.exists_fin' O A
  have hfc : Continuous f := LinearMap.continuous_on_pi f
  have hq : Topology.IsQuotientMap f := hfc.isClosedMap.isQuotientMap hfc hf
  exact hq.continuous_iff.2 (LinearMap.continuous_on_pi (g ∘ₗ f))
end Formalism.MainNotions.N.K
