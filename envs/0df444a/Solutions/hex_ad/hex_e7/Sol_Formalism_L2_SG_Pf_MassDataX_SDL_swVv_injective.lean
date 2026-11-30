-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MassDataX.SDL.swVv_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T18:47:46.571133+00:00
-- url     : https://prove2.me/submissions/c37bfd49-7536-4edc-92a5-47cc2cec17a7

import Definitions.hex_36.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_LocVol
import Definitions.hex_d8.hex_b4.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SelfDualLoc
import Definitions.hex_f9.hex_84.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_InclR
import Definitions.hex_c0.hex_94.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MassDataXSDLoc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MassDataX Formalism.L2.SG.Pf.MassDataX.SDL
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) {n : ℕ}
namespace Formalism.L2.SG.Pf.MassDataX.SDL
theorem _root_.solution : Function.Injective (swVv (E := E) v (n := n)) := fun _ _ h =>
  funext fun i => (swp v).injective (congrFun h i)
end Formalism.L2.SG.Pf.MassDataX.SDL
