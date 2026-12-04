-- Prove2me | solution 1 for CompanionTheory.D.gk.HC.repOnC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T02:44:36.783672+00:00
-- url     : https://prove2.me/submissions/e4858f69-a335-45cf-9386-708964d99806

import Definitions.hex_1e.hex_7a.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_PCDesc
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_f3.hex_e1.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_SobApproxHolds
import Definitions.hex_c7.hex_5b.Def_Formalism_LocalToGlobal_IndefiniteReal_SmExpSmulContDiff
import Definitions.hex_35.hex_af.Def_Development_WeilBound_HeckeVectors_SmoothVectors_SobolevApproximation_PCDense
import Theorems.hex_c9.hex_5b.Thm_CompanionTheory_D_gk_HC_isMatGroupC

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Topology
open scoped ComplexOrder
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.HC
open Formalism.BasicNotions.TH (GrpData URep GKMod)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} (ε : Fin n → Bool)
variable {ε} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace CompanionTheory.D.gk.HC
theorem _root_.solution (hσ : Formalism.MainNotions.S.IsURepOn (Formalism.MainNotions.S.UJset ε) σ) : CompanionTheory.D.Upq.Sm.RepOn (Formalism.MainNotions.S.UJset ε) σ :=
  ⟨(isMatGroupC ε).2.1, (isMatGroupC ε).2.2.1, hσ.1.1, hσ.1.2⟩
end CompanionTheory.D.gk.HC
