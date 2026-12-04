-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.lie_algebra_homomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:53:06.638153+00:00
-- url     : https://prove2.me/submissions/acbc378c-c506-49f3-93ae-bb74204fa96c

import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_fe.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_LieAlgebraHomomorphism
import Theorems.hex_c8.hex_5e.Thm_CompanionTheory_D_gk_FinalFormK_comm_LR
import Theorems.hex_44.hex_d9.Thm_CompanionTheory_D_gk_FinalFormK_inLie_reH
import Theorems.hex_70.hex_92.Thm_CompanionTheory_D_gk_FinalFormK_inLie_imH
import Theorems.hex_b1.hex_3e.Thm_CompanionTheory_D_gk_FinalFormK_L_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Filter Topology Set
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution : HomLie := by
  intro k r X Y f hX hY hf Z
  rw [L_eq, L_eq, LinearMap.comp_add, LinearMap.add_comp, LinearMap.comp_smul, LinearMap.smul_comp,
    comm_LR hX hY hf (inLie_reH Z), comm_LR hX hY hf (inLie_imH Z)]
end CompanionTheory.D.gk.FinalFormK
