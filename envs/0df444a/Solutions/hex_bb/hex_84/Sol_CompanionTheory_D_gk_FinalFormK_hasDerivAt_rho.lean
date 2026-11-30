-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.hasDerivAt_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:25:12.680983+00:00
-- url     : https://prove2.me/submissions/ee353d4e-1780-4121-bae4-b0f17fea3e53

import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_fe.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_LieAlgebraHomomorphism
import Theorems.hex_07.hex_ad.Thm_CompanionTheory_D_Upq_Sm_IsSm_differentiableAt
import Theorems.hex_3f.hex_e2.Thm_CompanionTheory_D_Upq_Sm_IsSm_hasDerivAt
import Theorems.hex_3f.hex_0d.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_hasDerivAt
import Theorems.hex_b9.hex_4a.Thm_CompanionTheory_D_gk_FinalFormK_hLie
import Theorems.hex_99.hex_71.Thm_CompanionTheory_D_gk_FinalFormK_hasDerivAt_matrix_exp_zero
import Theorems.hex_91.hex_4f.Thm_QnRdSkewW_hasDerivAt_local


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
theorem _root_.solution {F : FRep k r} (hF : F.OK) {Z : Mx k r} (hZ : InLieHpk k r Z) (c d : F.ι) :
    HasDerivAt (fun t => F.ρ (ex Z t) c d) (F.dR Z c d) 0 := by
  obtain ⟨U, Φ, hU, h1U, hΦ, hf⟩ := (show SmOn (GG k r) fun g => F.ρ g c d from hF.smooth c d) 1 (hGG k r).2.1
  exact (hasDerivAt_local (f := fun g => F.ρ g c d) (hLie Z hZ) (ex_zero Z) (hasDerivAt_matrix_exp_zero Z)
    hU h1U hΦ hf).differentiableAt.hasDerivAt
end CompanionTheory.D.gk.FinalFormK
