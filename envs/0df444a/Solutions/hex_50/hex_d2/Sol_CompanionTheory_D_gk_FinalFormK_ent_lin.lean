-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.ent_lin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T08:40:31.176333+00:00
-- url     : https://prove2.me/submissions/838c8285-6930-4844-8abb-164139c79bb4

import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_fe.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_LieAlgebraHomomorphism
import Theorems.hex_70.hex_6c.Thm_CompanionTheory_D_gk_FinalFormK_ent_coe
import Theorems.hex_fe.hex_08.Thm_Formalism_FourierDecayAlt_P_B2x6_ent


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
theorem _root_.solution {X Y : Obj k r} (f : M X →ₗ[ℂ] M Y) (e : Y.1.ι) (c : X.1.ι) : Lin (GG k r) X.2.R.σ (ent f e c) :=
  ⟨fun v w hv hw => by
    rw [ent_coe f e c ⟨v, hv⟩, ent_coe f e c ⟨w, hw⟩, ← Submodule.coe_add, ← Pi.add_apply, ← map_add, ← Pi.single_add]
    exact ent_coe f e c (⟨v, hv⟩ + ⟨w, hw⟩), fun a v hv => by
    rw [ent_coe f e c ⟨v, hv⟩, ← Submodule.coe_smul, ← Pi.smul_apply, ← map_smul, ← Pi.single_smul]
    exact ent_coe f e c (a • ⟨v, hv⟩)⟩
end CompanionTheory.D.gk.FinalFormK
