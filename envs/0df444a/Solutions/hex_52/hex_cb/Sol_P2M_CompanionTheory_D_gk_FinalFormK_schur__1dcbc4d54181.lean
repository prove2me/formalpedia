-- Prove2me | solution 1 for P2M_CompanionTheory_D_gk_FinalFormK_schur__1dcbc4d54181
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:19.190083+00:00
-- url     : https://prove2.me/submissions/d49ff1a0-84d1-4892-806b-d734e7b7ae12

import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Definitions.hex_ce.hex_b6.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_BetaAtInfinityZero
import Definitions.hex_fa.hex_45.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_CapelliEigenvalues_CoefEigOfInfChar
import Definitions.hex_fe.hex_49.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_LieAlgebraHomomorphism
import Theorems.hex_89.hex_ca.Thm_CompanionTheory_D_gk_FinalFormK_ent_one
import Theorems.hex_e3.hex_42.Thm_CompanionTheory_D_gk_FinalFormK_isInvForm_ent
import Theorems.hex_e1.hex_bc.Thm_CompanionTheory_CapEig_capelli_inequivalence
import Theorems.hex_bc.hex_7e.Thm_CompanionTheory_CapEig_coefEig_of_infChar
import Theorems.hex_62.hex_7c.Thm_CompanionTheory_D_gk_FinalFormK_URep_dense
import Theorems.hex_e8.hex_52.Thm_CompanionTheory_D_gk_FinalFormK_exists_kfin
import Theorems.hex_31.hex_f9.Thm_CompanionTheory_D_gk_FinalFormK_kfin_sm
import Theorems.hex_a1.hex_f2.Thm_CompanionTheory_D_gk_Poul_poulsen_smooth_vectors_dense
import Theorems.hex_f8.hex_4f.Thm_CompanionTheory_D_gk_Poul_vanish_or_equiv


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
theorem _root_.solution : Schur := by
  intro hI k r ε S μ T hμ hT
  refine ⟨fun s => ?_, fun s f hf => ?_, fun s t hst f hf => ?_⟩
  · obtain ⟨w, hw0, hw⟩ := exists_kfin (U := T s) ⟨ε, _, hT s⟩
    exact ⟨fun _ => ⟨w, kfin_sm ⟨ε, _, hT s⟩ hw⟩, 0, fun h => hw0 (congrArg Subtype.val (congrFun h ()))⟩
  · obtain ⟨c, hc⟩ := (poulsen_smooth_vectors_dense k r ε _ _ _ _ (hT s) (hT s)).1 _ (isInvForm_ent hf)
    refine ⟨c, LinearMap.ext fun x => funext fun u => Subtype.ext ?_⟩
    show (f x () : (T s).R.H) = c • (x () : (T s).R.H)
    rw [ent_one]
    refine (URep.dense (T s)).eq_of_inner_right (𝕜 := ℂ) fun y hy => ?_
    rw [inner_smul_right]
    exact hc _ (x ()).2 y hy
  · rcases vanish_or_equiv (hT s) (hT t) (isInvForm_ent hf) with h | h
    · refine LinearMap.ext fun x => funext fun u => Subtype.ext ?_
      show (f x () : (T t).R.H) = 0
      rw [ent_one]
      refine (URep.dense (T t)).eq_of_inner_right (𝕜 := ℂ) fun y hy => ?_
      rw [inner_zero_right]
      exact h _ (x ()).2 y hy
    · exact absurd h (CompanionTheory.CapEig.capelli_inequivalence (CompanionTheory.CapEig.coefEig_of_infChar hI) k r ε ε _ _ _ _ _ _
        (hT s).1 (hT t).1 (hT s).2 (hT t).2 fun e => hst (hμ e))
end CompanionTheory.D.gk.FinalFormK
