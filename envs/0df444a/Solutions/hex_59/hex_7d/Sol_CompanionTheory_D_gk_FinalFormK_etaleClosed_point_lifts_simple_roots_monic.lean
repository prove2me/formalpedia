-- Prove2me | solution 1 for CompanionTheory.D.gk.FinalFormK.etaleClosed_point_lifts_simple_roots_monic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T08:00:29.29089+00:00
-- url     : https://prove2.me/submissions/ea475403-ebe4-4e7e-a670-aa330eaf620d

import Definitions.hex_eb.hex_25.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_HasDerivAtMatrixExpZero
import Definitions.hex_d6.hex_e1.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_HaarBumpFunctions_PoulsenSmoothVectorsDense
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_a2.hex_65.Def_CompanionTheory_AutomorphicTheory_ZuckermanCommutation_ZuckermanFunctors_IsSimpleFam
import Definitions.hex_43.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LowerSmoothStability_ExistsFinStableOfMemSSup
import Definitions.hex_e8.hex_08.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SettingExistence
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound
import Definitions.hex_5c.hex_c2.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_OrbitDerivatives_EtaleClosedPointLiftsSimpleRootsMonic
import Theorems.hex_62.hex_7c.Thm_CompanionTheory_D_gk_FinalFormK_URep_dense
import Theorems.hex_b9.hex_4a.Thm_CompanionTheory_D_gk_FinalFormK_hLie
import Theorems.hex_a7.hex_b7.Thm_CompanionTheory_D_gk_FinalFormK_act_coe
import Theorems.hex_3e.hex_00.Thm_CompanionTheory_D_gk_FinalFormK_sn_eq
import Theorems.hex_6e.hex_9d.Thm_CompanionTheory_D_gk_FinalFormK_sum_sn
import Theorems.hex_67.hex_ca.Thm_CompanionTheory_D_gk_FinalFormK_exists_common
import Theorems.hex_b3.hex_05.Thm_CompanionTheory_D_Upq_Sm_IsSm_add
import Theorems.hex_ec.hex_b1.Thm_CompanionTheory_D_Upq_Sm_IsSm_apply
import Theorems.hex_ee.hex_b4.Thm_CompanionTheory_D_Upq_Sm_IsSm_zero
import Theorems.hex_9b.hex_f4.Thm_CompanionTheory_D_Upq_Sm_SmOn_add
import Theorems.hex_47.hex_23.Thm_CompanionTheory_D_Upq_Sm_dsW_add
import Theorems.hex_3c.hex_15.Thm_CompanionTheory_D_Upq_Sm_dsW_smul
import Theorems.hex_7d.hex_d1.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_add
import Theorems.hex_96.hex_ab.Thm_CompanionTheory_D_gk_FinalFormK_Bdd_zero
import Theorems.hex_d9.hex_fc.Thm_CompanionTheory_D_gk_FinalFormK_TwInt_bdd_dsW
import Theorems.hex_49.hex_04.Thm_CompanionTheory_D_gk_FinalFormK_TwInt_isSm
import Theorems.hex_74.hex_36.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_diag_apply
import Theorems.hex_4d.hex_3f.Thm_CompanionTheory_D_gk_admitted_FinOfPIAux_sum_eq_zero
import Theorems.hex_8e.hex_e0.Thm_CompanionTheory_D_gk_admitted_word_cons
import Theorems.hex_23.hex_e6.Thm_CompanionTheory_D_gk_admitted_word_nil
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_6e.hex_b8.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_trans
import Theorems.hex_91.hex_c3.Thm_CompanionTheory_LimBd_URep_UnitaryRep_coe_restrict_apply
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CompanionTheory.D.gk.admitted.FinOfPIAux.diag_apply
attribute [local simp] CompanionTheory.D.gk.admitted.word_cons
attribute [local simp] CompanionTheory.D.gk.admitted.word_nil
attribute [local simp] CompanionTheory.LimBd.URep.UnitaryRep.coe_restrict_apply
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res



set_option autoImplicit false
open Matrix Filter Topology Set MeasureTheory MeasureTheory.Measure
open scoped ContDiff InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.gk CompanionTheory.D.gk.FinalFormK
open PI CompanionTheory.D.Upq.ModEx CompanionTheory.D.Upq.Sm CompanionTheory.D.gk.Poul CompanionTheory.Zuck BranchingSupport Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData
open PI.UpqRep (InLieHpk)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ}
namespace CompanionTheory.D.gk.FinalFormK
theorem _root_.solution : Lift := by
  classical
  intro k r X T f hX ⟨C, Ws, hW, hb⟩ hf
  let t : X.1.ι → X.2.R.H → T.R.H := fun c v =>
    if hv : IsSm (GG k r) X.2.R.σ v then f (Pi.single c ⟨v, hv⟩) else 0
  have ht : ∀ c (v : X.2.R.smSub), t c v = f (Pi.single c v) := fun c v => dif_pos v.2
  have htw : TwInt (GG k r) (InLieHpk k r) X.2.R.σ T.R.σ (fun g c d => X.1.ρ g d c) t :=
    { lin := fun c => ⟨fun v w hv hw => by
          rw [ht c ⟨v, hv⟩, ht c ⟨w, hw⟩, ← map_add, ← Pi.single_add]
          exact ht c (⟨v, hv⟩ + ⟨w, hw⟩), fun a v hv => by
          rw [ht c ⟨v, hv⟩, ← map_smul, ← Pi.single_smul]
          exact ht c (a • ⟨v, hv⟩)⟩
      bdd := fun c => ⟨C, Ws, hW, fun v hv => by
        rw [ht c ⟨v, hv⟩]
        refine (hb _).trans (le_of_eq ?_)
        rw [sum_sn, Finset.sum_eq_single c (fun d _ hd => ?_) (by simp), Pi.single_eq_same]
        rw [Pi.single_eq_of_ne hd]
        refine List.sum_eq_zero fun a ha => ?_
        obtain ⟨W, hW0, rfl⟩ := List.mem_map.1 ha
        have := dsW_smul X.2.repOn (IsSm.zero (G := GG k r) (σ := X.2.R.σ)) 0 fun Y hY => hLie Y (hW W hW0 Y hY)
        simpa using this⟩
      eqv := fun g hg c v hv => by
        rw [ht c ⟨v, hv⟩, ← hf g hg]
        have e : act X g (Pi.single c ⟨v, hv⟩) =
            ∑ d, X.1.ρ g d c • Pi.single d (⟨X.2.R.σ g v, hv.apply X.2.repOn hg⟩ : X.2.R.smSub) := by
          funext e
          refine Subtype.ext ?_
          rw [act_coe X hg, Finset.sum_eq_single c (fun d _ hd => by simp [Pi.single_eq_of_ne hd]) (by simp),
            Finset.sum_apply, Finset.sum_eq_single e (fun d _ hd => by simp [Pi.single_eq_of_ne' hd]) (by simp)]
          simp
        rw [e, _root_.map_sum]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [map_smul, ← ht] }
  have hM : ∀ c d, SmOn (GG k r) fun g => X.1.ρ g d c := fun c d => hX.smooth d c
  have hM1 : ∀ c d, X.1.ρ 1 d c = if c = d then 1 else 0 := fun c d => by
    rw [hX.one, Matrix.one_apply]; exact if_congr eq_comm rfl rfl
  have hfx : ∀ x : M X, f x = ∑ c, t c (x c) := fun x => by
    conv_lhs => rw [← Finset.univ_sum_single x, _root_.map_sum]
    exact Finset.sum_congr rfl fun c _ => (ht c (x c)).symm
  have hsum : ∀ (x : M X) (W : List (Mx k r)), LieWd k r W → ∀ s : Finset X.1.ι,
      IsSm (GG k r) T.R.σ (∑ c ∈ s, t c (x c)) ∧
        dsW T.R.σ W (∑ c ∈ s, t c (x c)) = ∑ c ∈ s, dsW T.R.σ W (t c (x c)) := by
    intro x W hW0 s
    have hWG : LieW (GG k r) W := fun Y hY => hLie Y (hW0 Y hY)
    induction s using Finset.induction_on with
    | empty => exact ⟨by simpa using IsSm.zero, by
        simpa using dsW_smul T.repOn (IsSm.zero (G := GG k r) (σ := T.R.σ)) 0 hWG⟩
    | insert i s hi ih =>
      have hi' := htw.isSm X.2.repOn hLie hM i (x i).2
      rw [Finset.sum_insert hi, Finset.sum_insert hi, dsW_add T.repOn hi' ih.1 hWG, ih.2]
      exact ⟨hi'.add ih.1, rfl⟩
  have hsm : ∀ x : M X, f x ∈ T.R.smSub := fun x => by
    rw [hfx]; exact (hsum x [] (by simp [LieWd]) _).1
  refine ⟨LinearMap.pi fun _ => f.codRestrict _ hsm, ⟨fun W hW0 => ?_, fun g hg => ?_⟩, fun x => rfl⟩
  · obtain ⟨D, Ws', hD, hW', hb'⟩ := exists_common fun c =>
      htw.bdd_dsW X.2.repOn T.repOn X.2.rep.2.1 (URep.dense X.2) hLie hM hM1 hW0 c
    refine ⟨D, Ws', hW', fun x => ?_⟩
    rw [sum_sn, sn_eq, Finset.mul_sum]
    show ∑ _c : Unit, ‖dsW T.R.σ W (f x)‖ ≤ _
    rw [Fintype.sum_unique, hfx, (hsum x W hW0 _).2]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ => hb' c _ (x c).2)
  · refine LinearMap.ext fun x => funext fun u => Subtype.ext ?_
    show f (act X g x) = _
    rw [LinearMap.comp_apply, act_coe (one T) hg, hf g hg]
    show _ = ∑ d : Unit, (1 : Matrix Unit Unit ℂ) u d • T.R.σ g (f x)
    simp
end CompanionTheory.D.gk.FinalFormK
