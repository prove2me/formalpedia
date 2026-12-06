-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.firstChern_cocycle_untwisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:46:18.869978+00:00
-- url     : https://prove2.me/submissions/29de66b8-e3a9-4507-94c5-a0ccdc289d28

import Mathlib
import Definitions.hex_55.hex_30.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_EtDefs
import Definitions.hex_e0.hex_ec.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_FirstChernUnique
import Definitions.hex_a6.hex_00.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_Formal
import Definitions.hex_66.hex_e6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernCocycleAllLevels
import Theorems.hex_0a.hex_d5.Thm_CrystallineSemistableComparison_HT_eM_rt
import Theorems.hex_5f.hex_a4.Thm_CrystallineSemistableComparison_E_Main_chern_class_compatible_system
import Theorems.hex_ea.hex_66.Thm_CrystallineSemistableComparison_E_Main_etale_chern_class_eq_kummer_class
import Theorems.hex_62.hex_e9.Thm_CrystallineSemistableComparison_E_Main_fCup
import Theorems.hex_e9.hex_d6.Thm_CrystallineSemistableComparison_E_Main_fKum
import Theorems.hex_41.hex_bc.Thm_CrystallineSemistableComparison_E_Main_fRes
import Theorems.hex_5f.hex_ae.Thm_CrystallineSemistableComparison_E_Main_lcNat
import Theorems.hex_8d.hex_c2.Thm_CrystallineSemistableComparison_E_cupOne
import Theorems.hex_22.hex_d8.Thm_CrystallineSemistableComparison_E_etIn
import Theorems.hex_0e.hex_0b.Thm_CrystallineSemistableComparison_E_isUnit_gb
import Theorems.hex_47.hex_88.Thm_CrystallineSemistableComparison_E_res_cls
import Theorems.hex_6e.hex_6c.Thm_CrystallineSemistableComparison_E_step
import Theorems.hex_ef.hex_ad.Thm_GlobalTheory_CompanionTheory_ChernSys_chern_class_compatible_system
import Theorems.hex_d4.hex_c3.Thm_GlobalTheory_CompanionTheory_EtCupF_fCup
import Theorems.hex_63.hex_ba.Thm_GlobalTheory_CompanionTheory_EtaleChernClass_etale_chern_class_eq_kummer_class
import Theorems.hex_21.hex_1c.Thm_GlobalTheory_CompanionTheory_FKum_fKum
import Theorems.hex_70.hex_42.Thm_GlobalTheory_CompanionTheory_FResProof_fRes
import Theorems.hex_dd.hex_08.Thm_GlobalTheory_CompanionTheory_FUntwPf_step
import Theorems.hex_7c.hex_27.Thm_GlobalTheory_CompanionTheory_LcNatProof_lcNat
import Theorems.hex_8d.hex_57.Thm_GlobalTheory_CompanionTheory_TensOne_hv
import Theorems.hex_a6.hex_30.Thm_GlobalTheory_EtC_RedCoef_a11
import Theorems.hex_f5.hex_f9.Thm_GlobalTheory_EtC_TensLocBij_surj
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_2c.hex_89.Thm_P2M_UpperTheory_Reformulated_B_AlternatingSumZero_alt_sum_zero__63f680df5f4c
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c
import Theorems.hex_f5.hex_6c.Thm_P2M_UpperTheory_Reformulated_B_MinpolyProductMap_map_minpoly_eq_prod__9725ff92c9ad
import Theorems.hex_53.hex_fa.Thm_P2M_UpperTheory_Reformulated_B_Qe30_transfer_of_comp_subtype__a00e7277f14f
import Theorems.hex_55.hex_d6.Thm_P2M_UpperTheory_Reformulated_B_Qp1_exists_limit_of_approx__0e8cc604b966
import Theorems.hex_37.hex_96.Thm_P2M_UpperTheory_Reformulated_B_RamificationLowerIndex_ramificationIndex_mul_lowerIndex_restrictNormalHom__56df8d42432e
import Theorems.hex_b2.hex_2c.Thm_P2M_UpperTheory_Reformulated_B_Ydb5_existsUnique_fixedPoint__f2868b5b329d
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a
import Theorems.hex_75.hex_9c.Thm_P2M_UpperTheory_Reformulated_B_Yra6_main__a2338a73d0d9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open CH GlobalTheory.EtC E E.Main
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
namespace CrystallineSemistableComparison.HT
theorem _root_.solution (H : RIn l) (r : Roots l) (M : Model l K) (D : LineData M.X) (D' : LineData (gb M)) (π : D'.Y ⟶ D.Y)
    (hD : D.IsBC (pullback.fst _ _ ≫ pullback.fst _ _ : gb M ⟶ M.X) D' π) (L : cech D'.f ⟶ ofCat (glCat 1)) (hL : D'.IsMap L)
    (n : ℕ) (x : Ht (l ^ n) (sch.obj (gb M)) ((2 : ℕ) : ℤ) 1) (hx : pull _ (cechAug D'.f) _ 2 x = c1 (l ^ n) L)
    (v : Ht (l ^ n) (sch.obj (gb M)) ((2 : ℕ) : ℤ) 0)
    (hv : v = GlobalTheory.CompanionTheory.FUntwPf.vn (sch.obj (gb M)) n x (rootClass (-1) (r.zetaX M n)))
    (C : Type 1) [Category.{0} C] (G : C ⥤ El M.P) (Λ : Lift G D) :
    ∃ (z : Cn (G ⋙ modF (AcrEl M.P n)) 2) (hz : d _ 2 z = 0), Λ.IsCoc n (tCo G n 2 z) ∧
      (cx _).cls z hz = (Mor.restrict (modF (AcrEl M.P n)) G).pull 2 (eM lcNat H r M n 0 2 v) :=
  have hI := (@chern_class_compatible_system etIn.a2 etIn.a11 l _ D'.Y (gb M) D'.f D'.sm D'.surj (isUnit_gb M) L).1 n
  have he : eM lcNat H r M n 0 2 v = eM lcNat H r M n 1 2 x :=
    (congrArg (eM lcNat H r M n 0 2) hv).trans
      (GlobalTheory.CompanionTheory.FUntwPf.step fCup cupOne etIn lcNat H r M n x _ (eM_rt H r M n (-1)))
  (E.step etale_chern_class_eq_kummer_class fKum fRes etIn lcNat H r M D D' π hD L hL n hI x hx G Λ).elim fun z c => c.2.elim fun hz e2 =>
    Exists.intro z (Exists.intro hz (And.intro c.1 (res_cls fRes etIn lcNat H r M G n x v he _ e2).symm))
end CrystallineSemistableComparison.HT
