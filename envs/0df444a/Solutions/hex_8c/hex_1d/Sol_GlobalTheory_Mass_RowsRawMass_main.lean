-- Prove2me | solution 1 for GlobalTheory.Mass.RowsRawMass.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T05:44:26.642939+00:00
-- url     : https://prove2.me/submissions/0a45c23a-634a-4c8f-b8b8-24bd1d247846

import Mathlib
import Definitions.hex_b9.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_GluingMassOfLiftNumberGenus
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_38.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardMiddleLatticesOverGenusLatticeStatement
import Definitions.hex_de.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowBaseLatticesMemSameHermitianGenusStatement
import Definitions.hex_8a.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowLatticesSameMiddleConjugateUnipotentStatement
import Definitions.hex_27.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularGe
import Definitions.hex_85.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MassRowLatticeOrthogonalSplitPrimeStatement
import Definitions.hex_59.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RowsRawMassAndGenusMass
import Theorems.hex_49.hex_bf.Thm_GlobalTheory_Mass_RowsRawMass_rowsLift
import Theorems.hex_1b.hex_22.Thm_GlobalTheory_Mass_RowsRawMass_gluingNum
import Theorems.hex_04.hex_2b.Thm_GlobalTheory_Mass_RowsRawMass_rowsGenus
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_7e.hex_48.Thm_GlobalTheory_CharacterSumInverse_main
import Theorems.hex_e4.hex_58.Thm_GlobalTheory_CubeTop_main
import Theorems.hex_06.hex_6d.Thm_GlobalTheory_FiniteFlatKilled_main
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_ea.hex_5e.Thm_GlobalTheory_LatticeBoundedAction_main
import Theorems.hex_a9.hex_f1.Thm_GlobalTheory_LocalNormNegOne_main
import Theorems.hex_1b.hex_4d.Thm_GlobalTheory_LoopC_GlueCount_main
import Theorems.hex_3c.hex_82.Thm_GlobalTheory_LoopC_GluingNum_gluingNum
import Theorems.hex_2f.hex_50.Thm_GlobalTheory_LoopC_RowGlue_main
import Theorems.hex_79.hex_99.Thm_GlobalTheory_LoopC_RowSplit_main
import Theorems.hex_27.hex_3d.Thm_GlobalTheory_LoopC_RowsGenus_main
import Theorems.hex_56.hex_2d.Thm_GlobalTheory_LoopC_rowsLift
import Theorems.hex_5d.hex_8b.Thm_GlobalTheory_MassOrth_main
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_Mass_CyclicDisc_main
import Theorems.hex_06.hex_6a.Thm_GlobalTheory_Mass_CyclicGenus_main
import Theorems.hex_dc.hex_61.Thm_GlobalTheory_Mass_DiscOrder_main
import Theorems.hex_43.hex_de.Thm_GlobalTheory_Mass_GenusOrb_main
import Theorems.hex_b5.hex_7c.Thm_GlobalTheory_Mass_Hyperplane_main
import Theorems.hex_82.hex_f1.Thm_GlobalTheory_Mass_LocWitt_main
import Theorems.hex_b9.hex_4a.Thm_GlobalTheory_Mass_MaxExists_main
import Theorems.hex_ae.hex_c2.Thm_GlobalTheory_Mass_MaxFormula_main
import Theorems.hex_d5.hex_1a.Thm_GlobalTheory_Mass_MaxGenus_main
import Theorems.hex_4a.hex_47.Thm_GlobalTheory_Mass_OrbMono_main
import Theorems.hex_13.hex_38.Thm_GlobalTheory_Mass_RowEx_main
import Theorems.hex_8d.hex_c6.Thm_GlobalTheory_Mass_RowPerpMass_main
import Theorems.hex_8e.hex_ea.Thm_GlobalTheory_Mass_RowPerp_main
import Theorems.hex_9a.hex_e7.Thm_GlobalTheory_Mass_SplitOver_main
import Theorems.hex_a4.hex_3a.Thm_GlobalTheory_Mass_StdMass_main
import Theorems.hex_57.hex_b9.Thm_GlobalTheory_MaxLatDet_main
import Theorems.hex_c1.hex_1b.Thm_GlobalTheory_MaxLatExpo_main
import Theorems.hex_a4.hex_db.Thm_GlobalTheory_MaxLatStruct_main
import Theorems.hex_57.hex_17.Thm_GlobalTheory_NatMulMemUnitaryExistence_main
import Theorems.hex_e1.hex_65.Thm_GlobalTheory_SublatCount_main
import Theorems.hex_a2.hex_e3.Thm_GlobalTheory_T_mass_rowLattice_orthogonal_split_prime
import Theorems.hex_2b.hex_1e.Thm_P2M_Formalism_MainNotions_BridgeLemma__gluing_mass_of_lift_number_genus_f8f6ed6e0bc3
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.Mass Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.MainNotions.S
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowsRawMass
open Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.MainNotions.BridgeLemma₂
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Mass.RowsRawMass
theorem _root_.solution : ∀ (D : D7) (u : D.what₂.Word), UnitaryVolumeMass.stLem3L0 D u := by
  intro D u hp h3 hs F0 he hz s hsr

  have glue := Formalism.MainNotions.BridgeLemma₂.gluing_mass_of_lift_number_genus D u (rowsLift D u) (gluingNum D u) (rowsGenus D u)
  have hT : ((Tu D u : ℝ) - 1) ^ D.R.f ≠ 0 := by
    apply pow_ne_zero
    have : (3 : ℝ) ≤ (Tu D u : ℝ) := by exact_mod_cast h3
    linarith

  have hm := fun Λ (hΛ : IsRowLat D F0 Λ) => GlobalTheory.T.mass_rowLattice_orthogonal_split_prime D u F0 he hz hp hs Λ hΛ

  obtain ⟨Λ₀, hΛ₀⟩ := GlobalTheory.Mass.RowEx.main D u F0 he hz hp hs
  refine ⟨?_, fun Λ hΛ => ⟨?_, (hm Λ hΛ).2⟩⟩
  · rw [glue hp h3 hs F0 he hz Λ₀ hΛ₀ s hsr, (hm Λ₀ hΛ₀).1, div_pow, mul_assoc, div_mul_cancel₀ _ hT]
  · rw [glue hp h3 hs F0 he hz Λ hΛ s hsr, mul_div_cancel_right₀ _ hT]
end GlobalTheory.Mass.RowsRawMass
