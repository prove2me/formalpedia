-- Prove2me | solution 2 for GlobalTheory.T.homotopy_data_cohomology_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:07.6104+00:00
-- url     : https://prove2.me/submissions/9b291aa7-60ca-4dcb-83af-38f7fc6e9593

import Mathlib
import Definitions.hex_1b.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyDataCohomologyBaseChange
import Definitions.hex_78.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LiftSemiTmul
import Definitions.hex_a5.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HomotopyDataCohomologyBaseChangeStatement
import Theorems.hex_2f.hex_12.Thm_GlobalTheory_CompanionTheory_PerfVB_ContrBC_nonempty_Hc_baseChange_equiv
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.PerfVB
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R A B C H S : Type) [CommRing R] [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup H] [Module R A] [Module R B] [Module R C] [Module R H] [CommRing S] [Algebra R S] (f : A →ₗ[R] B) (g : B →ₗ[R] C) (j : H →ₗ[R] B) (π : B →ₗ[R] H) (h : B →ₗ[R] A) (h' : C →ₗ[R] B), g ∘ₗ f = 0 → π ∘ₗ j = LinearMap.id → g ∘ₗ j = 0 → π ∘ₗ f = 0 → j ∘ₗ π + f ∘ₗ h + h' ∘ₗ g = LinearMap.id → Nonempty (Hc (f.baseChange S) (g.baseChange S) ≃ₗ[S] S ⊗[R] H) := by
  first | exact @GlobalTheory.CompanionTheory.PerfVB.ContrBC.nonempty_Hc_baseChange_equiv | exact GlobalTheory.CompanionTheory.PerfVB.ContrBC.nonempty_Hc_baseChange_equiv | (intros; apply GlobalTheory.CompanionTheory.PerfVB.ContrBC.nonempty_Hc_baseChange_equiv <;> assumption)
end _root_.GlobalTheory.T
