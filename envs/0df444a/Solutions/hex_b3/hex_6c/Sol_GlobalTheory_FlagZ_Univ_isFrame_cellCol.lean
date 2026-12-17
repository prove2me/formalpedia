-- Prove2me | solution 1 for GlobalTheory.FlagZ.Univ.isFrame_cellCol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T09:07:18.378832+00:00
-- url     : https://prove2.me/submissions/a39b138d-5fcb-4cc1-82e8-9e4774c47945

import Mathlib
import Definitions.hex_5c.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFl
import Definitions.hex_60.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvMulApplyEqZeroOfMinor
import Definitions.hex_4c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchubertCellOpenImmersion
import Definitions.hex_d5.hex_cb.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsionFreeOfForallExists
import Definitions.hex_93.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellColumnsFrame
import Theorems.hex_94.hex_2d.Thm_GlobalTheory_FlagZ_Univ_isFrame_sum_smul_of_isUnit
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_bd.hex_10.Thm_GlobalTheory_Frames_Model_FrChg_isUnit
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_0d.hex_d8.Thm_GlobalTheory_PerfectPairing_Val_isUnit
import Theorems.hex_95.hex_3e.Thm_GlobalTheory_SS_FrobField_Q_res
import Theorems.hex_52.hex_48.Thm_GlobalTheory_SS_OrdProd_JacEq_res
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_be.hex_dc.Thm_GlobalTheory_VB_isFrame_freeFrame
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
open GlobalTheory.QCoh (freeModule)
open GlobalTheory.Twist (resM)
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.Univ
namespace GlobalTheory.FlagZ.Univ
theorem _root_.solution : ∀ (ι : Type) [Fintype ι] (N : ℕ) (w : ι → Equiv.Perm (Fin N)) (τ : ι),
    VB.IsFrame (cellCol ι N w τ) := by
  intro ι _ N w τ
  exact isFrame_sum_smul_of_isUnit ((VB.isFrame_freeFrame (Fl ι N) (Fin N)).res le_top)
    ((cellRing ι N w).mapMatrix (cellGL Prod.fst Prod.snd w τ).1)
    ((cellGL Prod.fst Prod.snd w τ).isUnit.map _)
end GlobalTheory.FlagZ.Univ
