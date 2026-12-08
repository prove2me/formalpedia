-- Prove2me | solution 1 for GlobalTheory.RowLevelCong.congLev_le_lev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:02:50.709776+00:00
-- url     : https://prove2.me/submissions/a91f99cc-ceb3-41ac-bea3-271bd05e08a2

import Mathlib
import Definitions.hex_43.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HBdNonneg
import Definitions.hex_08.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GridRowLevelZeroInfUnitaryEqDatumLevel
import Definitions.hex_32.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevRowSuccInfUA
import Definitions.hex_14.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeReductionEqOneOfCompletionCongruence
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_a6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StabOfMemCongLev
import Definitions.hex_2d.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassSumVertexLevelsContainPrincipalCongruence
import Theorems.hex_59.hex_72.Thm_GlobalTheory_RowLevelCong_gridModulus_le_of_mem_chosenPlaces
import Theorems.hex_38.hex_0c.Thm_Formalism_HC_Der_cm
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_0d.hex_df.Thm_Formalism_LT_TorsProof_one_mem
import Theorems.hex_d5.hex_02.Thm_GlobalTheory_CongMember_stab_of_mem_congLev
import Theorems.hex_4d.hex_12.Thm_GlobalTheory_FunObj_levelChainTypePlaces_subset_chosenPlaces
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_0b.hex_66.Thm_GlobalTheory_LevRedTriv_redFn_eq_one_of_cols
import Theorems.hex_58.hex_42.Thm_GlobalTheory_LevSplit_mem_St_iff
import Theorems.hex_37.hex_6b.Thm_GlobalTheory_LevSplit_mem_lev_of_red
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_ab.hex_eb.Thm_GlobalTheory_ThFr_Gauss_one_mem
import Theorems.hex_68.hex_eb.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_zero_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.TestLat GlobalTheory.SumSize GlobalTheory.RowClaim GlobalTheory.ClassCount
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowLevelCong
variable {D : D7} {T : Type}
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 1000000
namespace GlobalTheory.RowLevelCong
theorem _root_.solution {L : LevCh D T} {sc : Consts} (G : GridData L sc) {μ₀ : T} (hL : L.Is μ₀) :
    congLev D.sp.cm D.sp.X'.gram L.ΛX G.modul ≤ lev D.sp.cm D.sp.X'.gram L.βX (L.datXt μ₀) := by
  intro x hx
  obtain ⟨c, hc⟩ := hL.βX
  rw [one_pow] at hc
  have hβ : IsFrame L.βX L.ΛX := hc.1
  have hS : x ∈ St L.βX := (GlobalTheory.LevSplit.mem_St_iff _ _ hβ x).2 (GlobalTheory.CongMember.stab_of_mem_congLev hx)
  refine GlobalTheory.LevSplit.mem_lev_of_red _ _ _ _ x hx.1 hS fun PP hP => ?_
  have hPg : PP ∈ L.Pg := by
    rcases hP with h | h
    · exact h
    · exfalso
      refine (hL.Q_ram μ₀ PP).2 (Or.inl h) ?_
      rw [hL.xi_base]
      exact fun _ _ => rfl
  have hle : G.modul ≤ PP.asIdeal := gridModulus_le_of_mem_chosenPlaces G (levelChainTypePlaces_subset_chosenPlaces G hL μ₀ hPg)
  refine GlobalTheory.LevRedTriv.redFn_eq_one_of_cols hβ PP x hS 1 ((Ideal.ne_top_iff_one _).1 PP.isPrime.ne_top) fun j => ?_
  have hz := (hβ (L.βX.1 *ᵥ Pi.single j 1)).2 fun k => by
    rw [Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec, Pi.single_apply]
    split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  have h1 := hx.2.2 _ hz
  rw [map_one, Subring.coe_one, one_smul, Matrix.sub_mulVec, Matrix.one_mulVec]
  exact Submodule.span_mono (Set.image_mono (Submodule.smul_mono_left hle)) h1
end GlobalTheory.RowLevelCong
