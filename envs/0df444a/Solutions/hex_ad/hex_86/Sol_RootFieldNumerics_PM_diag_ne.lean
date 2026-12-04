-- Prove2me | solution 1 for RootFieldNumerics.PM.diag_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:39:51.813494+00:00
-- url     : https://prove2.me/submissions/2e2db41d-cb69-4172-9671-bb77cd7908fd

import Definitions.hex_f9.hex_6d.Def_Development_WeilBound_CoreStatements_FlagImmersions_Transport
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_48.hex_57.Def_Development_WeilBound_CoreStatements_FlagImmersions_ExistsRightInv
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open RootFieldNumerics
open NumberField Filter Topology Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.PB
open scoped ComplexOrder
open RootFieldNumerics.PM
namespace RootFieldNumerics.PM
theorem _root_.solution {N : ℕ} {T : Matrix (Fin N) (Fin N) ℂ} (hT : T.BlockTriangular id) (hd : IsUnit T.det) (a : Fin N) :
    T a a ≠ 0 := by
  have h := hd.ne_zero
  rw [det_of_upperTriangular hT] at h
  exact Finset.prod_ne_zero_iff.1 h a (Finset.mem_univ a)
end RootFieldNumerics.PM
