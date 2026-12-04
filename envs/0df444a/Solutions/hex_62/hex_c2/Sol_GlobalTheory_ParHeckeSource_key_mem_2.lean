-- Prove2me | solution 2 for GlobalTheory.ParHeckeSource.key_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T20:46:08.526472+00:00
-- url     : https://prove2.me/submissions/e10a1aa1-cb90-497b-a077-b85fa35260a0

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_f1.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricDatumEigenvectorTwoBlockParahoric
import Definitions.hex_c5.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerDiagonalBlockAsGLMemIntegralGeneralLinear
import Theorems.hex_e1.hex_11.Thm_GlobalTheory_ParHeckeSource_isIntM_mul
import Theorems.hex_cb.hex_d9.Thm_GlobalTheory_ParHeckeSource_isIntM_one
import Theorems.hex_11.hex_2d.Thm_GlobalTheory_ParHeckeSource_isIntM_fromBlocks_iff
import Theorems.hex_ed.hex_81.Thm_GlobalTheory_ParHeckeSource_isIntM_toBlocks
import Theorems.hex_91.hex_1c.Thm_GlobalTheory_ParHeckeSource_isIntM_inv
import Theorems.hex_7a.hex_05.Thm_GlobalTheory_ParHeckeSource_isIntM_of_mem_KO
import Theorems.hex_5a.hex_eb.Thm_GlobalTheory_ParHeckeSource_val_det_of_mem_KO
import Theorems.hex_69.hex_c4.Thm_GlobalTheory_ParHeckeSource_fromBlocks_diag_mul
import Theorems.hex_4b.hex_26.Thm_GlobalTheory_ParHeckeSource_mul_fromBlocks_diag
import Theorems.hex_e0.hex_7c.Thm_GlobalTheory_ParHeckeSource_val_dg
import Theorems.hex_4e.hex_db.Thm_GlobalTheory_ParHeckeSource_det_dg
import Theorems.hex_90.hex_c0.Thm_GlobalTheory_ParHeckeSource_mem_parahoric_of
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_ParHeckeSource_isIntM_of_mem_parahoric
import Theorems.hex_19.hex_25.Thm_GlobalTheory_ParHeckeSource_val_lt_mul
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5f.hex_2f.Thm_GlobalTheory_Doubling_flatSec_self
import Theorems.hex_2e.hex_f6.Thm_GlobalTheory_Doubling_val_aOf
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_Doubling_val_leviOf
import Theorems.hex_80.hex_22.Thm_GlobalTheory_IndefiniteRowSideFullHecke_VolumeFlatSection_mem_parahoric
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.Doubling.flatSec_self
attribute [local simp] GlobalTheory.Doubling.val_aOf
attribute [local simp] GlobalTheory.Doubling.val_leviOf



set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke
noncomputable section
open GlobalTheory GlobalTheory.ParHeckeSource
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {A D : Type} [Fintype A] [DecidableEq A] [Fintype D] [DecidableEq D]
namespace GlobalTheory.ParHeckeSource
theorem _root_.solution {j' : GL (A ⊕ D) k} (hj : j' ∈ parahoric k A D) {E T : GL D k} (hE : E ∈ KO k D)
    (hEj : E.val = j'.val.toBlocks₂₂) (hT : IsIntM (T⁻¹).val) (h12 : IsIntM (j'.val.toBlocks₁₂ * T.val)) :
    (dg A (E * T))⁻¹ * (j' * dg A T) ∈ parahoric k A D := by
  have hJ := isIntM_of_mem_parahoric hj
  obtain ⟨i11, -, i21, -⟩ := isIntM_toBlocks hJ
  have hQ : IsIntM ((E * T)⁻¹).val := by
    rw [_root_.mul_inv_rev, Units.val_mul]
    exact isIntM_mul hT (by rw [Matrix.coe_units_inv]; exact isIntM_inv (isIntM_of_mem_KO hE) (val_det_of_mem_KO hE))
  have hv : ((dg A (E * T))⁻¹ * (j' * dg A T)).val =
      fromBlocks j'.val.toBlocks₁₁ (j'.val.toBlocks₁₂ * T.val) (((E * T)⁻¹).val * j'.val.toBlocks₂₁) 1 := by
    rw [← map_inv, Units.val_mul, Units.val_mul, val_dg, val_dg, mul_fromBlocks_diag, fromBlocks_diag_mul]
    simp only [toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₁₂, toBlocks_fromBlocks₂₁, toBlocks_fromBlocks₂₂]
    congr 1
    rw [← hEj, ← Matrix.mul_assoc, ← Units.val_mul, ← Units.val_mul, mul_assoc, inv_mul_cancel, Units.val_one]
  refine mem_parahoric_of ?_ ?_ ?_
  · rw [hv]; exact isIntM_fromBlocks_iff.2 ⟨i11, h12, isIntM_mul hQ i21, isIntM_one⟩
  · have h1 : valuation k (dg A (E * T)).val.det * valuation k ((dg A (E * T))⁻¹ * (j' * dg A T)).val.det =
        valuation k j'.val.det * valuation k (dg A T).val.det := by
      rw [← map_mul, ← map_mul, ← det_mul, ← det_mul, ← Units.val_mul, ← Units.val_mul, mul_inv_cancel_left]
    rw [det_dg, det_dg, Units.val_mul, det_mul, map_mul, val_det_of_mem_KO hE, one_mul,
      val_det_of_mem_KO (mem_parahoric.1 hj).1, one_mul] at h1
    have hT0 : valuation k T.val.det ≠ 0 := by
      rw [Valuation.ne_zero_iff]; exact (Matrix.isUnit_iff_isUnit_det _ |>.1 T.isUnit).ne_zero
    exact mul_left_cancel₀ hT0 (h1.trans (mul_one _).symm)
  · intro i j
    rw [hv]
    exact val_lt_mul hQ (fun a b => (mem_parahoric.1 hj).2 a b) i j
end GlobalTheory.ParHeckeSource
