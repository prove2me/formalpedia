-- Prove2me | solution 1 for Formalism.L2.SG.Pf.SlabNDensePf.skew_hermitian_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:26:38.763086+00:00
-- url     : https://prove2.me/submissions/31b835d0-3e58-4a84-aee8-1dbc1b514ee6

import Mathlib
import Definitions.hex_e8.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SlabNDenseCong
import Definitions.hex_9b.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SkewHermitianApproximation
import Theorems.hex_66.hex_53.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_approx_mat
import Theorems.hex_c6.hex_d4.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_C_cT
import Theorems.hex_2e.hex_d1.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_cT_sub
import Theorems.hex_4a.hex_a1.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_JJ
import Theorems.hex_01.hex_cf.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_proj_map
import Theorems.hex_0f.hex_f7.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_C_dvd
import Theorems.hex_ab.hex_8d.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_C_half
import Theorems.hex_4f.hex_39.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_C_mul_left
import Theorems.hex_ae.hex_81.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_C_mul_right
import Theorems.hex_d4.hex_a3.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_C_sub
import Theorems.hex_d1.hex_19.Thm_Formalism_L2_SG_Pf_SlabNDensePf_cg_D_exists
import Theorems.hex_84.hex_6d.Thm_Formalism_L2_SG_Pf_UnipB_JB_graded
import Theorems.hex_c7.hex_4f.Thm_Formalism_L2_SG_Pf_UnipB_JB_herm
import Theorems.hex_ee.hex_c9.Thm_Formalism_L2_SG_Pf_Unip_inPat_proj
import Theorems.hex_9b.hex_80.Thm_Formalism_L2_SG_Pf_Unip_proj_skew
import Theorems.hex_80.hex_69.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__graded_01a295f75eb4
import Theorems.hex_8f.hex_e8.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__herm_a30f39edc0e6
import Theorems.hex_12.hex_36.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB__mul_JB_83d62f7dad5f
import Theorems.hex_5f.hex_f5.Thm_P2M_Formalism_L2_SG_Pf_UnipB_JB_mul_JB__48d1fe0d1ff3


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
open scoped Classical TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.SlabNDensePf
open Formalism.L2.SG Formalism.L2.SG.PoincareInHH Formalism.L2.SG.Pf.Unip Formalism.L2.SG.Pf.UnipB
namespace Formalism.L2.SG.Pf.SlabNDensePf
theorem _root_.solution : SkewApprox := by
  intro D X Z hZ hskew c hc
  obtain ⟨mJ, hmJ, hJ⟩ := cg_D_exists (JBf X)
  obtain ⟨mJ', hmJ', hJ'⟩ := cg_D_exists ((JB' X).map (ic X))
  obtain ⟨W, hW, hWZ⟩ := cg_approx_mat (lvk X) Z hZ (2 * c * mJ * mJ')
    (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos two_pos hc) hmJ) hmJ')
  refine ⟨proj (JB X) (JB' X) W, inPat_proj (JB_graded X) (JB'_graded X) hW,
    proj_skew (JB_herm X) (JB'_herm X) (JB'_mul_JB X) (JB_mul_JB' X) W, ?_⟩
  have hJZ : (JB' X).map (ic X) * Formalism.UG.cT (Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F)) Z * JBf X = -Z := by
    rw [Matrix.mul_assoc, hskew, Matrix.mul_neg, ← Matrix.mul_assoc, cg_JJ, Matrix.one_mul]
  have habel : ∀ P Q S : Matrix (Kap X) (Kap X) (RA X), P - S - (Q - -S) = (P - Q) - (S + S) := by
    intro P Q S; abel
  have hhalf : (⅟2 : RA X) • (Z + Z) = Z := by
    rw [← two_smul (RA X) Z, smul_smul, invOf_mul_self, one_smul]
  have e : (proj (JB X) (JB' X) W).map (ic X) - Z = (⅟2 : RA X) • ((W.map (ic X) - Z) -
      (JB' X).map (ic X) * Formalism.UG.cT (Formalism.UG.sigR X.B.I.cm.sig (Af X.B.I.F)) (W.map (ic X) - Z) * JBf X) := by
    rw [cg_proj_map, cg_cT_sub, Matrix.mul_sub, Matrix.sub_mul, hJZ, habel, smul_sub _ _ (Z + Z), hhalf]
  show cg_C (IntAf X.B.I.F X.B.I.E) c _
  rw [e]
  refine cg_C_half (cg_C_sub (cg_C_dvd (k := mJ) (cg_C_dvd (k := mJ') hWZ)) ?_)
  exact cg_C_mul_right (cg_C_mul_left hJ' (cg_C_cT X.B.I hWZ)) hJ
end Formalism.L2.SG.Pf.SlabNDensePf
