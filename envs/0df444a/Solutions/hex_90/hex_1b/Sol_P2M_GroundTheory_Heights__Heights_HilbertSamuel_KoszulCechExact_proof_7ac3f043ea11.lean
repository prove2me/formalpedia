-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_proof_7ac3f043ea11
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:58.098276+00:00
-- url     : https://prove2.me/submissions/871dd58a-e7cb-40be-8934-84497e010169

import Mathlib
import Definitions.hex_bd.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsKoszulCechExact
import Definitions.hex_4f.hex_c7.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenTwistGenerated
import Definitions.hex_29.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PKoszulCechExact
import Theorems.hex_cf.hex_84.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_wedge_zero_2cb2c63f21f6
import Theorems.hex_6b.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_wedge_eab1e843d412
import Theorems.hex_03.hex_2a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_eq_of_coeffs_473b6327c71f
import Theorems.hex_b1.hex_f5.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_zero_f138295d81d6
import Theorems.hex_78.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_kosD_439b286fc5b7
import Theorems.hex_6d.hex_11.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_coeffs_homotopy_3c116dca11b9
import Theorems.hex_e0.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_contr_coeffs_zero_8259b1a79103
import Theorems.hex_74.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_cellRes_mem_locPart_00a94e73397b
import Theorems.hex_87.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_cellRes_one_ffec8c446171
import Theorems.hex_d9.hex_51.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_KoszulCechExact_homotopy_mem_8ea2097bcf79
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_8c.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellMon_mono_db6bb9ec07e6
import Theorems.hex_17.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenTwistGenerated_cellRes_mul_b7512eab2e06
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry KoszulCech
noncomputable section
open KoszulCechExact
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace KoszulCechExact
theorem _root_.solution : KoszulCechExact.Statement := by
  intro S _ K _ _ ι _ _ V α R z hz c n
  choose u hu h1 using hz
  have hle : ∀ I : KH.Cell K ι n, KH.cellMon S (frontCell I).1 ≤ KH.cellMon S I.1 := fun I =>
    GenTwistGenerated.cellMon_mono fun k => Finset.singleton_subset_iff.mpr (Finset.min'_mem _ _)
  let v : ∀ I : KH.Cell K ι n, Fin R → LocalizedModule (KH.cellMon S I.1) (MRingOver S ι ⧸ V) :=
    fun I j => KH.cellRes S _ (frontCell I).1 I.1 (u (frontCell I) j)
  have hvdeg : ∀ I j, v I j ∈ KH.locPart ι (KH.quotPart S V) (KH.cellMon S I.1) (-α) := fun I j =>
    cellRes_mem_locPart (hle I) (hu _ j)
  have hone : ∀ I : KH.Cell K ι n, ∑ j, v I j * restrict0 (z j) I = 1 := by
    intro I
    simp only [v, restrict0, ← GenTwistGenerated.cellRes_mul]
    rw [← map_sum, h1, cellRes_one (hle I)]
  have key : ∀ {p : ℕ} (φ : KosC S ι V R p n),
      (∀ I, contr (fun j => restrict0 (z j) I) (coeffs φ I) = fun _ => 0) →
      kosD z p n (homotopy v p φ) = φ := by
    intro p φ h0
    refine eq_of_coeffs fun I => ?_
    funext J
    rw [coeffs_kosD, coeffs_homotopy]
    have := contr_wedge (v I) (fun j => restrict0 (z j) I) (coeffs φ I) J
    rw [h0 I, wedge_zero, add_zero, hone I] at this
    exact this.trans (one_mul (coeffs φ I J))
  refine ⟨fun φ hφ => ⟨homotopy v 0 φ, homotopy_mem v hvdeg φ hφ,
    key φ fun I => contr_coeffs_zero φ I _⟩, fun p φ hφ hd => ⟨homotopy v (p + 1) φ,
    homotopy_mem v hvdeg φ hφ, key φ fun I => ?_⟩⟩
  rw [← coeffs_kosD, hd]
  exact coeffs_zero I
end KoszulCechExact
end GroundTheory.Heights₂.Heights.HilbertSamuel
