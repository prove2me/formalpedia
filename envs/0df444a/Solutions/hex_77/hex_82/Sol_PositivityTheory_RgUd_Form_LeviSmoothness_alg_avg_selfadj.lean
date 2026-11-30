-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.avg_selfadj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:14:05.262+00:00
-- url     : https://prove2.me/submissions/36ab79cc-70c9-4acc-8d95-7cd050c33436

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_9a.hex_3e.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_pi_colEl_add
import Theorems.hex_ab.hex_94.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_psi_mul_conj
import Theorems.hex_ae.hex_2d.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_card_pos
import Theorems.hex_1c.hex_f3.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_eq_fp
import Theorems.hex_48.hex_9e.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_B_colEl
import Theorems.hex_69.hex_82.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_eig
import Theorems.hex_13.hex_09.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_avgData_exists
import Theorems.hex_40.hex_16.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_colEl_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.BZMir
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.LeviSmoothness PositivityTheory.RgUd.Form.LeviSmoothness.alg
open PositivityTheory.RgUd.Form PositivityTheory.RgUd.Form.ColumnElementGluing PositivityTheory.RgUd.Form.LeviSmoothness
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (ψ : AddChar k Circle) {m N : ℕ} (h : m + 2 ≤ N) {V : Type} [AddCommGroup V] [Module ℂ V]
  (π : Representation ℂ (GL (Fin N) k) V)
variable {ψ h π}
variable {s : ℝ} {B : V →ₗ[ℂ] V →ₗ⋆[ℂ] ℂ}
namespace PositivityTheory.RgUd.Form.LeviSmoothness.alg
theorem _root_.solution (hB : Lv ψ h π s B) (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A)
    (v w : V) : B (avg ψ h π ξ A v) w = B (avg ψ h π ξ A v) (avg ψ h π ξ A w) := by
  obtain ⟨pw, hpw⟩ := avgData_exists ψ h π hB.cont hB.smooth ξ A hA w
  set a := avg ψ h π ξ A v with ha_def
  have hterm : ∀ t ∈ pw.2,
      B a ((starRingEnd ℂ ((ψ (ξ ⬝ᵥ t) : Circle) : ℂ)) • π (colEl k m N h t) w) = B a w := by
    intro t ht
    have htA : -t ∈ A := A.neg_mem (hpw.2.2.2.2.1 t ht)
    have e1 : a = π (colEl k m N h t) (π (colEl k m N h (-t)) a) := by
      rw [← pi_colEl_add, add_neg_cancel, colEl_zero, map_one]; rfl
    have e2 : B a (π (colEl k m N h t) w) = ((ψ (ξ ⬝ᵥ (-t)) : Circle) : ℂ) * B a w := by
      conv_lhs => rw [e1]
      rw [B_colEl hB, avg_eig hB ξ hA v htA, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [LinearMap.map_smulₛₗ, starRingEnd_self_apply, e2, smul_eq_mul, ← mul_assoc, dotProduct_neg,
      AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj, psi_mul_conj, one_mul]
  rw [avg_eq_fp ξ hpw]
  unfold fp
  rw [LinearMap.map_smulₛₗ, map_sum, Finset.sum_congr rfl hterm, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, map_inv₀, map_natCast, inv_mul_cancel₀ (by exact_mod_cast (card_pos hpw).ne' : (pw.2.card : ℂ) ≠ 0),
    one_smul]
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
