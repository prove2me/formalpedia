-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.avg_avg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:49:22.126496+00:00
-- url     : https://prove2.me/submissions/a369f09d-3252-4f2d-a28d-c0db7ea11882

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_ae.hex_2d.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_card_pos
import Theorems.hex_61.hex_ea.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_comm
import Theorems.hex_02.hex_71.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_of_eigen
import Theorems.hex_c0.hex_c0.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_fp
import Theorems.hex_1c.hex_f3.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_eq_fp
import Theorems.hex_69.hex_82.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_eig
import Theorems.hex_13.hex_09.Thm_PositivityTheory_RgUd_Form_ColumnElementGluing_avgData_exists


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
theorem _root_.solution (hB : Lv ψ h π s B) (ξ : Fin (m + 1) → k) {A A' : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A)
    (hA' : IsLat A') (hAA : A ≤ A') (v : V) :
    avg ψ h π ξ A' (avg ψ h π ξ A v) = avg ψ h π ξ A' v ∧ avg ψ h π ξ A (avg ψ h π ξ A' v) = avg ψ h π ξ A' v := by
  obtain ⟨p, hp⟩ := avgData_exists ψ h π hB.cont hB.smooth ξ A hA v
  obtain ⟨p', hp'⟩ := avgData_exists ψ h π hB.cont hB.smooth ξ A' hA' v
  constructor
  · have hu : AvgData ψ h π ξ A' (fp ψ h π ξ p v) p' := by
      refine ⟨hp'.1, hp'.2.1, fun a ha => ?_, hp'.2.2.2.1, hp'.2.2.2.2.1, hp'.2.2.2.2.2⟩
      rw [fp_comm, hp'.2.2.1 a ha]
    rw [avg_eq_fp ξ hp, avg_eq_fp ξ hu, avg_eq_fp ξ hp']
    exact fp_fp ξ p p' (fun t ht => hAA (hp.2.2.2.2.1 t ht)) (card_pos hp) hp'.2.2.2.1 hp'.2.2.2.2.1 hp'.2.2.2.2.2 v
      hp'.2.2.1
  · obtain ⟨q, hq⟩ := avgData_exists ψ h π hB.cont hB.smooth ξ A hA (avg ψ h π ξ A' v)
    rw [avg_eq_fp ξ hq]
    exact fp_of_eigen ξ q hq.2.2.2.2.1 (card_pos hq) _ fun a ha => avg_eig hB ξ hA' v (hAA ha)
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
