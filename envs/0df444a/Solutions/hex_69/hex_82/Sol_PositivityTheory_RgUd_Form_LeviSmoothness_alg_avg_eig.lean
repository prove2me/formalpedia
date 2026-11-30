-- Prove2me | solution 1 for PositivityTheory.RgUd.Form.LeviSmoothness.alg.avg_eig
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:01:46.972603+00:00
-- url     : https://prove2.me/submissions/c29099bc-aa3b-4c9f-8e2e-331ee3ea640e

import Definitions.hex_db.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_FixK
import Definitions.hex_41.hex_66.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_HermitianForms_SelfAdjointForms_ColumnAlgebra_PiColElAdd
import Theorems.hex_42.hex_69.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_fp_eigen
import Theorems.hex_1c.hex_f3.Thm_PositivityTheory_RgUd_Form_LeviSmoothness_alg_avg_eq_fp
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
theorem _root_.solution (hB : Lv ψ h π s B) (ξ : Fin (m + 1) → k) {A : AddSubgroup (Fin (m + 1) → k)} (hA : IsLat A) (v : V)
    {y : Fin (m + 1) → k} (hy : y ∈ A) :
    π (colEl k m N h y) (avg ψ h π ξ A v) = ((ψ (ξ ⬝ᵥ y) : Circle) : ℂ) • avg ψ h π ξ A v := by
  obtain ⟨p, hp⟩ := avgData_exists ψ h π hB.cont hB.smooth ξ A hA v
  rw [avg_eq_fp ξ hp]
  exact fp_eigen ξ hp hy
end PositivityTheory.RgUd.Form.LeviSmoothness.alg
