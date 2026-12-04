-- Prove2me | solution 1 for KelsoCrawford.Process.process_well_defined
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-04T07:51:25.273744+00:00
-- url     : https://prove2.me/submissions/2ce51678-acf6-4117-ac01-2cdda194325e

import Mathlib
import Definitions.hex_f9.hex_66.Def_KelsoCrawford_Process_Model
import Definitions.hex_d6.hex_53.Def_KelsoCrawford_Process_Process
import Theorems.hex_19.hex_7e.Thm_KelsoCrawford_Process_salary_adjustment_converges_to_discrete_core
namespace KelsoCrawford.Process

/-- R2, pp. 1488–1489: under (GS) on the discrete market, the salary-adjustment process is well defined — a run of R1–R5 exists (at every round each firm has a favorite set containing all its unrejected offers). -/
theorem _root_.solution
    {W F : Type} [Fintype W] [DecidableEq W] [Fintype F] [DecidableEq F] [Nonempty F]
    (M : Market W F) (δ : ℝ) (hδ : 0 < δ) (hu : M.UtilityRegular) (hMP : M.MP) (hNFL : M.NFL)
    (hGS : ∀ j, GrossSubstitutesOn (M.y j) (M.gridVectors δ j)) :
    ∃ ρ : Run W F, M.IsRun δ ρ := by
  first
  | exact ((KelsoCrawford.Process.salary_adjustment_converges_to_discrete_core M δ hδ hu hMP hNFL (fun j => (hGS j)))).1
  | (intros; exact ((KelsoCrawford.Process.salary_adjustment_converges_to_discrete_core M δ hδ hu hMP hNFL (fun j => (hGS j)))).1)
  | (apply KelsoCrawford.Process.salary_adjustment_converges_to_discrete_core <;> first | assumption | infer_instance)

end KelsoCrawford.Process
