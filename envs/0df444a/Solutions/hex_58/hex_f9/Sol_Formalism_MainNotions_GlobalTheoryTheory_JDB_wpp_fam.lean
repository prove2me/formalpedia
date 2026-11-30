-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.JDB.wpp_fam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:31:43.832678+00:00
-- url     : https://prove2.me/submissions/f3953c02-6634-46cc-96c1-15e24dff43b2

import Definitions.hex_01.hex_c5.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeOfExplicitAndCompact
import Definitions.hex_de.hex_f6.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsL
import Definitions.hex_09.hex_67.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_FamilyPartFiveOfExplicitConstants
import Theorems.hex_12.hex_70.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_ra_logw
import Theorems.hex_9c.hex_7b.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_w
import Theorems.hex_ab.hex_f7.Thm_Formalism_MainNotions_GlobalTheoryTheory_JDB_db_win


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
open Formalism.MainNotions.GlobalTheoryTheory.JDB
open Formalism.FrobeniusOrbits
namespace Formalism.MainNotions.GlobalTheoryTheory.JDB
theorem _root_.solution {eps : ℝ} (Fm : FamP eps) : ∃ x0 : ℝ, ∀ x, x0 ≤ x → Fm.x1 < x → ∀ i : Fm.Ix x,
    0 < (Fm.L x i).sc.w'' (Fm.D x i).R.n ∧
    (∀ ρ j, j < (Fm.D x i).R.m → (Fm.L x i).sc.w'' (Fm.D x i).R.n ≤ wj (Fm.D x i) (j + 1) ρ) ∧
    3 / 4 * (Fm.L x i).sc.L ≤ Real.log ((Fm.L x i).sc.w'' (Fm.D x i).R.n) := by
  have heps : 0 < eps := by
    obtain ⟨i⟩ := Fm.Ix_zero
    rw [← Fm.L_eps 0 i]; exact (Fm.L 0 i).sc.eps_pos
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (by positivity : 0 < eps / 3)).eventually_ge_atTop (4 * (1 + 9 / eps)))
  refine ⟨max x0 3, fun x hx hx1 i => ?_⟩
  have h3 : 3 ≤ (Fm.L x i).sc.x := by rw [Fm.L_x x i hx1]; exact le_trans (le_max_right _ _) hx
  refine ⟨(db_w (Fm.L x i)).1, fun ρ j hj => (db_win (Fm.L x i) (Fm.sizes x hx1 i) h3 ρ j hj).1, ?_⟩
  apply ra_logw (Fm.L x i) (Fm.sizes x hx1 i)
  rw [Fm.L_eps x i, Fm.L_x x i hx1]
  exact hx0 x (le_trans (le_max_left _ _) hx)
end Formalism.MainNotions.GlobalTheoryTheory.JDB
