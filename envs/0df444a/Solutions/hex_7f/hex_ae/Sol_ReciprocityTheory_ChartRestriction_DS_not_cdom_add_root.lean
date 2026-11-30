-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.not_cdom_add_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-30T15:09:11.929641+00:00
-- url     : https://prove2.me/submissions/c2882c9b-b6b5-4f44-9375-23995709aab2

import Definitions.hex_5f.hex_3a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Smooth
import Definitions.hex_d3.hex_30.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_IteratedDerivOrbit
import Definitions.hex_99.hex_ee.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_RigidityTheorems_InKRealSmul
import Definitions.hex_94.hex_4e.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_Bridge
import Theorems.hex_cf.hex_06.Thm_ReciprocityTheory_ChartRestriction_DS_brIdxSum_sub
import Theorems.hex_27.hex_c8.Thm_ReciprocityTheory_ChartRestriction_DS_brIdxSum_add
import Theorems.hex_63.hex_af.Thm_ReciprocityTheory_ChartRestriction_DS_brIdxSum_root
import Theorems.hex_28.hex_6f.Thm_ReciprocityTheory_ChartRestriction_DS_brIdxSum_nonpos_of_cdom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (Λ : Fin n → ℝ) {a b : Fin n} (hab : a < b) :
    ¬ Formalism.MainNotions.S.CDom ε (Λ + root a b) Λ := by
  intro h
  have h1 := brIdxSum_nonpos_of_cdom h
  have hr : root a b = Formalism.REAL.root a b := rfl
  rw [brIdxSum_sub, brIdxSum_add, hr, brIdxSum_root] at h1
  have h2 : (a : ℕ) < (b : ℕ) := hab
  have h3 : ((a : ℕ) : ℝ) < ((b : ℕ) : ℝ) := by exact_mod_cast h2
  linarith
end ReciprocityTheory.ChartRestriction.DS
