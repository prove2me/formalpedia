-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.HE.db_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:20:04.402057+00:00
-- url     : https://prove2.me/submissions/0b916d4a-f1d8-4466-a9c4-af8cb663e7e2

import Definitions.hex_ac.hex_e0.Def_ReciprocityTheory_L2DbarEstimates_NormFibrations_Hormander
import Definitions.hex_05.hex_52.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_ChartSymmEventuallyEq
import Definitions.hex_c1.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_EventuallyDifferentiableAtOfContDiffAt
import Definitions.hex_4b.hex_dc.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfC
import Theorems.hex_3e.hex_0b.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_val_lh
import Theorems.hex_95.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_comp_symm_eqOn
import Theorems.hex_32.hex_53.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_HE_eventually_target
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db
import Theorems.hex_f6.hex_32.Thm_ReciprocityTheory_L2DbarEstimates_exists_chart


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.HE
open ReciprocityTheory.L2DbarEstimates MeasureTheory Topology
open scoped ContDiff ENNReal
noncomputable section
variable {n : ℕ} {U : Set (V n)}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.HE
theorem _root_.solution (hU : IsOpen U) (f : V n → ℂ) (j : Fin n) (x : U) :
    db n (Subtype.val : U → V n) j (fun y => f y.1) x = wdb n j f x.1 := by
  obtain ⟨e, he, hx⟩ := exists_chart n (Subtype.val : U → V n) (val_lh hU) x
  rw [db_eq_wdb n _ e he j _ x hx]
  have hfe : ((fun y : U => f y.1) ∘ e.symm) =ᶠ[𝓝 x.1] f :=
    (comp_symm_eqOn f he).eventuallyEq_of_mem (eventually_target hU he hx)
  simp only [wdb]
  rw [hfe.fderiv_eq]
end ReciprocityTheory.ChartRestriction.G.AR.Up.HE
