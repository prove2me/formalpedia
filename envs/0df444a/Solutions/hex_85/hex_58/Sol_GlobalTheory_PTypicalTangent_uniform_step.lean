-- Prove2me | solution 1 for GlobalTheory.PTypicalTangent.uniform_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:04:26.561638+00:00
-- url     : https://prove2.me/submissions/f1dff44d-6592-4881-b7cb-c98c04101dcb

import Mathlib
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_ca.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PtRescaleGood
import Definitions.hex_4b.hex_4e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CocycleRightZeroThd
import Definitions.hex_31.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_ExistsPTypicalTangent
import Theorems.hex_e9.hex_69.Thm_GlobalTheory_PTypicalTangent_delete_step
import Theorems.hex_c6.hex_f1.Thm_ReciprocityTheory_ChartRestriction_G_Sh_isCurve_iff_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PTypicalTangent
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open Classical
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.PTypicalTangent
theorem _root_.solution [IsAlgClosed C] [CharZero C] (G : LogFGL v d) {p : ℕ} (hp : p.Prime)
    (hvp : v (p : C) = 1) (n : ℕ) (ga : {g : Fin d → PowerSeries C // IsCurve v g}) :
    ∃ s : {g : Fin d → PowerSeries C // IsCurve v g},
      (∀ a m, m < max n 2 → PowerSeries.coeff m (s.1 a) = PowerSeries.coeff m (ga.1 a)) ∧
      ∀ a m, PowerSeries.coeff m (G.lgCurve s.1 a) =
        if 2 ≤ n ∧ ¬ p ∣ n ∧ n ∣ m then 0 else PowerSeries.coeff m (G.lgCurve ga.1 a) := by
  by_cases h : 2 ≤ n ∧ ¬ p ∣ n
  · obtain ⟨s, hs, hag, hlg⟩ := delete_step G hp hvp h.1 h.2 (isCurve_iff_good.1 ga.2)
    refine ⟨⟨s, isCurve_iff_good.2 hs⟩, fun a m hm => ?_, fun a m => ?_⟩
    · exact hag a (Finsupp.single () m) (by rw [Finsupp.degree_single]; have := h.1; omega)
    · rw [hlg]
      simp [h.1, h.2]
  · refine ⟨ga, fun _ _ _ => rfl, fun a m => ?_⟩
    rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
end GlobalTheory.PTypicalTangent
