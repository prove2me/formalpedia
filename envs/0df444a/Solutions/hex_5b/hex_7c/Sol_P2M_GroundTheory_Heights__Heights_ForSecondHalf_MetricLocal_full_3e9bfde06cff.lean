-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_full_3e9bfde06cff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T18:07:30.539224+00:00
-- url     : https://prove2.me/submissions/5aee96b2-f091-48aa-bc22-004938d5e92f

import Mathlib
import Definitions.hex_6d.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_RationalSections_ThmISt
import Definitions.hex_ff.hex_f3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterExtLocal
import Definitions.hex_3e.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PThmIUnique
import Definitions.hex_b2.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_MetricLocal
import Theorems.hex_2e.hex_81.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_mcPts_mono_a5b7c4e343b1
import Theorems.hex_e0.hex_00.Thm_P2M_GroundTheory_Heights__Heights_ForSecondHalf_MetricLocal_step_07424fff2796
import Theorems.hex_3a.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_AI_I2_IsIntersectionFamily_isRFamily


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I2
noncomputable section
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
namespace MetricLocal
theorem _root_.solution : MetricLocalStatement := by
  intro K _ ι _ I hI
  have hR : IsRFamily I := IsIntersectionFamily.isRFamily hI
  have key : ∀ (n : ℕ) (P : Ideal (MRing ι)) (L L' : Fin n → HermLine ι), IsArithVar P n →
      (∀ j, IsSmoothHerm (L j)) → (∀ j, IsSmoothHerm (L' j)) → (∀ j, (L j).a = (L' j).a) →
      (∀ j, ∀ z ∈ mcPts P, (L j).h z = (L' j).h z) → I P n L = I P n L' := by
    intro n
    induction n with
    | zero =>
      intro P L L' _ _ _ _ _
      have : L = L' := funext fun j => j.elim0
      rw [this]
    | succ m ih =>
      intro P L L' hP hL hL' ha hh
      rw [← Fin.snoc_init_self L, ← Fin.snoc_init_self L']
      exact MetricLocal.step hR _ _ _ _ hP (fun j => hL j.castSucc) (fun j => hL' j.castSucc)
        (hL _) (hL' _) (fun j => ha j.castSucc) (funext fun k => by rw [ha]) (fun j => hh j.castSucc)
        (hh _) fun W hW hPW => ih W _ _ hW (fun j => hL j.castSucc) (fun j => hL' j.castSucc)
          (fun j => ha j.castSucc) fun j z hz => hh j.castSucc z (MetricLocal.mcPts_mono hPW hz)
  intro P n L L' hP hL hL' ha hh
  exact key n P L L' hP hL hL' ha hh
end MetricLocal
end GroundTheory.Heights₂.Heights.ForSecondHalf
