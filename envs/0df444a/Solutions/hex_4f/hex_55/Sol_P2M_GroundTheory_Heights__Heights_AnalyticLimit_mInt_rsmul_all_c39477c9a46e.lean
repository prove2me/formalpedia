-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_rsmul_all_c39477c9a46e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:31:15.219234+00:00
-- url     : https://prove2.me/submissions/7a92688f-3f8b-4050-ba7b-52429adc4c65

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_4a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
import Definitions.hex_5c.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaEScale
import Theorems.hex_2c.hex_89.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_mInt_update_rsmul_627ec4f734bb
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_37.hex_76.Thm_ReciprocityTheory_AnForm_M_isPotentialRsmul
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_4d.hex_24.Thm_ReciprocityTheory_AnForm_M_isPshAdd
import Theorems.hex_67.hex_b3.Thm_ReciprocityTheory_AnForm_M_isPshRsmul
import Theorems.hex_6c.hex_c9.Thm_ReciprocityTheory_AnForm_M_mIntRsmul
import Theorems.hex_02.hex_61.Thm_ReciprocityTheory_AnForm_M_mIntSymm
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_a1.hex_64.Thm_ReciprocityTheory_AnForm_M_maMeasureMono
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_da.hex_6f.Thm_ReciprocityTheory_AnForm_M_st_mInt_congr_phi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPsh mInt maMeasure isPotentialAdd
  isPotentialRsmul isPotential_ofFun isPshAdd isPshRsmul maMeasureMono maMeasure_thm mIntegrableCont
  mIntSymm mIntRsmul st_mInt_congr_phi)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X) (c : ℝ)
    (Φ : Fin e → LocPot X) (hΦ : ∀ i, IsPotential A (Φ i)) (g : X → ℝ) :
    mInt A (fun i => (Φ i).rsmul c) g = c ^ e * mInt A Φ g := by
  have key : ∀ k ≤ e, mInt A (fun i : Fin e => if (i : ℕ) < k then (Φ i).rsmul c else Φ i) g =
      c ^ k * mInt A Φ g := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      set Ψ : Fin e → LocPot X := fun i => if (i : ℕ) < k then (Φ i).rsmul c else Φ i with hΨ
      have hΨp : ∀ i, IsPotential A (Ψ i) := fun i => by
        simp only [hΨ]; split_ifs
        · exact isPotentialRsmul A c _ (hΦ i)
        · exact hΦ i
      have h : (fun i : Fin e => if (i : ℕ) < k + 1 then (Φ i).rsmul c else Φ i) =
          Function.update Ψ ⟨k, hk⟩ ((Ψ ⟨k, hk⟩).rsmul c) := by
        funext i
        by_cases hi : i = ⟨k, hk⟩
        · subst hi; simp [hΨ]
        · have hi' : (i : ℕ) ≠ k := fun h => hi (Fin.ext h)
          rw [Function.update_of_ne hi, hΨ]
          simp only [Nat.lt_succ_iff_lt_or_eq, hi', or_false]
      rw [h, mInt_update_rsmul A c Ψ hΨp, ih (Nat.le_of_succ_le hk), pow_succ]
      ring
  simpa using key e le_rfl
end GroundTheory.Heights₂.Heights.AnalyticLimit
