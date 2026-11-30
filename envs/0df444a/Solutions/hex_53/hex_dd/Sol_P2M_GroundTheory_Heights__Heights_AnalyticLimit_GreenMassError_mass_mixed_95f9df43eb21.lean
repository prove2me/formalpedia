-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_GreenMassError_mass_mixed_95f9df43eb21
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:41:20.644878+00:00
-- url     : https://prove2.me/submissions/9b02c0be-9292-414f-a985-7f83010ba776

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_63.hex_22.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_GreenMassError
import Definitions.hex_a0.hex_1e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_SystemIndependence
import Definitions.hex_02.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceRate
import Definitions.hex_b5.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PGreenMassError
import Theorems.hex_0e.hex_14.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_locPot_add___5019fd99b813
import Theorems.hex_6f.hex_95.Thm_ReciprocityTheory_AnForm_M_PLC_mInt_congr_phi
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open MeasureTheory Filter Topology
open ReciprocityTheory.AnForm (levi)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsPosPot HoloMap mInt MIntegrable)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
variable {D : ℕ} {W : Type} [TopologicalSpace W]
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
theorem _root_.solution [CompactSpace W] [T2Space W] (S : UIData D W) {t : ℝ} (ht : 0 < t)
    (h0t : S.ell₀ ≤ ell t) (a : ℕ) :
    mInt S.A (mixedForms S.Om.pot (S.T t) a) (fun _ => 1) =
      mInt S.A (mixedForms S.Om.pot S.th a) (fun _ => 1) := by
  have hpot : ∀ i, IsPotential S.A (mixedForms S.Om.pot S.th a i) := by
    intro i
    unfold mixedForms
    split_ifs
    · exact (S.form i t ht h0t).1.th_pot
    · exact S.Om.isPot
  have hsm : ∀ i, S.A.Smooth ((fun i : Fin (D + 1) => if (i : ℕ) < a then S.u i t else
      fun _ => (0 : ℝ)) i) := by
    intro i
    dsimp only
    split_ifs
    · exact (S.form i t ht h0t).2
    · exact fun _ => contDiffOn_const
  rw [← ReciprocityTheory.AnForm.M.massIndep S.A _ _ hpot hsm]
  apply ReciprocityTheory.AnForm.M.PLC.mInt_congr_phi
  intro i x y
  simp only [mixedForms, UIData.T, curForms, potForm]
  split_ifs <;> simp [locPot_add_φ, LocPot.ofFun]
end GroundTheory.Heights₂.Heights.AnalyticLimit.GreenMassError
