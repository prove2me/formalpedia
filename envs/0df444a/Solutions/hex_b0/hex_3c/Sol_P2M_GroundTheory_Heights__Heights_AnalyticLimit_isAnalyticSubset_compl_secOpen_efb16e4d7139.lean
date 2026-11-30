-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_isAnalyticSubset_compl_secOpen_efb16e4d7139
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:10:56.20908+00:00
-- url     : https://prove2.me/submissions/b61cf513-e8ba-4d99-a696-d56dffd9015e

import Mathlib
import Definitions.hex_57.hex_3b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaETruncTail
import Definitions.hex_4a.hex_0e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEScale
import Definitions.hex_09.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEEnergy
import Definitions.hex_e4.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLemmaEWeight
import Definitions.hex_87.hex_93.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StLogNormSecIntegrable
import Definitions.hex_43.hex_6a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PLemmaETruncTail
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d7.hex_7b.Thm_ReciprocityTheory_AnForm_M_mIntCongrNull
import Theorems.hex_d4.hex_e7.Thm_ReciprocityTheory_AnForm_M_mIntLinear
import Theorems.hex_22.hex_e1.Thm_ReciprocityTheory_AnForm_M_mIntNonneg
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_03.hex_3a.Thm_ReciprocityTheory_AnForm_M_mIntegrableMul
import Theorems.hex_10.hex_40.Thm_ReciprocityTheory_AnForm_M_maMeasure_thm
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_79.hex_3d.Thm_ReciprocityTheory_AnForm_M_st_mInt_zero
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous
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
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsPsh MIntegrable mInt logNormSec
  mIntLinear mIntNonneg maMeasure_thm mIntCongrNull mIntegrableCont mIntegrableMul
  isPotentialAdd isPotential_ofFun st_smooth_continuous st_mInt_zero)
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
theorem _root_.solution {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X}
    {L : LocPot X} {s : X → X → ℂ} (hs : IsSection A L s) : A.IsAnalyticSubset (secOpen s)ᶜ := by
  intro x
  refine ⟨L.U x, L.isOpen_U x, L.mem_U x, 1, fun _ => s x, fun _ => hs.1 x, ?_⟩
  ext y
  simp only [Set.mem_inter_iff, Set.mem_compl_iff, secOpen, Set.mem_ofPred_eq, not_not]
  constructor
  · rintro ⟨hy, hyU⟩
    refine ⟨hyU, fun _ => ?_⟩
    have h := hs.2 x y y ⟨hyU, L.mem_U y⟩
    rw [hy, norm_zero, zero_mul] at h
    exact norm_eq_zero.1 ((mul_eq_zero.1 h).resolve_right (Real.exp_ne_zero _))
  · rintro ⟨hyU, hy⟩
    have h := hs.2 x y y ⟨hyU, L.mem_U y⟩
    rw [hy 0, norm_zero, zero_mul] at h
    exact ⟨norm_eq_zero.1 ((mul_eq_zero.1 h.symm).resolve_right (Real.exp_ne_zero _)), hyU⟩
end GroundTheory.Heights₂.Heights.AnalyticLimit
