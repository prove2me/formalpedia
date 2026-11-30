-- Prove2me | solution 1 for GlobalTheory.Amp.LenCont.lA_Sg_continuousOn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:36:00.183705+00:00
-- url     : https://prove2.me/submissions/25f00101-61da-4df0-b9f8-48aa7084a982

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousOnMajorantFlagLengths
import Theorems.hex_d2.hex_5f.Thm_GlobalTheory_Amp_LenCont_len_continuousOn
import Theorems.hex_18.hex_49.Thm_GlobalTheory_Amp_LenCont_fold_continuousOn
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_c8.hex_ad.Thm_Formalism_QuantumDeterminants_hpkFacts
import Theorems.hex_6a.hex_e9.Thm_Formalism_QuantumDeterminants_uHGroup
import Theorems.hex_ad.hex_6e.Thm_GlobalTheory_SgInf_Decay_mono


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp Filter Topology
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.LenCont
namespace GlobalTheory.Amp.LenCont
theorem _root_.solution : ∀ (k r : ℕ) (z : (Fin (2 * r + k + 1) → ℂ)),
    (∀ a, ContinuousOn (fun x => lA k r z x a) (GG k r)) ∧ ContinuousOn (Sg k r z) (GG k r) := by
  intro k r z
  have hH : IsUnit (Hpk k r).det := Matrix.isUnit_det_of_left_inverse (hpkFacts k r).2.1
  have h : ∀ a, ContinuousOn (fun x => lA k r z x a) (GG k r) := fun a =>
    (len_continuousOn _ (fvec k r z a)).mono fun g hg => ((uHGroup _ _ hH).2.2 g hg).1
  exact ⟨h, fold_continuousOn (GG k r) (fun a x => lA k r z x a) h Finset.univ⟩
end GlobalTheory.Amp.LenCont
