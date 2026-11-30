-- Prove2me | solution 1 for GlobalTheory.ThetaRank.ClassDat.thetaReps_eq_thetaAll
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:30:21.059363+00:00
-- url     : https://prove2.me/submissions/47089df4-e9f3-485a-b1a2-fd8ca084d6f7

import Mathlib
import Definitions.hex_6c.hex_68.Def_Formalism_SharpRestriction_LevelLetterCocycles_IntegralHeckeForms
import Definitions.hex_65.hex_51.Def_Development_AbelianVarietyTheory_Counterexamples_NonGaloisSurvey_ThetaSeriesDatumMemLevelTypeForms
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexRationalTmulCoord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.ThetaRank
attribute [instance] ClassDat.grp ClassDat.acg ClassDat.modK ClassDat.modA ClassDat.tow
open GlobalTheory.ThetaRank.ClassDat
variable {A K M W : Type} [CommRing A] [Field K] [Algebra A K] [AddCommGroup M] [Module A M]
  [AddCommGroup W] [Module A W] (C : ClassDat A K M W)
namespace GlobalTheory.ThetaRank.ClassDat
theorem _root_.solution (h1 : C.SeriesLaw) (h2 : C.LatticeLaw) : C.thetaReps = C.thetaAll := by
  refine le_antisymm (Submodule.span_mono ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨h, -, P, hP, rfl⟩
    exact ⟨h, P, hP, rfl⟩
  · rintro _ ⟨h, P, hP, rfl⟩
    obtain ⟨r, hr, γ, k, rfl⟩ := C.reps_cover h
    rw [h2] at hP
    obtain ⟨P', hP', rfl⟩ := hP
    have := h1 γ r k P'
    refine (show C.ser (γ * r * k) (C.rho γ P') ∈ C.thetaReps from ?_)
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, hr, P', hP', rfl⟩)
end GlobalTheory.ThetaRank.ClassDat
