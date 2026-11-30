-- Prove2me | solution 1 for GlobalTheory.SymplecticOrbit.cmat_symp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:35:41.051804+00:00
-- url     : https://prove2.me/submissions/f6c4a819-bf81-4992-ad3c-8d0186ebd9cf

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_28.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSymplecticPreservesOrbits

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SymplecticOrbit
variable {g : ℕ}
namespace GlobalTheory.SymplecticOrbit
theorem _root_.solution (γ : Sp g) : (cmat γ)ᵀ * J (Fin g) ℂ * cmat γ = J (Fin g) ℂ := by
  have h : γ.matᵀ * J (Fin g) ℝ * γ.mat = J (Fin g) ℝ := SymplecticGroup.mem_iff'.1 γ.2
  have hJ : (J (Fin g) ℝ).map Complex.ofRealHom = J (Fin g) ℂ := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [J, Matrix.one_apply, apply_ite]
  have := congrArg (fun A => A.map Complex.ofRealHom) h
  simp only [Matrix.map_mul, hJ] at this
  exact this
end GlobalTheory.SymplecticOrbit
