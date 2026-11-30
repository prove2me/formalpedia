-- Prove2me | solution 1 for GlobalTheory.FlatTypeOneOne.om0_I_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:20:07.544079+00:00
-- url     : https://prove2.me/submissions/0f2f8b38-2a6d-4d04-a323-111f80800ea3

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_21.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormTypeOneOne
import Theorems.hex_be.hex_86.Thm_GlobalTheory_FlatTypeOneOne_herm_I_smul
import Theorems.hex_c0.hex_1b.Thm_GlobalTheory_FlatTypeOneOne_riem_eq_herm
import Theorems.hex_4c.hex_86.Thm_GlobalTheory_FlatTypeOneOne_per_dflat_I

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
open GlobalTheory GlobalTheory.FlatTypeOneOne
namespace GlobalTheory.FlatTypeOneOne
theorem _root_.solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    {g : ℕ} {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} (hτ : IsPeriodMap B τ) :
    ∀ P ∈ cov B g, ∀ v w : Pt E g,
      om0 τ P ![Complex.I • v, Complex.I • w] = om0 τ P ![v, w] := by
  intro P hP v w
  have hs := hτ.2.2 P.1 hP.1
  have key : ∀ a b : Pt E g, om0 τ P ![a, b] = riem (dflat τ P a) (dflat τ P b) := fun a b => rfl
  rw [key, key, riem_eq_herm hs, riem_eq_herm hs, per_dflat_I hτ hP, per_dflat_I hτ hP,
    herm_I_smul]
end GlobalTheory.FlatTypeOneOne
