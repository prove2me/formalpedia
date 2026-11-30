-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.Inh.ptOver_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:09:45.665668+00:00
-- url     : https://prove2.me/submissions/51aeca1f-53ef-4085-a1d1-91a48dce01e6

import Mathlib
import Definitions.hex_0e.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ArithmeticHilbertSamuelLowerBound
import Definitions.hex_bf.hex_6c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsPowSubMemSpanOfIsUnitModOfIsAlgClosed

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.Inh
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Flat
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.Ar.Flat.Inh
theorem _root_.solution (σ : F →+* ℂ) : PtOver (pt F) (RingHom.id F) σ (fun p => σ (pt F p)) := by
  have e : ∀ g : MRing (Idx F), evC (fun p => σ (pt F p)) g = σ (aeval (pt F) g) := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp [evC]
    | add p q hp hq => simp only [evC, map_add] at *; rw [hp, hq]
    | mul_X p i hp => simp only [evC, map_mul, map_X, eval_X, aeval_X] at *; rw [hp]
  refine ⟨⟨fun k => ⟨none, by cases k; simp [pt_none]⟩, fun f hf => ?_⟩, fun a d g h _ _ H => by
    rw [e, e, H, map_mul]; rfl⟩
  have hf' : mConeMap (pt F) f = 0 := hf
  have e2 : ∀ g : MRing (Idx F), eval (fun _ : Unit => (1 : F)) (mConeMap (pt F) g) = aeval (pt F) g := fun g => by
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p i hp => rw [map_mul, map_mul, hp, map_mul]; simp [mConeMap]
  have := e f
  rw [← e2, hf'] at this
  simpa using this
end GlobalTheory.CompanionTheory.Ar.Flat.Inh
