-- Prove2me | solution 1 for GlobalTheory.Shin.PrimOrth.injective_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:48:05.988542+00:00
-- url     : https://prove2.me/submissions/188e1ab7-a482-4a7a-8843-cb0cdbba727a

import Mathlib
import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_IsPrimitiveEndClassFunctionInvariantSubspaceMobi
import Definitions.hex_28.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_RootPowerSumCharacterAdditiveAndXSubOnePow
import Definitions.hex_ba.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimitiveFunctionCharpolyGLHarishChandraRecursioStatement
import Definitions.hex_59.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedHarishChandraInductionGLIsTwistedClassFunStatement
import Definitions.hex_d2.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArtinSchreierCocycleRoot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.PrimOrth
variable {F : Type} [Field F]
namespace GlobalTheory.Shin.PrimOrth
theorem _root_.solution {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V] (A : Submodule F V)
    (g h : Module.End F V) (hg : ∀ x ∈ A, g x ∈ A) (hh : h ∈ nilRad A) (hinj : Function.Injective g) :
    Function.Injective (g + h) := by
  simp only [nilRad, Set.mem_setOf_eq] at hh
  obtain ⟨h1, h2⟩ := hh
  have hres : Function.Surjective (g.restrict hg) := by
    rw [← LinearMap.injective_iff_surjective]
    intro u w huw
    apply Subtype.ext; apply hinj
    have := congrArg Subtype.val huw
    simpa [LinearMap.restrict_apply] using this
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  rw [LinearMap.add_apply] at hx
  have hgx : g x ∈ A := by
    have : g x = -(h x) := eq_neg_of_add_eq_zero_left hx
    rw [this]; exact A.neg_mem (h1 x)
  obtain ⟨u, hu⟩ := hres ⟨g x, hgx⟩
  have hgu : g u = g x := by
    have := congrArg Subtype.val hu
    simpa [LinearMap.restrict_apply] using this
  have hxA : x ∈ A := by rw [← hinj hgu]; exact u.2
  have hgx0 : g x = 0 := by rw [h2 x hxA, add_zero] at hx; exact hx
  exact hinj (by rw [hgx0, map_zero])
end GlobalTheory.Shin.PrimOrth
