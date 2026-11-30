-- Prove2me | solution 1 for GlobalTheory.ZH.MinorBundle.eq_zero_of_divisible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T06:43:45.037379+00:00
-- url     : https://prove2.me/submissions/bfb83d78-0cef-4f72-a944-179e7e406fed

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_72.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsAdaptedBasisTestLattice
import Definitions.hex_fa.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsBundleOfDividingMaximalMinor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open Matrix GlobalTheory.ZH.DualLattice
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.MinorBundle
namespace GlobalTheory.ZH.MinorBundle
theorem _root_.solution {X : Type} [AddCommGroup X] [Module.Free ℤ X] {m : ℕ} (hm : 2 ≤ m)
    (h : ∀ x : X, ∃ x', m • x' = x) (x : X) : x = 0 := by
  let b := Module.Free.chooseBasis ℤ X
  refine b.ext_elem fun i => ?_
  exfalso
  obtain ⟨x', hx⟩ := h (b i)
  have e := congrArg (fun v => b.repr v i) hx
  simp only [map_nsmul, Finsupp.smul_apply, Module.Basis.repr_self, Finsupp.single_eq_same, nsmul_eq_mul] at e
  have := Int.eq_one_of_mul_eq_one_right (by positivity) e
  omega
end GlobalTheory.ZH.MinorBundle
