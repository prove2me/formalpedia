-- Prove2me | solution 1 for GlobalTheory.ZH.GlobalGen.sum_eq_zero_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:55:05.933045+00:00
-- url     : https://prove2.me/submissions/f2b61d57-8e7b-4cfc-9bf2-6d6fc8a77401

import Mathlib
import Definitions.hex_00.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ArithBase
import Definitions.hex_37.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsMulPowMemOOfIsAffineOpen
import Definitions.hex_eb.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SpanEqSpanMinor
import Definitions.hex_d9.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGlobalGenerators
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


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
open Matrix
noncomputable section
open GlobalTheory GlobalTheory.ZH GlobalTheory.ZH.GlobalGen
namespace GlobalTheory.ZH.GlobalGen
theorem _root_.solution {A o : Type} [AddGroup A] [Fintype A] [CommRing o] [IsDomain o] (ψ : A → o)
    (h : ∀ a b, ψ (a + b) = ψ a * ψ b) {a : A} (ha : ψ a ≠ 1) : ∑ b, ψ b = 0 := by
  have e : ∑ b, ψ (a + b) = ∑ b, ψ b := Equiv.sum_comp (Equiv.addLeft a) ψ
  simp only [h, ← Finset.mul_sum] at e
  by_contra h0
  exact ha (mul_right_cancel₀ h0 (e.trans (_root_.one_mul _).symm))
end GlobalTheory.ZH.GlobalGen
