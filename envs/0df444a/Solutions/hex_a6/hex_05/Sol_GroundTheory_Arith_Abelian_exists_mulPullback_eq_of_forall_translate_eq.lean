-- Prove2me | solution 1 for GroundTheory.Arith.Abelian.exists_mulPullback_eq_of_forall_translate_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T08:37:08.536423+00:00
-- url     : https://prove2.me/submissions/4ab30774-527f-4e73-9587-73d99fc741aa

import Mathlib
import Definitions.hex_73.hex_ee.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilTranslate
import Definitions.hex_ae.hex_78.Def_GroundTheory_ArithmeticGeometry_AbelianVarieties_WeilFixedField
import Theorems.hex_4d.hex_6b.Thm_GroundTheory_Arith_Abelian_card_torsionTranslations
import Theorems.hex_ba.hex_11.Thm_GroundTheory_Arith_Abelian_degree_mulIsogeny


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Arith GroundTheory.Arith.Abelian
open Polynomial WeierstrassCurve WeierstrassCurve.Affine
universe u
variable {F : Type u} [Field F] [DecidableEq F] [IsAlgClosed F] (W : WeierstrassCurve F)
  [W.IsElliptic]
namespace GroundTheory.Arith.Abelian
theorem _root_.solution {n : ℤ} (hn : (n : F) ≠ 0) (hn0 : n ≠ 0)
    {g : W.toAffine.FunctionField} (h : ∀ S : W.toAffine.Point, n • S = 0 → translate W S g = g) :
    ∃ f, mulPullback W n hn0 f = g := by
  set M := mulPullbackField W hn0
  set H := torsionTranslations W hn0
  have hdeg : Module.finrank M W.toAffine.FunctionField = n.natAbs ^ 2 :=
    degree_mulIsogeny W hn0
  have hpos : 0 < n.natAbs ^ 2 := pow_pos (Int.natAbs_pos.mpr hn0) 2
  have : FiniteDimensional M W.toAffine.FunctionField :=
    Module.finite_of_finrank_pos (by rw [hdeg]; exact hpos)
  have hfix : Module.finrank (IntermediateField.fixedField H) W.toAffine.FunctionField =
      n.natAbs ^ 2 := by
    rw [IntermediateField.finrank_fixedField_eq_card, card_torsionTranslations W hn hn0]
  have hone : Module.finrank M (IntermediateField.fixedField H) = 1 := by
    have : Module.Free M (IntermediateField.fixedField H) := Module.Free.of_divisionRing _ _
    have : Module.Free (IntermediateField.fixedField H) W.toAffine.FunctionField :=
      Module.Free.of_divisionRing _ _
    have := Module.finrank_mul_finrank M (IntermediateField.fixedField H) W.toAffine.FunctionField
    rw [hfix, hdeg] at this
    exact (Nat.mul_eq_right hpos.ne').mp this
  have hbot : IntermediateField.fixedField H = ⊥ := IntermediateField.finrank_eq_one_iff.mp hone
  have hg : g ∈ IntermediateField.fixedField H := by
    rintro ⟨σ, S, hS, hσ⟩
    exact (hσ g).trans (h S hS)
  rw [hbot, IntermediateField.mem_bot] at hg
  obtain ⟨⟨m, hm⟩, rfl⟩ := hg
  obtain ⟨f, rfl⟩ := AlgHom.mem_fieldRange.mp hm
  exact ⟨f, rfl⟩
end GroundTheory.Arith.Abelian
