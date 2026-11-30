-- Prove2me | solution 1 for PositivityTheory.KB.AffineStabilizerVanishing.finite_cosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:51:36.950462+00:00
-- url     : https://prove2.me/submissions/d58dcdf7-453a-4fd3-8bba-cd58ac455db5

import Definitions.hex_1b.hex_d6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PHeckeFormal
import Definitions.hex_97.hex_80.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PermMatrixMulApply
import Theorems.hex_40.hex_44.Thm_PositivityTheory_KB_AffineStabilizerVanishing_mem_Gq_iff
import Theorems.hex_5b.hex_ba.Thm_PositivityTheory_KB_AffineStabilizerVanishing_span_isMaximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix UpperTheory.V.KT UpperTheory.V.KL
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.AffineStabilizerVanishing
open PositivityTheory.KB
variable {L : Type} [Field L] [NumberField L]
namespace PositivityTheory.KB.AffineStabilizerVanishing
theorem _root_.solution (N : ℕ) (π : 𝓞 L) (hπ : Prime π) :
    Finite (Quotient (QuotientGroup.rightRel (Gq (toK L N) (qel L N π hπ.ne_zero)))) := by
  haveI := span_isMaximal hπ
  rcases N with _ | N
  · haveI : Subsingleton (Gm L 0) := ⟨fun a b => Units.ext (Matrix.ext fun i => i.elim0)⟩
    haveI : Finite (Gm L 0) := Finite.of_subsingleton
    exact Quotient.finite _
  · let f : Quotient (QuotientGroup.rightRel (Gq (toK L (N + 1)) (qel L (N + 1) π hπ.ne_zero))) →
        (Fin (N + 1) → 𝓞 L ⧸ Ideal.span {π}) := fun x l =>
      Ideal.Quotient.mk _ (((x.out⁻¹ : Gm L (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) l 0)
    refine Finite.of_injective f fun x y hxy => ?_
    rw [← Quotient.out_eq x, ← Quotient.out_eq y]
    apply Quotient.sound
    refine QuotientGroup.rightRel_apply.2 ?_
    rw [mem_Gq_iff]
    intro i j hj hi
    have hj' : j = 0 := Fin.ext hj
    subst hj'
    set a := x.out
    set b := y.out
    have e1 : ∑ l, (b : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) i l *
        ((b⁻¹ : Gm L (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) l 0 = 0 := by
      have := congrFun (congrFun (Units.mul_inv b) i) 0
      rw [Matrix.mul_apply] at this
      rw [this, Matrix.one_apply, if_neg]
      exact fun h => hi (by rw [h]; rfl)
    have hmem : ∀ l, ((a⁻¹ : Gm L (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) l 0 -
        ((b⁻¹ : Gm L (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) l 0 ∈ Ideal.span {π} := fun l =>
      Ideal.Quotient.eq.1 (congrFun hxy l)
    rw [Units.val_mul, Matrix.mul_apply]
    have : ∑ l, (b : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) i l *
        ((a⁻¹ : Gm L (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) l 0 =
        ∑ l, (b : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) i l *
        (((a⁻¹ : Gm L (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) l 0 -
          ((b⁻¹ : Gm L (N + 1)) : Matrix (Fin (N + 1)) (Fin (N + 1)) (𝓞 L)) l 0) := by
      simp only [mul_sub, Finset.sum_sub_distrib, e1, sub_zero]
    rw [this]
    exact Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (hmem l)
end PositivityTheory.KB.AffineStabilizerVanishing
