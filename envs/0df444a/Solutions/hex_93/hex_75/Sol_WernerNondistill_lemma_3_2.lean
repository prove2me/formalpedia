-- Prove2me | solution 1 for WernerNondistill.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:52:52.603061+00:00
-- url     : https://prove2.me/submissions/818b4f96-e1a6-4af9-95e1-090162847305

import Mathlib
import Definitions.hex_fc.hex_a0.Def_WernerNondistill_MatrixBasics
import Definitions.hex_f4.hex_89.Def_WernerNondistill_QForm
import Definitions.hex_33.hex_9c.Def_WernerNondistill_QubitMarginal

open Matrix

open WernerNondistill

set_option linter.unusedSectionVars false

namespace P2M_93755461

variable {k : ℕ} {ι : Fin k → Type} [∀ i, Fintype (ι i)] [∀ i, DecidableEq (ι i)]

lemma restrict_merge_in (J : Finset (Fin k)) (u : ∀ i : {i // i ∈ J}, ι i)
    (w : ∀ i : {i // i ∉ J}, ι i) :
    (fun i : {i // i ∈ J} => merge J u w i) = u := by
  funext ⟨i, hi⟩; simp [merge, hi]

lemma restrict_merge_out (J : Finset (Fin k)) (u : ∀ i : {i // i ∈ J}, ι i)
    (w : ∀ i : {i // i ∉ J}, ι i) :
    (fun i : {i // i ∉ J} => merge J u w i) = w := by
  funext ⟨i, hi⟩; simp [merge, hi]

lemma sum_merge (J : Finset (Fin k)) (f : (∀ i, ι i) → ℂ) :
    ∑ x, f x = ∑ u : (∀ i : {i // i ∈ J}, ι i), ∑ w : (∀ i : {i // i ∉ J}, ι i),
      f (merge J u w) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.piEquivPiSubtypeProd (fun i => i ∈ J) ι) _ _ (fun x => by
    congr 1; funext i; simp only [merge, Equiv.piEquivPiSubtypeProd_apply]; split <;> rfl)

lemma key (J : Finset (Fin k)) (F : (∀ i, ι i) → (∀ i, ι i) → ℂ) :
    ∑ x, ∑ y, (if (fun i : {i // i ∉ J} => x i) = (fun i => y i) then F x y else 0) =
      ∑ w : (∀ i : {i // i ∉ J}, ι i), ∑ u : (∀ i : {i // i ∈ J}, ι i),
        ∑ v : (∀ i : {i // i ∈ J}, ι i), F (merge J u w) (merge J v w) := by
  rw [sum_merge J, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ => ?_))
  rw [sum_merge J]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [restrict_merge_out]
  rw [Finset.sum_ite_eq]
  simp

lemma reorder6 {A B C D E G : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    [Fintype E] [Fintype G] (f : A → B → C → D → E → G → ℂ) :
    ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ a, f a b c d e g =
      ∑ a, ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g := by
  calc ∑ b, ∑ c, ∑ d, ∑ e, ∑ g, ∑ a, f a b c d e g
      = ∑ b, ∑ c, ∑ d, ∑ e, ∑ a, ∑ g, f a b c d e g := by
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ =>
          Finset.sum_congr rfl (fun d _ => Finset.sum_congr rfl (fun e _ => Finset.sum_comm))))
    _ = ∑ b, ∑ c, ∑ d, ∑ a, ∑ e, ∑ g, f a b c d e g := by
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ =>
          Finset.sum_congr rfl (fun d _ => Finset.sum_comm)))
    _ = ∑ b, ∑ c, ∑ a, ∑ d, ∑ e, ∑ g, f a b c d e g := by
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_congr rfl (fun c _ => Finset.sum_comm))
    _ = ∑ b, ∑ a, ∑ c, ∑ d, ∑ e, ∑ g, f a b c d e g := by
        refine Finset.sum_congr rfl (fun b _ => Finset.sum_comm)
    _ = _ := Finset.sum_comm

end P2M_93755461

open P2M_93755461 in
theorem solution (k : ℕ) (hk : 1 ≤ k) {ι : Fin k → Type} [∀ i, Fintype (ι i)]
    [∀ i, DecidableEq (ι i)] (e d : Fin 2 → (∀ i, ι i) → ℂ) (he : IsOrthonormalPair e)
    (J : Finset (Fin k)) :
    star (contrDelta d) ⬝ᵥ (margEmbed J (contrPsi e) *ᵥ contrDelta d) =
      ((1 / 2 * frobSq (ptraceJ J (contrC e d)) : ℝ) : ℂ) := by
  have hsq : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    push_cast; ring
  -- Step A: rewrite LHS
  have hA : star (contrDelta d) ⬝ᵥ (margEmbed J (contrPsi e) *ᵥ contrDelta d) =
      ∑ x, ∑ y, (if (fun i : {i // i ∉ J} => x i) = (fun i => y i) then
        (∑ s : Fin 2, ∑ t : Fin 2, star (d s x) * ((∑ z : (∀ i : {i // i ∉ J}, ι i),
          contrPsi e (merge J (fun i => x i) z, s) * star (contrPsi e (merge J (fun i => y i) z, t)))
           * d t y)) else 0) := by
    simp only [dotProduct, mulVec, Pi.star_apply, contrDelta, margEmbed, Matrix.of_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    split_ifs with h
    · rfl
    · simp
  rw [hA, key J]
  have hst : star ((Real.sqrt 2 : ℂ))⁻¹ = ((Real.sqrt 2 : ℂ))⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  simp only [restrict_merge_in, contrPsi, star_mul', hst]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  -- RHS
  simp only [frobSq, ptraceJ, contrC, Matrix.of_apply]
  push_cast
  simp_rw [← Complex.mul_conj', ← Complex.star_def, star_sum, star_mul', star_star,
    Finset.sum_mul_sum, Finset.mul_sum]
  conv_rhs => rw [← reorder6]
  refine Finset.sum_congr rfl (fun w _ => Finset.sum_congr rfl (fun u _ =>
    Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun s _ =>
    Finset.sum_congr rfl (fun t _ => Finset.sum_congr rfl (fun z _ => ?_))))))
  rw [← hsq]; ring
