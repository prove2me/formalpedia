-- Prove2me | solution 1 for SemisimpleQFT.lemma_4_22
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T15:08:04.673911+00:00
-- url     : https://prove2.me/submissions/717932d3-195a-43ab-a9ba-8be4d7bfdb10

import Mathlib
import Definitions.hex_87.hex_dc.Def_SemisimpleQFT_Diagram

/- Solution for SemisimpleQFT.lemma_4_22 (Foxman, Nehoran, Ding, arXiv:2605.05337, Lemma 4.22). The trace formula
   `ssq_trace` and its helpers are reused from our accepted proof of SemisimpleQFT.corollary_4_21 (Apache 2.0). -/

open SemisimpleQFT

/-- The labelling of the vertices by `x` (top row) and `y` (bottom row). -/
def ssqLab {n d : ℕ} (x y : Fin n → Fin d) : Vertex n → Fin d :=
  fun v => if v.1 then y v.2 else x v.2

/-- Pairs of row labellings are the same as vertex labellings. -/
def ssqEquiv (n d : ℕ) : (Fin n → Fin d) × (Fin n → Fin d) ≃ (Vertex n → Fin d) where
  toFun p := ssqLab p.1 p.2
  invFun f := (fun i => f (false, i), fun i => f (true, i))
  left_inv p := by ext <;> simp [ssqLab]
  right_inv f := by
    funext v
    rcases v with ⟨b, i⟩
    cases b <;> simp [ssqLab]

lemma ssq_ok_iff {n d : ℕ} (D : Diagram n) (f : Vertex n → Fin d) :
    (∀ u v : Vertex n, D u v → f u = f v) ↔ D ≤ Setoid.ker f := by
  rw [Setoid.le_def]
  exact ⟨fun h _ _ huv => Setoid.ker_def.2 (h _ _ huv), fun h u v huv => Setoid.ker_def.1 (h huv)⟩

/-- Labellings constant on the blocks of `S` correspond to labellings of the blocks. -/
def ssqQuotEquiv {n d : ℕ} (S : Diagram n) :
    {f : Vertex n → Fin d // S ≤ Setoid.ker f} ≃ (Quotient S → Fin d) where
  toFun f := Quotient.lift f.1 fun _ _ h => Setoid.ker_def.1 (f.2 h)
  invFun g := ⟨g ∘ Quotient.mk S, Setoid.le_def.2 fun h =>
    Setoid.ker_def.2 (by simp [Function.comp, Quotient.sound h])⟩
  left_inv f := by ext; rfl
  right_inv g := by funext q; induction q using Quotient.inductionOn; rfl

theorem ssq_trace {n : ℕ} (d : ℕ) (D E : Diagram n) :
    Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E) = (d : ℂ) ^ cc (join D E) := by
  classical
  have hent : ∀ (S : Diagram n) (x y : Fin n → Fin d),
      schurDiagram d S x y = if S ≤ Setoid.ker (ssqLab x y) then (1 : ℂ) else 0 := by
    intro S x y
    simp only [schurDiagram, Matrix.of_apply]
    rw [← ssq_ok_iff]
    split_ifs with ha hb hb <;> first | rfl | exact absurd ha hb | exact absurd hb ha
  have h1 : Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E) =
      ∑ p : (Fin n → Fin d) × (Fin n → Fin d),
        if D ≤ Setoid.ker (ssqLab p.1 p.2) ∧ E ≤ Setoid.ker (ssqLab p.1 p.2) then (1 : ℂ) else 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, hent,
      apply_ite star, star_one, star_zero, ite_zero_mul_ite_zero, one_mul]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h2 : ∀ f : Vertex n → Fin d,
      (D ≤ Setoid.ker f ∧ E ≤ Setoid.ker f) ↔ join D E ≤ Setoid.ker f := by
    intro f; rw [join, sup_le_iff]
  rw [h1]
  refine (Fintype.sum_equiv (ssqEquiv n d) _
    (fun f => if join D E ≤ Setoid.ker f then (1 : ℂ) else 0)
    (fun p => if_congr (h2 _) rfl rfl)).trans ?_
  rw [Finset.sum_boole]
  have h3 : (Finset.univ.filter fun f : Vertex n → Fin d => join D E ≤ Setoid.ker f).card =
      d ^ cc (join D E) := by
    rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (ssqQuotEquiv (d := d) (join D E)), Nat.card_fun, Nat.card_eq_fintype_card,
      Fintype.card_fin, cc]
  rw [h3]
  push_cast
  rfl

/-- the quotient map `V/D → V/J` for `D ≤ J` -/
def ssqMap {n : ℕ} {D J : Diagram n} (h : D ≤ J) : Quotient D → Quotient J :=
  Quotient.lift (Quotient.mk J) fun _ _ hab => Quotient.sound (h hab)

lemma ssqMap_surj {n : ℕ} {D J : Diagram n} (h : D ≤ J) : Function.Surjective (ssqMap h) := by
  intro q; induction q using Quotient.inductionOn with
  | h a => exact ⟨Quotient.mk D a, rfl⟩

lemma ssq_cc_le {n : ℕ} {D J : Diagram n} (h : D ≤ J) : cc J ≤ cc D :=
  Nat.card_le_card_of_surjective _ (ssqMap_surj h)

lemma ssq_eq_of_cc {n : ℕ} {D J : Diagram n} (h : D ≤ J) (hc : cc D ≤ cc J) : D = J := by
  have hb := (ssqMap_surj h).bijective_of_nat_card_le hc
  refine le_antisymm h fun a b hab => ?_
  have : ssqMap h (Quotient.mk D a) = ssqMap h (Quotient.mk D b) := Quotient.sound hab
  exact Quotient.exact (hb.1 this)

theorem ssq_lemma_4_22 {n : ℕ} (D E : Diagram n) : 2 * cc (join D E) ≤ cc D + cc E ∧
    (2 * cc (join D E) = cc D + cc E ↔ D = E) ∧
    (∀ d : ℕ, 1 ≤ d → D ≠ E → ‖((scale d D : ℝ) : ℂ) * ((scale d E : ℝ) : ℂ) *
      Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E)‖ ≤
        (d : ℝ) ^ ((n : ℝ) - 1 / 2)) := by
  have hD : D ≤ join D E := le_sup_left
  have hE : E ≤ join D E := le_sup_right
  have h1 := ssq_cc_le hD
  have h2 := ssq_cc_le hE
  have hiff : 2 * cc (join D E) = cc D + cc E ↔ D = E := by
    constructor
    · intro heq
      have e1 := ssq_eq_of_cc hD (by omega)
      have e2 := ssq_eq_of_cc hE (by omega)
      exact e1.trans e2.symm
    · rintro rfl; simp [join]; ring
  refine ⟨by omega, hiff, fun d hd hne => ?_⟩
  have hlt : 2 * cc (join D E) + 1 ≤ cc D + cc E := by
    have := mt hiff.1 hne; omega
  rw [ssq_trace]
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have hdpow : ((d : ℂ) ^ cc (join D E)) = (((d : ℝ) ^ (cc (join D E) : ℝ) : ℝ) : ℂ) := by
    rw [Real.rpow_natCast]; push_cast; rfl
  rw [hdpow, ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by unfold scale; positivity)]
  unfold scale
  rw [← Real.rpow_add hd0, ← Real.rpow_add hd0]
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hd)
  have : (2 * cc (join D E) + 1 : ℝ) ≤ cc D + cc E := by exact_mod_cast hlt
  linarith

theorem solution {n : ℕ} (D E : Diagram n) : 2 * cc (join D E) ≤ cc D + cc E ∧
    (2 * cc (join D E) = cc D + cc E ↔ D = E) ∧
    (∀ d : ℕ, 1 ≤ d → D ≠ E → ‖((scale d D : ℝ) : ℂ) * ((scale d E : ℝ) : ℂ) *
      Matrix.trace ((schurDiagram d D).conjTranspose * schurDiagram d E)‖ ≤
        (d : ℝ) ^ ((n : ℝ) - 1 / 2)) :=
  ssq_lemma_4_22 D E
