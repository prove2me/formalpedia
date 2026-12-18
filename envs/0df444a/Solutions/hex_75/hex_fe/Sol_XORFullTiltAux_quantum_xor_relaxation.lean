-- Prove2me | solution 1 for XORFullTiltAux.quantum_xor_relaxation
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:08:25.025508+00:00
-- url     : https://prove2.me/submissions/2df01708-00dc-44fd-858d-34478524423d

import Mathlib
import Definitions.hex_a2.hex_94.Def_XORFullTilt_Hardness_TiltedGame

set_option autoImplicit false
open Matrix Kronecker

namespace QXRaux

open XORFullTilt.Hardness
open scoped MatrixOrder ComplexOrder

variable {d e : ℕ}

lemma born_add_left (ψ : State d e) (P₁ P₂ : Matrix (Fin d) (Fin d) ℂ)
    (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ (P₁ + P₂) Q = born ψ P₁ Q + born ψ P₂ Q := by
  simp only [born, Matrix.add_kronecker, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_add_right (ψ : State d e) (P : Matrix (Fin d) (Fin d) ℂ)
    (Q₁ Q₂ : Matrix (Fin e) (Fin e) ℂ) : born ψ P (Q₁ + Q₂) = born ψ P Q₁ + born ψ P Q₂ := by
  simp only [born, Matrix.kronecker_add, Matrix.add_mulVec, dotProduct_add, Complex.add_re]

lemma born_zero_left (ψ : State d e) (Q : Matrix (Fin e) (Fin e) ℂ) : born ψ 0 Q = 0 := by
  simp [born]

lemma born_one_one (ψ : State d e) : born ψ 1 1 = 1 := by
  simp only [born, Matrix.one_kronecker_one, Matrix.one_mulVec]
  have h := ψ.unit
  have : star ψ.vec ⬝ᵥ ψ.vec = ((∑ i, Complex.normSq (ψ.vec i) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  rw [this, h]; simp

lemma born_nonneg (ψ : State d e) {P : Matrix (Fin d) (Fin d) ℂ} {Q : Matrix (Fin e) (Fin e) ℂ}
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) : 0 ≤ born ψ P Q := by
  have h := (hP.kronecker hQ).dotProduct_mulVec_nonneg ψ.vec
  exact (Complex.nonneg_iff.mp h).1

lemma effect_psd {A : Type} [Fintype A] (P : Measurement A d) (a : A) :
    (effect P a).PosSemidef := by
  have h : (0 : Matrix (Fin d) (Fin d) ℂ) ≤ (P.mats a).val := P.nonneg a
  exact Matrix.nonneg_iff_posSemidef.mp h

lemma effect_sum_bool (P : Measurement Bool d) : effect P true + effect P false = 1 := by
  have h := congrArg Subtype.val P.normalized
  simp only [Fintype.sum_bool] at h
  simpa [effect] using h

/-- Every strategy value of a binary game is at most `1`. -/
lemma strategyValue_le_one {X Y : Type} [Fintype X] [Fintype Y]
    (G : MIPRE.Game X Y Bool Bool) (S : QuantumStrategy X Y Bool Bool d e) :
    strategyValue G S ≤ 1 := by
  have hb : ∀ x y, (∑ a, ∑ b, born S.state (effect (S.alice x) a) (effect (S.bob y) b)) = 1 := by
    intro x y
    simp only [Fintype.sum_bool]
    rw [← born_add_right, ← born_add_right, ← born_add_left, effect_sum_bool, effect_sum_bool,
      born_one_one]
  calc strategyValue G S
      ≤ ∑ x, ∑ y, ∑ a, ∑ b, G.μ x y * born S.state (effect (S.alice x) a) (effect (S.bob y) b) := by
        unfold strategyValue
        refine Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
          Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
        have hμ := G.μ_nonneg x y
        have hn := born_nonneg S.state (effect_psd (S.alice x) a) (effect_psd (S.bob y) b)
        split_ifs <;> nlinarith
    _ = ∑ x, ∑ y, G.μ x y := by
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
        simp_rw [← Finset.mul_sum]
        rw [hb x y, mul_one]
    _ = 1 := G.μ_sum_one

/-- The transported strategy: Alice answers `false` deterministically at the bottom question. -/
noncomputable def transport {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (G : TiltedGame X Y) (S : QuantumStrategy X Y Bool Bool d e) :
    QuantumStrategy X Y Bool Bool d e where
  state := S.state
  alice x := if x = G.bottom then zeroMeasurement d else S.alice x
  bob := S.bob

lemma effect_zero (b : Bool) : effect (zeroMeasurement d) b = if b then 0 else 1 := by
  cases b <;> rfl

lemma transport_value {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (G : TiltedGame X Y) (S : QuantumStrategy X Y Bool Bool d e) :
    strategyValue (xorRelaxation G).game (transport G S) = strategyValue G.game S := by
  simp only [strategyValue, transport]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hD : ∀ a b, G.game.D x y a b =
      decide ((if x = G.bottom then b else Bool.xor a b) = G.f x y) := G.rule x y
  simp only [Fintype.sum_bool, hD]
  have hμ : (xorRelaxation G).game.μ = G.game.μ := rfl
  have hD' : ∀ a b, (xorRelaxation G).game.D x y a b = decide (Bool.xor a b = G.f x y) :=
    fun a b => rfl
  simp only [hμ, hD']
  by_cases hx : x = G.bottom
  · simp only [if_pos hx, effect_zero, Bool.false_xor, Bool.true_xor, if_true, born_zero_left,
      Bool.false_eq_true, if_false]
    have e1 : ∀ Q : Matrix (Fin e) (Fin e) ℂ, born S.state (effect (S.alice x) true) Q +
        born S.state (effect (S.alice x) false) Q = born S.state 1 Q := by
      intro Q; rw [← born_add_left, effect_sum_bool]
    cases hf : G.f x y <;> simp [hf] <;>
      first
      | linear_combination (-(G.game.μ x y)) * e1 (effect (S.bob y) true)
      | linear_combination (-(G.game.μ x y)) * e1 (effect (S.bob y) false)
      | linear_combination (G.game.μ x y) * e1 (effect (S.bob y) true)
      | linear_combination (G.game.μ x y) * e1 (effect (S.bob y) false)
  · simp only [if_neg hx]

end QXRaux

open QXRaux in
/-- Literal quantum conjunct of Lemma 3.3: the quantum value of the XOR
relaxation is at least that of the tilted game. -/
theorem solution {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X]
    (G : XORFullTilt.Hardness.TiltedGame X Y) :
    XORFullTilt.Hardness.quantumValue (XORFullTilt.Hardness.xorRelaxation G).game ≥
      XORFullTilt.Hardness.quantumValue G.game := by
  unfold XORFullTilt.Hardness.quantumValue
  apply csSup_le_csSup
  · refine ⟨1, ?_⟩
    rintro v ⟨d, e, S, rfl⟩
    exact strategyValue_le_one _ S
  · -- a trivial strategy exists
    refine ⟨_, 1, 1, ⟨⟨fun _ => 1, by simp⟩, fun _ => XORFullTilt.Hardness.zeroMeasurement 1,
      fun _ => XORFullTilt.Hardness.zeroMeasurement 1⟩, rfl⟩
  · rintro v ⟨d, e, S, rfl⟩
    exact ⟨d, e, transport G S, (transport_value G S).symm⟩
