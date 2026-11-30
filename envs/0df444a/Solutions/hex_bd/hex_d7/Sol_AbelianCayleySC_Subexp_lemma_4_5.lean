-- Prove2me | solution 1 for AbelianCayleySC.Subexp.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Gonçalo Perdigão
-- created : 2026-11-30T17:17:33.283861+00:00
-- url     : https://prove2.me/submissions/7439a209-26b5-4ff9-9d38-27fce02cafc4

import Definitions.hex_e2.hex_6d.Def_AbelianCayleySC_Subexp_Cayley
import Definitions.hex_0c.hex_9c.Def_AbelianCayleySC_Subexp_RegularGraph
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Complex.BigOperators
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_44.hex_e9.Thm_AbelianCayleySC_Subexp_lemma_4_4


open Finset
namespace AbelianCayleySC.Subexp

/-- **Lemma 4.5** (p.11). For an integer `b ≥ 2` and every character `χ`,
`β(χ) ≤ (b/4) λ(χ) + β(bχ)/b`; the paper's `bχ` is `χ ^ b`. -/
theorem _root_.solution {Γ : Type} [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]
    (S : Finset Γ) (hS : IsSymmetricSet S) (b : ℕ) (hb : 2 ≤ b) (χ : AddChar Γ ℂ) :
    charBeta S χ ≤ (b : ℝ) / 4 * charLam S χ + charBeta S (χ ^ b) / (b : ℝ) := by
  classical
  let dist (z : ℝ) : ℝ := ⨅ k : ℤ, |z-(k : ℝ)|
  have bdd (z : ℝ) : BddBelow (Set.range (fun k : ℤ => |z-(k : ℝ)|)) :=
    ⟨0, by rintro _ ⟨k,rfl⟩; exact abs_nonneg _⟩
  have shift (z : ℝ) (k : ℤ) : dist (z + (k : ℝ)) = dist z := by
    unfold dist
    apply le_antisymm
    · apply le_ciInf
      intro j
      refine (ciInf_le (bdd _) (j+k)).trans_eq ?_
      push_cast
      congr 1
      ring
    · apply le_ciInf
      intro j
      refine (ciInf_le (bdd _) (j-k)).trans_eq ?_
      push_cast
      congr 1
      ring
  have normal (q a : ℝ) (hq : 0 < q) : modDist q a / q = dist (a/q) := by
    have he (k : ℤ) : |a-(k:ℝ)*q| = |a/q-(k:ℝ)| * q := by
      rw [show a-(k:ℝ)*q = (a/q-(k:ℝ))*q by field_simp [hq.ne'] <;> ring,
        abs_mul, abs_of_pos hq]
    have hB : BddBelow (Set.range (fun k : ℤ => |a-(k:ℝ)*q|)) :=
      ⟨0, by rintro _ ⟨k,rfl⟩; exact abs_nonneg _⟩
    unfold modDist dist
    apply le_antisymm
    · apply le_ciInf
      intro k
      exact (div_le_iff₀ hq).mpr ((ciInf_le hB k).trans_eq (he k))
    · apply (le_div_iff₀ hq).mpr
      apply le_ciInf
      intro k
      rw [he]
      exact mul_le_mul_of_nonneg_right (ciInf_le (bdd _) k) hq.le
  let θ (ψ : AddChar Γ ℂ) (x : Γ) : ℝ := (charEta ψ x : ℝ) / (orderOf ψ : ℝ)
  have expθ (ψ : AddChar Γ ℂ) (x : Γ) :
      ψ x = Complex.exp (((2*Real.pi*θ ψ x : ℝ) : ℂ) * Complex.I) := by
    have ho := orderOf_pos ψ
    letI : NeZero (orderOf ψ) := ⟨ho.ne'⟩
    have hp : (ψ x) ^ orderOf ψ = 1 := by
      have hh := congrArg (fun c : AddChar Γ ℂ => c x) (pow_orderOf_eq_one ψ)
      simpa only [AddChar.pow_apply, AddChar.one_apply] using hh
    obtain ⟨j,hj,hjval⟩ :=
      (Complex.isPrimitiveRoot_exp (orderOf ψ) ho.ne').eq_pow_of_pow_eq_one hp
    have ex : ∃ j : Fin (orderOf ψ),
        ψ x = Complex.exp (2 * Real.pi * Complex.I * ((j : ℕ) : ℂ) / (orderOf ψ : ℂ)) := by
      refine ⟨⟨j,hj⟩, ?_⟩
      rw [← hjval, ← Complex.exp_nat_mul]
      congr 1
      ring
    have he := Classical.choose_spec ex
    dsimp [θ]
    rw [charEta, dif_pos ex]
    refine he.trans ?_
    congr 1
    push_cast
    ring
  let P (ψ : AddChar Γ ℂ) (x : Γ) : ℝ :=
    modDist (orderOf ψ : ℝ) (charEta ψ x : ℝ) / (orderOf ψ : ℝ)
  have hP (ψ : AddChar Γ ℂ) (x : Γ) : P ψ x = dist (θ ψ x) := by
    apply normal
    exact_mod_cast orderOf_pos ψ
  have hChar (x : Γ) : dist ((b : ℝ) * θ χ x) = P (χ ^ b) x := by
    have hE : Complex.exp (((2*Real.pi*((b : ℝ)*θ χ x) : ℝ) : ℂ)*Complex.I) =
        Complex.exp (((2*Real.pi*θ (χ^b) x : ℝ) : ℂ)*Complex.I) := by
      rw [← expθ (χ^b) x, AddChar.pow_apply, expθ χ x, ← Complex.exp_nat_mul]
      congr 1
      push_cast
      ring
    obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hE
    have hcast : (k : ℂ) * (2 * Real.pi * Complex.I) =
        (((2*Real.pi*(k:ℝ) : ℝ) : ℂ)*Complex.I) := by push_cast; ring
    rw [hcast] at hk
    have him := congrArg Complex.im hk
    simp [Complex.mul_im] at him
    have hz : (b:ℝ)*θ χ x = θ (χ^b) x + (k:ℝ) := by
      apply mul_left_cancel₀ (show (2*Real.pi : ℝ) ≠ 0 by positivity)
      linarith only [him]
    rw [hz, shift, hP]
  have hpoint (x : Γ) : P χ x ≤ (b : ℝ)/4 * (1-(χ x).re) + P (χ^b) x / (b : ℝ) := by
    have h := lemma_4_4 b (orderOf χ) hb (orderOf_pos χ) (charEta χ x)
    have hr : (χ x).re = Real.cos (2*Real.pi*(charEta χ x : ℝ)/(orderOf χ : ℝ)) := by
      rw [expθ χ x, Complex.exp_ofReal_mul_I_re]
      congr 1
      dsimp [θ]
      ring
    have hq : 0 < (orderOf χ : ℝ) := by exact_mod_cast orderOf_pos χ
    have hs : ((b:ℝ)*(charEta χ x:ℝ))/(orderOf χ:ℝ) = (b:ℝ)*θ χ x := by dsimp [θ]; ring
    have hright : modDist (orderOf χ : ℝ) ((b:ℝ)*(charEta χ x:ℝ)) /
        ((b:ℝ)*(orderOf χ:ℝ)) = P (χ^b) x / (b : ℝ) := by
      rw [show (b:ℝ)*(orderOf χ:ℝ) = (orderOf χ:ℝ)*(b:ℝ) from mul_comm _ _,
        ← div_div, normal _ _ hq, hs, hChar]
    rw [← hr, hright] at h
    exact h
  by_cases hS0 : S = ∅
  · simp [hS0, charBeta, charLam, charAlpha]
    positivity
  have hcard : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)
  let w : ℝ := 1 / (S.card : ℝ)
  have hβ (ψ : AddChar Γ ℂ) : charBeta S ψ = w * ∑ x ∈ S, P ψ x := rfl
  have hLam : charLam S χ = w * ∑ x ∈ S, (1-(χ x).re) := by
    have hc : 1 / (S.card : ℂ) = (w : ℂ) := by
      simp only [w, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
    simp only [charLam,charAlpha,hc,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,Complex.re_sum,Finset.sum_sub_distrib,Finset.sum_const,nsmul_one]
    dsimp [w]
    field_simp [hcard] <;> ring
  rw [hβ, hLam, hβ]
  calc
    w * ∑ x ∈ S, P χ x ≤ w * ∑ x ∈ S, ((b : ℝ)/4 * (1-(χ x).re) + P (χ^b) x/(b:ℝ)) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpoint x) (by dsimp [w]; positivity)
    _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; simp only [div_eq_mul_inv, ← Finset.sum_mul]; ring


end AbelianCayleySC.Subexp
