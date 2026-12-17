-- Prove2me | solution 1 for QuantumCDS.recovery_bound
-- status  : ACCEPTED   (prove)
-- author  : @Kevin Bogner
-- created : 2026-12-17T06:47:14.868066+00:00
-- url     : https://prove2.me/submissions/bb7c79c2-04a2-48b7-b95b-b365b50e3116

import Definitions.hex_a3.hex_62.Def_SqrtCDS_Model
import Definitions.hex_8c.hex_71.Def_SqrtCDS_Recovery
import Definitions.hex_d8.hex_1a.Def_SqrtCDS_Tile
import Lean.Elab.Tactic.ElabTerm
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Rat
import Mathlib.Algebra.Module.LinearMap.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Polynomial
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.Algebra.Ring.Defs
import Mathlib.Algebra.Ring.Fin
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.OfNorm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Affine.AddTorsor
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.DoubleDual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Seminorm
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Log.Summable
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.Combinatorics.Additive.Dissociation
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sigma
import Mathlib.Data.Finite.Sum
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Bitwise
import Mathlib.Data.Int.Interval
import Mathlib.Data.List.InsertIdx
import Mathlib.Data.List.OfFn
import Mathlib.Data.Multiset.Fintype
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Nat.Log
import Mathlib.Data.Prod.Lex
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.PowersetCard
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Pi
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.SpecificCodomains.Pi
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.Order.BooleanAlgebra.Basic
import Mathlib.Order.Filter.AtTopBot.Archimedean
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.AtTopBot.Defs
import Mathlib.Order.Filter.Finite
import Mathlib.Order.Hom.Set
import Mathlib.Order.MinMax
import Mathlib.Order.Zorn
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Tactic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Topology.MetricSpace.Bounded
import Theorems.hex_81.hex_22.Thm_QuantumCDS_decoder_approximation
import Theorems.hex_f4.hex_1e.Thm_QuantumCDS_mean_operator_rigidity

namespace QuantumCDS.Compression
end QuantumCDS.Compression

-- Quantum/Interfaces.lean

section

namespace QuantumCDS

noncomputable section

variable {X Y : Type} [Fintype X] [Fintype Y]

variable {L R U V : Type} [Fintype L] [Fintype R] [Fintype U] [Fintype V] {n : ℕ}

variable {Z : Type} [Fintype Z]

/-- The pointwise consequence of the matrix Walsh bound used for recovery. -/
def OperatorRigidity : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
    ∀ (n r : ℕ) (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      [Nonempty A] [Nonempty B] (M : Table n A B), HasRank M r →
      (∀ x y, loss (M x y - (walsh x y : ℂ) • 1) ≤ δ) →
      c * Real.sqrt n ≤ Real.logb 2 (1 + (r : ℝ))

end
end QuantumCDS
end


-- Quantum/Walsh.lean

section

namespace QuantumCDS

noncomputable section

open Finset

open scoped BigOperators

abbrev Cells (n : ℕ) := Word n × Word n

variable {n : ℕ}

def shift (x y : Word n) : Word n := fun i => x i ^^ y i

lemma shift_shift (x y : Word n) : shift x (shift x y) = y := by
  funext i
  simp [shift]

lemma walsh_product (x y : Word n) :
    walsh x y = ∏ i, if x i && y i then (-1 : ℝ) else 1 := by
  rw [← prod_filter, prod_const]
  unfold walsh ip
  generalize (univ.filter fun i => x i && y i).card = k
  rcases Nat.even_or_odd k with h|h
  · rw [h.neg_one_pow]; simp [Nat.even_iff.mp h]
  · rw [h.neg_one_pow]; simp [Nat.odd_iff.mp h]

lemma walsh_shift (x y u v : Word n) :
    walsh (shift x u) (shift y v) =
      walsh x y * (walsh x v * walsh u y * walsh u v) := by
  simp only [walsh_product, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ => by
    simp only [shift]
    by_cases hx : x i <;> by_cases hu : u i <;> by_cases hy : y i <;> by_cases hv : v i <;> simp_all

def localSign (u v y : Word n) := ip u y ^^ ip u v

lemma walsh_sign (x y u v : Word n) :
    (if ip x v = localSign u v y then (1:ℝ) else -1) =
    walsh x y * walsh (shift x u) (shift y v) := by
  rw [walsh_shift]
  unfold walsh localSign
  cases ip x v <;> cases ip u y <;> cases ip u v <;> cases ip x y <;> norm_num

lemma cells_card (n : ℕ) : Fintype.card (Cells n) = 4^n := by
  simp [Cells,Word,← mul_pow]

lemma mean_expect (f : Word n → Word n → ℝ) :
    mean f = 𝔼 s : Cells n, f s.1 s.2 := by
  rw [Fintype.expect_eq_sum_div_card, cells_card, Fintype.sum_prod_type, mean]
  norm_num

lemma shift_mean (x y : Word n) (f : Word n → Word n → ℝ) :
    (𝔼 u : Cells n, f (shift x u.1) (shift y u.2)) = mean f := by
  let e : Cells n ≃ Cells n :=
    ⟨fun z => (shift x z.1,shift y z.2), fun z => (shift x z.1,shift y z.2),
      fun z => by simp [shift_shift], fun z => by simp [shift_shift]⟩
  rw [mean_expect, Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact congrArg (· / (Fintype.card (Cells n) : ℝ)) (e.sum_comp fun s => f s.1 s.2)

def test (f : Word n → Word n → ℝ) (z u : Cells n) : ℝ :=
  if ip z.1 u.2 = localSign u.1 u.2 z.2 then f (shift z.1 u.1) (shift z.2 u.2) else 0

lemma test_mean (f : Word n → Word n → ℝ) (x y : Word n) :
    (𝔼 u, test f (x,y) u) = mean f / 2 + bias f / 2 * walsh x y := by
  have he (u : Cells n) : test f (x,y) u = (1/2) * f (shift x u.1) (shift y u.2) +
      (walsh x y/2) * (walsh (shift x u.1) (shift y u.2) * f (shift x u.1) (shift y u.2)) := by
    rw [show ∀ a b t : ℝ, a/2 * (b*t) = (a*b)/2*t by intros; ring,
      ← walsh_sign]
    unfold test
    dsimp
    split <;> ring
  have h : bias f = mean fun x y => walsh x y * f x y := by
    unfold bias
    congr 1
    funext a b
    unfold walsh
    split <;> ring
  simp_rw [he]
  rw [expect_add_distrib, ← mul_expect, ← mul_expect, shift_mean,
    shift_mean x y (fun a b => walsh a b * f a b), ← h]
  ring

end
end QuantumCDS
end


-- Quantum/LossInterpolation.lean

section

namespace QuantumCDS.Loss

open Finset

noncomputable section

private def Respects (g : ℝ → ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (x y z : I → ℝ),
    (∀ t : ℝ, 0 ≤ t → ∑ i, min (x i) t ≤ (∑ i, min (y i) t) + ∑ i, min (z i) t) →
    ∑ i, g (x i) ≤ (∑ i, g (y i)) + ∑ i, g (z i)

private lemma extend {g : ℝ → ℝ} (hg : Respects g)
    {s t c : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (hc : 0 ≤ c) :
    Respects (fun x => g (min x s) + c * min x t) := by
  intro I _ x y z h
  have h₀ := hg (fun i => min (x i) s) (fun i => min (y i) s) (fun i => min (z i) s)
    (fun u hu => by simpa only [min_assoc] using h (min s u) (le_min hs hu))
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [h₀, mul_le_mul_of_nonneg_left (h t ht) hc]

private lemma interpolant (S : Finset ℝ) (hz : 0 ∈ S) (hn : ∀ x ∈ S, 0 ≤ x)
    (a : ℝ) (hslope : ∀ x ∈ S, ∀ y ∈ S, x < y → a * (Real.sqrt x + Real.sqrt y) ≤ 1) :
    ∃ g : ℝ → ℝ, Respects g ∧ ∀ x ∈ S, g x = Real.sqrt x - a*x := by
  induction S using Finset.strongInductionOn generalizing a with
  | _ S ih =>
    let t := S.max' ⟨0,hz⟩
    have ht : t ∈ S := S.max'_mem _
    have ht' : ∀ x ∈ S, x ≤ t := fun x hx => S.le_max' x hx
    by_cases h0 : t = 0
    · refine ⟨fun _ => 0, ?_, ?_⟩
      · intro I _ x y z h
        simp
      · intro x hx
        have hx0 := le_antisymm ((ht' x hx).trans_eq h0) (hn x hx)
        simp [hx0]
    have ht0 : 0 < t := lt_of_le_of_ne (hn t ht) (Ne.symm h0)
    let T := S.erase t
    have hz' : 0 ∈ T := mem_erase.mpr ⟨Ne.symm h0, hz⟩
    let s := T.max' ⟨0,hz'⟩
    have hs : s ∈ T := T.max'_mem _
    have hs' : ∀ x ∈ T, x ≤ s := fun x hx => T.le_max' x hx
    obtain ⟨hsne, hsS⟩ := mem_erase.mp hs
    have hst := lt_of_le_of_ne (ht' _ hsS) hsne
    have hs0 := hn s hsS
    let b := (Real.sqrt s + Real.sqrt t)⁻¹
    have hp : 0 < Real.sqrt s + Real.sqrt t := by positivity
    have hb : 0 ≤ b := (inv_pos.mpr hp).le
    have hb' : b * (Real.sqrt s + Real.sqrt t) = 1 := inv_mul_cancel₀ hp.ne'
    have hba : a ≤ b := le_of_mul_le_mul_right ((hslope _ hsS _ ht hst).trans_eq hb'.symm) hp
    obtain ⟨g,hg,hge⟩ := ih T (erase_ssubset ht) hz' (fun x hx => hn _ (mem_of_mem_erase hx))
      b (by
        intro x hx y hy _
        exact (mul_le_mul_of_nonneg_left (add_le_add (Real.sqrt_le_sqrt (hs' _ hx))
          (Real.sqrt_le_sqrt ((hs' _ hy).trans hst.le))) hb).trans_eq hb')
    refine ⟨fun x => g (min x s) + (b-a)*min x t, extend hg hs0 ht0.le (sub_nonneg.mpr hba), ?_⟩
    intro x hx
    simp only [min_eq_left (ht' _ hx)]
    by_cases he : x = t
    · rw [he, min_eq_right hst.le, hge _ hs]
      have hsec : b * (t - s) = Real.sqrt t - Real.sqrt s := by
        calc
          _ = b * (Real.sqrt s + Real.sqrt t) * (Real.sqrt t - Real.sqrt s) := by
            rw [mul_assoc, add_comm, ← sq_sub_sq, Real.sq_sqrt ht0.le, Real.sq_sqrt hs0]
          _ = _ := by rw [hb', one_mul]
      linarith only [hsec]
    · have hT : x ∈ T := mem_erase.mpr ⟨he,hx⟩
      rw [min_eq_left (hs' _ hT), hge _ hT]
      ring

lemma sqrt_sums {I : Type} [Fintype I] (x y z : I → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hy : ∀ i, 0 ≤ y i) (hz : ∀ i, 0 ≤ z i)
    (h : ∀ t : ℝ, 0 ≤ t → ∑ i, min (x i) t ≤ (∑ i, min (y i) t) + ∑ i, min (z i) t) :
    ∑ i, Real.sqrt (x i) ≤ (∑ i, Real.sqrt (y i)) + ∑ i, Real.sqrt (z i) := by
  let S := insert (0 : ℝ) (univ.image x ∪ univ.image y ∪ univ.image z)
  have hn : ∀ t ∈ S, 0 ≤ t := by
    intro t ht
    simp only [S, mem_insert, mem_union, mem_image, mem_univ, true_and] at ht
    rcases ht with rfl | ((⟨i,rfl⟩ | ⟨i,rfl⟩) | ⟨i,rfl⟩)
    · exact le_rfl
    · exact hx i
    · exact hy i
    · exact hz i
  obtain ⟨g,hg,he⟩ := interpolant S (mem_insert_self ..) hn 0 (by simp)
  have he' : ∀ t ∈ S, g t = Real.sqrt t := by simpa using he
  have ex i := he' (x i) (by simp [S])
  have ey i := he' (y i) (by simp [S])
  have ez i := he' (z i) (by simp [S])
  simpa only [ex, ey, ez] using hg x y z h

end
end Loss
end QuantumCDS
end


-- Quantum/LossBasic.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

def D (s : I → ℝ) : Matrix I I ℂ := diagonal (fun i => (s i : ℂ))

lemma D_mul (s t : I → ℝ) : D s * D t = D (fun i => s i * t i) := by
  simp [D, diagonal_mul_diagonal]

omit [Fintype I] in
lemma D_add (s t : I → ℝ) : D s + D t = D (fun i => s i + t i) := by
  simp [D, diagonal_add]

omit [Fintype I] in
lemma D_star (s : I → ℝ) : (D s)ᴴ = D s := by
  ext i j
  by_cases h : i = j <;> simp [D, h, Ne.symm]

def V (M : Matrix I I ℂ) : Matrix I I ℂ :=
  (posSemidef_conjTranspose_mul_self M).isHermitian.eigenvectorUnitary

lemma V_star (M : Matrix I I ℂ) : V M * (V M)ᴴ = 1 :=
  Unitary.coe_mul_star_self _

lemma star_V (M : Matrix I I ℂ) : (V M)ᴴ * V M = 1 :=
  Unitary.coe_star_mul_self _

lemma sn (M : Matrix I I ℂ) (i : I) : 0 ≤ singular M i :=
  Real.sqrt_nonneg _

lemma gram (M : Matrix I I ℂ) :
    (M * V M)ᴴ * (M * V M) = D (fun i => singular M i ^ 2) := by
  let h := posSemidef_conjTranspose_mul_self M
  have he := h.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at he
  rw [conjTranspose_mul, ← mul_assoc, mul_assoc (V M)ᴴ, show V M =
    (h.isHermitian.eigenvectorUnitary : Matrix I I ℂ) from rfl, he]
  unfold D
  congr 1
  funext i
  simp only [singular, Real.sq_sqrt (h.eigenvalues_nonneg i)]
  rfl

lemma sum_singular_of_gram {M U : Matrix I I ℂ} {s : I → ℝ}
    (hu : U * Uᴴ = 1) (hs : ∀ i, 0 ≤ s i)
    (h : (M * U)ᴴ * (M * U) = D (fun i => s i ^ 2)) (f : ℝ → ℝ) :
    ∑ i, f (singular M i) = ∑ i, f (s i) := by
  have hc : (Mᴴ * M).charpoly = (D (fun i => s i ^ 2)).charpoly := by
    rw [← h, conjTranspose_mul, mul_assoc, charpoly_mul_comm Uᴴ, mul_assoc, mul_assoc, hu, mul_one]
  have hr := (posSemidef_conjTranspose_mul_self M).isHermitian.roots_charpoly_eq_eigenvalues
  rw [hc, D, charpoly_diagonal, Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) hr.symm
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re, Real.sqrt_sq (hs _)] at hh
    exact hh
  · exact Finset.prod_ne_zero_iff.mpr (fun _ _ => Polynomial.X_sub_C_ne_zero _)

lemma sum_singular_smul (c : ℂ) (M : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (c • M) i) = ∑ i, f (‖c‖ * singular M i) := by
  apply sum_singular_of_gram (V_star M) (fun i => mul_nonneg (norm_nonneg c) (sn M i))
  have hc : star c * c = (↑(‖c‖ ^ 2) : ℂ) := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    rfl
  rw [smul_mul_assoc, conjTranspose_smul, smul_mul_assoc, mul_smul_comm, smul_smul,
    hc, gram]
  ext i j
  by_cases h : i = j <;> simp [D, h, mul_pow]

end Loss

open Loss

lemma nuclear_nonneg (M : Matrix I I ℂ) : 0 ≤ nuclear M :=
  Finset.sum_nonneg fun i _ => sn M i

lemma loss_nonneg (M : Matrix I I ℂ) : 0 ≤ loss M :=
  div_nonneg (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _) (Nat.cast_nonneg _)

lemma nuclear_smul (c : ℂ) (M : Matrix I I ℂ) : nuclear (c • M) = ‖c‖ * nuclear M := by
  simpa only [nuclear, Finset.mul_sum, id_eq] using sum_singular_smul c M id

lemma loss_smul (c : ℂ) (M : Matrix I I ℂ) : loss (c • M) = Real.sqrt ‖c‖ * loss M := by
  unfold loss
  rw [sum_singular_smul c M Real.sqrt, ← mul_div_assoc, Finset.mul_sum]
  simp only [Real.sqrt_mul (norm_nonneg c)]

lemma loss_one [Nonempty I] : loss (1 : Matrix I I ℂ) = 1 := by
  unfold loss
  rw [sum_singular_of_gram (U := 1) (s := fun _ => 1) (by simp)
    (fun _ => zero_le_one) (by simp [D]) Real.sqrt]
  simp [Fintype.card_ne_zero]

lemma loss_le_sqrt_nuclear_div (M : Matrix I I ℂ) :
    loss M ≤ Real.sqrt (nuclear M / Fintype.card I) := by
  cases isEmpty_or_nonempty I with
  | inl h => simp [loss, nuclear]
  | inr h =>
    have hd : (0 : ℝ) < Fintype.card I := by positivity
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => Real.sqrt (singular M i)) (fun _ => (1 : ℝ))
    apply Real.le_sqrt_of_sq_le
    rw [loss, div_pow, sq (Fintype.card I : ℝ), div_le_div_iff₀ (by positivity) hd, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hd.le
    simpa [nuclear, Real.sq_sqrt (sn M _)] using hcs

end
end QuantumCDS
end


-- Quantum/LossPolar.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

lemma product {A B : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (hb : ‖B‖ ≤ 1) : ‖A * B‖ ≤ 1 := by
  calc
    _ ≤ ‖A‖ * ‖B‖ := l2_opNorm_mul A B
    _ ≤ 1 * 1 := mul_le_mul ha hb (norm_nonneg _) zero_le_one
    _ = _ := one_mul _

lemma entry_re {A : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (i j : I) : (A i j).re ≤ 1 := by
  have hb := (PiLp.norm_apply_le _ i).trans (l2_opNorm_mulVec A (EuclideanSpace.single j 1))
  have hc : ‖A i j‖ ≤ ‖A‖ := by
    simpa [EuclideanSpace.single, mulVec_single_one, col] using hb
  exact (Complex.re_le_norm _).trans (hc.trans ha)

lemma D_norm {s : I → ℝ} (h : ∀ i, |s i| ≤ 1) : ‖D s‖ ≤ 1 := by
  rw [D, l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
  simpa [Real.norm_eq_abs] using h

lemma norm_of_gram {A : Matrix I I ℂ} (h : ‖Aᴴ * A‖ ≤ 1) : ‖A‖ ≤ 1 := by
  rw [l2_opNorm_conjTranspose_mul_self] at h
  nlinarith

lemma V_norm (M : Matrix I I ℂ) : ‖V M‖ ≤ 1 := by
  apply norm_of_gram
  rw [star_V]
  simpa [D] using (D_norm (s := fun _ : I => 1) (by simp))

lemma vanishes (M : Matrix I I ℂ) (s : I → ℝ) (h : ∀ i, singular M i * s i = 0) :
    M * V M * D s = 0 := by
  apply conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_mul, D_star, ← mul_assoc, mul_assoc (D s), gram, D_mul, D_mul]
  have hz : (fun i => (s i * singular M i ^ 2) * s i) = (fun _ => (0 : ℝ)) := by
    funext i
    rw [sq, mul_assoc, mul_assoc, h, mul_zero, mul_zero]
  rw [hz]
  simp [D]

def U (M : Matrix I I ℂ) : Matrix I I ℂ :=
  M * V M * D (fun i => (singular M i)⁻¹)

lemma star_U_M (M : Matrix I I ℂ) : (U M)ᴴ * (M * V M) = D (singular M) := by
  rw [U, conjTranspose_mul, D_star, mul_assoc, gram, D_mul]
  congr 1
  funext i
  by_cases h : singular M i = 0
  · simp [h]
  · rw [sq, ← mul_assoc, inv_mul_cancel₀ h, one_mul]

lemma U_norm (M : Matrix I I ℂ) : ‖U M‖ ≤ 1 := by
  apply norm_of_gram
  conv_lhs => arg 1; rhs; unfold U
  rw [← mul_assoc, star_U_M, D_mul]
  apply D_norm
  intro i
  by_cases h : singular M i = 0
  · simp [h]
  · simp [mul_inv_cancel₀ h]

lemma U_mul (M : Matrix I I ℂ) : U M * D (singular M) = M * V M := by
  rw [U, mul_assoc, D_mul]
  apply sub_eq_zero.mp
  conv_lhs => rhs; rw [← mul_one (M * V M)]
  rw [← mul_sub]
  have hD : D (fun i => (singular M i)⁻¹ * singular M i) - 1 =
      D (fun i => (singular M i)⁻¹ * singular M i - 1) := by
    conv_lhs => rhs; rw [← diagonal_one]
    simp only [D, diagonal_sub, Complex.ofReal_sub, Complex.ofReal_one]
  rw [hD]
  apply vanishes
  intro i
  by_cases h : singular M i = 0
  · simp [h]
  · simp [inv_mul_cancel₀ h]

def form (M : Matrix I I ℂ) (s : I → ℝ) : Matrix I I ℂ :=
  U M * D s * (V M)ᴴ

lemma reconstruct (M : Matrix I I ℂ) : form M (singular M) = M := by
  rw [form, U_mul, mul_assoc, V_star, mul_one]

lemma trace_D (s : I → ℝ) (A : Matrix I I ℂ) :
    ((D s * A).trace).re = ∑ i, s i * (A i i).re := by
  simp [D, trace, diag, diagonal_mul, Complex.re_sum]

lemma trace_form_le {M W : Matrix I I ℂ} {s : I → ℝ} (hs : ∀ i, 0 ≤ s i)
    (hw : ‖W‖ ≤ 1) : ((W * form M s).trace).re ≤ ∑ i, s i := by
  rw [form, ← mul_assoc, ← mul_assoc, trace_mul_comm _ (V M)ᴴ, ← mul_assoc,
    trace_mul_comm _ (D s), trace_D]
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hs i) ?_
  apply entry_re
  apply product
  · rw [l2_opNorm_conjTranspose]
    exact V_norm M
  · exact product hw (U_norm M)

def polar (M : Matrix I I ℂ) : Matrix I I ℂ := V M * (U M)ᴴ

lemma polar_norm (M : Matrix I I ℂ) : ‖polar M‖ ≤ 1 := by
  apply product (V_norm M)
  rw [l2_opNorm_conjTranspose]
  exact U_norm M

lemma polar_trace (M A : Matrix I I ℂ) :
    ((polar M * M * A).trace).re =
      ∑ i, singular M i * (((V M)ᴴ * A * V M) i i).re := by
  have h : (U M)ᴴ * M = D (singular M) * (V M)ᴴ := by
    rw [← star_U_M, mul_assoc, mul_assoc, V_star, mul_one]
  rw [polar, mul_assoc (V M), h, mul_assoc (V M), trace_mul_comm (V M), mul_assoc,
    mul_assoc, trace_D]
  simp only [mul_assoc]

lemma polar_nuclear (M : Matrix I I ℂ) : ((polar M * M).trace).re = nuclear M := by
  simpa [star_V, nuclear] using polar_trace M 1

end Loss

open Loss

lemma re_trace_mul_le_nuclear {W : Matrix I I ℂ} (hw : ‖W‖ ≤ 1) (M : Matrix I I ℂ) :
    ((W * M).trace).re ≤ nuclear M := by
  simpa only [reconstruct, nuclear] using trace_form_le (M := M) (sn M) hw

lemma nuclear_add_le (A B : Matrix I I ℂ) :
    nuclear (A+B) ≤ nuclear A + nuclear B := by
  have hw := polar_norm (A+B)
  rw [← polar_nuclear (A+B), mul_add, trace_add, Complex.add_re]
  exact add_le_add (re_trace_mul_le_nuclear hw A) (re_trace_mul_le_nuclear hw B)

end
end QuantumCDS
end


-- Quantum/Loss.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder Matrix.Norms.L2Operator

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

namespace Loss

omit [DecidableEq I] in
lemma rank_sum_le (A B : Matrix I I ℂ) : (A+B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

lemma in_basis_norm {A : Matrix I I ℂ} (ha : ‖A‖ ≤ 1) (M : Matrix I I ℂ) :
    ‖(V M)ᴴ * A * V M‖ ≤ 1 := by
  apply product _ (V_norm M)
  apply product _ ha
  rw [l2_opNorm_conjTranspose]
  exact V_norm M

/-- A contraction onto the right kernel, with the complementary trace
equal to the rank. -/
lemma kernel (J : Matrix I I ℂ) :
    ∃ Q : Matrix I I ℂ, ‖Q‖ ≤ 1 ∧ ‖1-Q‖ ≤ 1 ∧ J * Q = 0 ∧
      (1-Q).trace.re = J.rank := by
  let h := posSemidef_conjTranspose_mul_self J
  let p : I → ℝ := fun i => if h.isHermitian.eigenvalues i ≠ 0 then 1 else 0
  let q : I → ℝ := fun i => 1 - p i
  have hp (i : I) : p i = 1 ∨ p i = 0 := by unfold p; split <;> simp
  have hn {s : I → ℝ} (hs : ∀ i, |s i| ≤ 1) : ‖V J * D s * (V J)ᴴ‖ ≤ 1 := by
    apply product (product (V_norm J) (D_norm hs))
    rw [l2_opNorm_conjTranspose]
    exact V_norm J
  have hc : 1 - V J * D q * (V J)ᴴ = V J * D p * (V J)ᴴ := by
    apply sub_eq_iff_eq_add.mpr
    rw [← add_mul, ← mul_add, D_add]
    simp [q, D, V_star]
  refine ⟨V J * D q * (V J)ᴴ, hn (fun i => ?_), ?_, ?_, ?_⟩
  · rcases hp i with h | h <;> simp [q, h]
  · rw [hc]
    apply hn
    intro i
    rcases hp i with h | h <;> simp [h]
  · rw [← mul_assoc, ← mul_assoc, vanishes, zero_mul]
    intro i
    by_cases hz : h.isHermitian.eigenvalues i = 0
    · simp [singular, q, p, hz]
    · simp [q, p, hz]
  · rw [hc, trace_mul_cycle, star_V, one_mul, D, trace_diagonal, Complex.re_sum,
      ← rank_conjTranspose_mul_self J, h.isHermitian.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
    simp only [Complex.ofReal_re, p, Finset.sum_boole]

def cap (M : Matrix I I ℂ) (t : ℝ) : ℝ := ∑ i, min (singular M i) t

private lemma weighted_min (s t q : ℝ) (hq : q ≤ 1) (hc : 1 - q ≤ 1) :
    min s t ≤ t * (1 - q) + s * q := by
  have hq0 : 0 ≤ q := by linarith
  calc
    _ = min s t * (1 - q) + min s t * q := by ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_right _ _) (sub_nonneg.mpr hq))
      (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0)

lemma cap_le (J R : Matrix I I ℂ) (t : ℝ) :
    cap (J+R) t ≤ t * J.rank + nuclear R := by
  obtain ⟨Q,hq,hc,hj,ht⟩ := kernel J
  let M := J + R
  let q := (V M)ᴴ * Q * V M
  let p := (V M)ᴴ * (1-Q) * V M
  have hp : p = 1 - q := by
    unfold p q
    rw [mul_sub, mul_one, sub_mul, star_V]
  have htrace : (∑ i, (p i i).re) = (J.rank : ℝ) := by
    have H : p.trace = (1-Q).trace := by
      rw [show p = _ from rfl, trace_mul_cycle, V_star, one_mul]
    rw [← ht, ← H]
    simp [trace, Complex.re_sum]
  have htest : (∑ i, singular M i * (q i i).re) ≤ nuclear R := by
    change (∑ i, singular M i * (((V M)ᴴ * Q * V M) i i).re) ≤ _
    rw [← polar_trace, mul_assoc, show M * Q = R * Q by rw [show M = J+R from rfl,
      add_mul, hj, zero_add], ← mul_assoc, trace_mul_cycle]
    exact re_trace_mul_le_nuclear (product hq (polar_norm M)) R
  calc
    cap M t ≤ ∑ i, (t * (p i i).re + singular M i * (q i i).re) := by
      apply Finset.sum_le_sum
      intro i _
      have hqi : (q i i).re ≤ 1 := entry_re (in_basis_norm hq M) i i
      have hpi : (p i i).re ≤ 1 := entry_re (in_basis_norm hc M) i i
      rw [hp, Matrix.sub_apply, one_apply_eq, Complex.sub_re, Complex.one_re] at hpi ⊢
      exact weighted_min _ _ _ hqi hpi
    _ ≤ _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, htrace]
      exact add_le_add le_rfl htest

lemma form_rank (M : Matrix I I ℂ) (s : I → ℝ) :
    (form M s).rank ≤ (Finset.univ.filter (fun i => s i ≠ 0)).card := by
  unfold form
  refine (rank_mul_le_left _ _).trans ((rank_mul_le_right _ _).trans ?_)
  rw [D, rank_diagonal, Fintype.card_subtype]
  simp

/-- Keeping the large singular values in the rank term attains the bound. -/
lemma split_at (M : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    ∃ J R : Matrix I I ℂ, M = J + R ∧ t * J.rank + nuclear R ≤ cap M t := by
  let high := fun i => if t < singular M i then singular M i else 0
  let low := fun i => if t < singular M i then 0 else singular M i
  refine ⟨form M high, form M low, ?_, ?_⟩
  · have hs : (fun i => high i + low i) = singular M := by
      funext i
      unfold high low
      split <;> simp
    rw [form, form, ← add_mul, ← mul_add, D_add, hs]
    exact (reconstruct M).symm
  · have hr : nuclear (form M low) ≤ ∑ i, low i := by
      rw [← polar_nuclear]
      apply trace_form_le _ (polar_norm _)
      intro i
      unfold low
      split
      · exact le_rfl
      · exact sn M i
    refine (add_le_add (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (form_rank M high)) ht)
      hr).trans ?_
    rw [← Finset.sum_boole, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    by_cases ha : t < singular M i
    · simp [high, low, ha, min_eq_right ha.le, (ht.trans_lt ha).ne']
    · simp [high, low, ha, min_eq_left (le_of_not_gt ha)]

lemma cap_add_le (A B : Matrix I I ℂ) {t : ℝ} (ht : 0 ≤ t) :
    cap (A+B) t ≤ cap A t + cap B t := by
  obtain ⟨J,R,ha,ha'⟩ := split_at A ht
  obtain ⟨K,S,hb,hb'⟩ := split_at B ht
  have hc : A + B = J + K + (R + S) := by rw [ha,hb]; abel
  rw [hc]
  refine (cap_le _ _ _).trans ?_
  have h := mul_le_mul_of_nonneg_left (Nat.cast_le (α := ℝ) |>.mpr (rank_sum_le J K)) ht
  rw [Nat.cast_add] at h
  linarith only [h, nuclear_add_le R S, ha', hb']

end Loss

/-- Rotfel'd subadditivity at exponent one half. -/
lemma loss_add_le (A B : Matrix I I ℂ) : loss (A+B) ≤ loss A + loss B := by
  unfold loss
  rw [← add_div]
  exact div_le_div_of_nonneg_right (Loss.sqrt_sums _ _ _ (Loss.sn (A+B)) (Loss.sn A) (Loss.sn B)
    (fun _ ht => Loss.cap_add_le A B ht)) (Nat.cast_nonneg _)

end
end QuantumCDS
end


-- Quantum/LossTensor.lean

section

namespace QuantumCDS

open Matrix

open scoped ComplexOrder Kronecker

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]

namespace Loss

lemma sums_of_charpoly {A : Matrix I I ℂ} {B : Matrix J J ℂ}
    (h : (Aᴴ * A).charpoly = (Bᴴ * B).charpoly) (f : ℝ → ℝ) :
    ∑ i, f (singular A i) = ∑ j, f (singular B j) := by
  have he := congrArg Polynomial.roots h
  rw [(posSemidef_conjTranspose_mul_self A).isHermitian.roots_charpoly_eq_eigenvalues,
    (posSemidef_conjTranspose_mul_self B).isHermitian.roots_charpoly_eq_eigenvalues] at he
  have hh := congrArg (fun m : Multiset ℂ =>
      (m.map (fun x => f (Real.sqrt x.re))).sum) he
  simp only [Multiset.map_map, Function.comp_def] at hh
  exact hh

lemma sums_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (A ⊗ₖ B) i) = ∑ i, ∑ j, f (singular A i * singular B j) := by
  let s := fun i : I × J => singular A i.1 * singular B i.2
  rw [← Fintype.sum_prod_type' (fun i j => f (singular A i * singular B j))]
  apply sum_singular_of_gram (U := V A ⊗ₖ V B) (s := s) _ (fun i => mul_nonneg (sn _ _) (sn _ _))
  · rw [← mul_kronecker_mul, conjTranspose_kronecker, ← mul_kronecker_mul, gram, gram]
    simp [D, diagonal_kronecker_diagonal, s, mul_pow]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul, V_star, V_star, one_kronecker_one]

lemma sums_blockDiagonal (A : J → Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ p, f (singular (blockDiagonal A) p) = ∑ j, ∑ i, f (singular (A j) i) := by
  let s := fun p : I × J => singular (A p.2) p.1
  rw [Finset.sum_comm (f := fun j i => f (singular (A j) i)),
    ← Fintype.sum_prod_type' (fun i j => f (singular (A j) i))]
  apply sum_singular_of_gram (U := blockDiagonal (fun j => V (A j))) (s := s) _ (fun p => sn _ _)
  · rw [← blockDiagonal_mul, blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [gram, D]
    exact blockDiagonal_diagonal (fun j i => (↑(singular (A j) i ^ 2) : ℂ))
  · rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [V_star]
    exact blockDiagonal_one

lemma sums_reindex (e : I ≃ J) (A : Matrix I I ℂ) (f : ℝ → ℝ) :
    ∑ i, f (singular (reindex e e A) i) = ∑ j, f (singular A j) := by
  apply sums_of_charpoly
  rw [conjTranspose_reindex]
  exact (congrArg Matrix.charpoly (submatrix_mul_equiv Aᴴ A e.symm e.symm e.symm)).trans
    (charpoly_reindex e (Aᴴ * A))

end Loss

open Loss

lemma nuclear_kronecker (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    nuclear (A ⊗ₖ B) = nuclear A * nuclear B := by
  simpa only [nuclear, id_eq, ← Finset.mul_sum, ← Finset.sum_mul] using sums_kronecker A B id

lemma nuclear_blockDiagonal (A : J → Matrix I I ℂ) :
    nuclear (blockDiagonal A) = ∑ j, nuclear (A j) :=
  sums_blockDiagonal A id

lemma loss_blockDiagonal (A : J → Matrix I I ℂ) :
    loss (blockDiagonal A) = (∑ j, loss (A j)) / Fintype.card J := by
  unfold loss
  rw [sums_blockDiagonal A Real.sqrt, Fintype.card_prod, Nat.cast_mul, ← Finset.sum_div, div_div]

lemma nuclear_reindex (e : I ≃ J) (A : Matrix I I ℂ) :
    nuclear (reindex e e A) = nuclear A :=
  sums_reindex e A id

lemma loss_reindex (e : I ≃ J) (A : Matrix I I ℂ) :
    loss (reindex e e A) = loss A := by
  rw [loss, sums_reindex, ← Fintype.card_congr e, loss]

lemma singular_unitary {U V : Matrix I I ℂ} (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (A : Matrix I I ℂ) : singular (U * A * V) = singular A := by
  have he : ((U * A * V)ᴴ * (U * A * V)).charpoly = (Aᴴ * A).charpoly := by
    rw [conjTranspose_mul, conjTranspose_mul, mul_assoc, charpoly_mul_comm Vᴴ]
    simp only [mul_assoc, hv, mul_one]
    rw [← mul_assoc Uᴴ, hu, one_mul]
  have h := ((posSemidef_conjTranspose_mul_self _).isHermitian.eigenvalues_eq_eigenvalues_iff
    (posSemidef_conjTranspose_mul_self _).isHermitian).mpr he
  funext i
  exact congrArg Real.sqrt (congrFun h i)

lemma nuclear_unitary {U V : Matrix I I ℂ} (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (A : Matrix I I ℂ) : nuclear (U * A * V) = nuclear A := by
  rw [nuclear, singular_unitary hu hv, nuclear]

lemma loss_unitary {U V : Matrix I I ℂ} (hu : Uᴴ * U = 1) (hv : V * Vᴴ = 1)
    (A : Matrix I I ℂ) : loss (U * A * V) = loss A := by
  rw [loss, singular_unitary hu hv, loss]

end
end QuantumCDS
end


-- Quantum/Estimate.lean

section

namespace QuantumCDS

open Matrix

open scoped Kronecker

noncomputable section

namespace Estimate

structure Family (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (m : ℕ) where
  a : (j : Fin m) → Fin (2 ^ j.val) → Matrix A A ℂ
  b : (j : Fin m) → Fin (2 ^ j.val) → Matrix B B ℂ
  ha : ∀ j k, (a j k)ᴴ * a j k = 1
  hb : ∀ j k, (b j k)ᴴ * b j k = 1

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {m : ℕ}

def Z (W : Family A B m) (T : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  (m : ℂ) • 1 - ∑ j : Fin m, ((2:ℂ)^j.val)⁻¹ • ∑ k,
    (W.a j k ⊗ₖ W.b j k) * T * (W.a j k ⊗ₖ W.b j k)ᴴ

def error (W : Family A B m) (P : Matrix (A × B) (A × B) ℂ) : Matrix (A × B) (A × B) ℂ :=
  Z W ((Fintype.card (A × B) : ℂ) • P) - (deficit P : ℂ) • 1

end Estimate

def Estimator : Prop :=
  ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Nonempty A] [Nonempty B] (m : ℕ), 1 ≤ m →
    ∃ (N : ℕ) (_ : 0 < N) (W : Fin N → Estimate.Family A B m),
      ∀ P : Matrix (A × B) (A × B) ℂ, density P → boundedSpectrum P m →
      (∑ w, loss (Estimate.error (W w) P)) / N ≤ 6 ∧
        ∀ w, loss (Estimate.error (W w) P) ≤ Real.sqrt (3 * m)

end
end QuantumCDS
end


-- Quantum/EstimateDyadic.lean

section

namespace QuantumCDS.Estimate

open Finset

noncomputable section

def low (x : ℝ) (j : ℕ) := if x ≤ 2 ^ j then x else 0

def high (x : ℝ) (j : ℕ) := if x ≤ 2 ^ j then 0 else x

lemma low_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ low x j := by
  unfold low
  split <;> simp [hx]

lemma high_nonneg {x : ℝ} (hx : 0 ≤ x) (j : ℕ) : 0 ≤ high x j := by
  unfold high
  split <;> simp [hx]

lemma low_add_high (x : ℝ) (j : ℕ) : low x j + high x j = x := by
  unfold low high
  split <;> simp

lemma entropy_lower {x : ℝ} (hx : 0 ≤ x) : x - 1 ≤ x * Real.log x := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr h)
  rw [Real.log_inv] at hl
  have hh := mul_le_mul_of_nonneg_left hl hx
  rw [mul_sub, mul_inv_cancel₀ h.ne'] at hh
  linarith

private lemma entropy_floor {x : ℝ} (hx : 0 ≤ x) : -(3/4) ≤ x * Real.logb 2 x := by
  have hl := entropy_lower (Real.sqrt_nonneg x)
  rw [Real.log_sqrt hx] at hl
  have hs := mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg x)
  rw [mul_sub, ← mul_assoc, Real.mul_self_sqrt hx] at hs
  rw [Real.logb, ← mul_div_assoc, le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))]
  nlinarith [Real.log_two_gt_d9, Real.sq_sqrt hx, sq_nonneg (Real.sqrt x - 1/2)]

private lemma log_pow_two (m : ℕ) : Real.logb 2 ((2:ℝ)^m) = m := by
  rw [Real.logb_pow, Real.logb, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne', mul_one]

lemma entropy_upper {x : ℝ} {m : ℕ} (hx : 0 ≤ x) (hm : x ≤ 2 ^ m) :
    x * Real.logb 2 x ≤ x * m := by
  rcases hx.eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left
    ((Real.logb_le_logb_of_le (by norm_num) h hm).trans_eq (log_pow_two m)) hx

private lemma pow_le {j m : ℕ} (hj : j ∈ range (m+1)) : (2:ℝ)^j ≤ 2^m :=
  pow_le_pow_right₀ (by norm_num) (Nat.le_of_lt_succ (mem_range.mp hj))

lemma rounded {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : x ≤ 2 ^ m) :
    x * Real.logb 2 x ≤ ∑ j ∈ range m, high x j ∧
    ∑ j ∈ range m, high x j ≤ x * Real.logb 2 x + x + 3/4 := by
  induction m with
  | zero =>
    have hu := entropy_upper hx hm
    simp only [Nat.cast_zero, mul_zero] at hu
    rw [sum_range_zero]
    exact ⟨hu, by linarith [entropy_floor hx]⟩
  | succ m ih =>
    by_cases h : x ≤ 2 ^ m
    · simpa [sum_range_succ, high, h] using ih h
    · have he : ∑ j ∈ range (m+1), high x j = x * (m+1 : ℕ) := by
        calc
          _ = ∑ _j ∈ range (m+1), x := by
            refine sum_congr rfl fun j hj => ?_
            exact if_neg (fun h' => h (h'.trans (pow_le hj)))
          _ = _ := by simp [mul_comm]
      rw [he]
      refine ⟨entropy_upper hx hm, ?_⟩
      have hl := Real.logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (by positivity) (le_of_not_ge h)
      rw [log_pow_two] at hl
      push_cast
      linarith [mul_le_mul_of_nonneg_left hl hx]

private lemma partial_low {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : x ≤ 2 ^ m) :
    (∑ j ∈ range m, low x j ^ 2 / 2 ^ j) + 2 * x^2 / 2^m ≤ 2*x := by
  induction m with
  | zero =>
    simp only [sum_range_zero, zero_add, pow_zero, div_one] at *
    nlinarith
  | succ m ih =>
    by_cases h : x ≤ 2^m
    · rw [sum_range_succ, show low x m = x from if_pos h, pow_succ (2:ℝ) m]
      have he : 2 * x ^ 2 / (2 ^ m * 2) = x ^ 2 / (2^m : ℝ) := by ring
      rw [he]
      rw [add_assoc, ← two_mul, ← mul_div_assoc]
      exact ih h
    · have he : ∑ j ∈ range (m+1), low x j ^ 2 / 2 ^ j = 0 := by
        apply sum_eq_zero
        intro j hj
        have h' : ¬ x ≤ 2 ^ j := fun hj' => h (hj'.trans (pow_le hj))
        simp [low, h']
      rw [he, zero_add, div_le_iff₀ (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left hm hx]

lemma low_bound {x : ℝ} (hx : 0 ≤ x) {m : ℕ} (hm : x ≤ 2 ^ m) :
    (∑ j : Fin m, low x j.val ^ 2 / 2 ^ j.val) ≤ 2*x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => low x j ^ 2 / 2 ^ j)]
  exact (le_add_of_nonneg_right (by positivity)).trans (partial_low hx hm)

private lemma geometric (m : ℕ) :
    ∑ j ∈ range (m+1), Real.sqrt (2^j) ≤ 24/7 * Real.sqrt (2^m) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ _ (m+1), pow_succ, Real.sqrt_mul (by positivity)]
    have hs : (24/17:ℝ) ≤ Real.sqrt 2 := Real.le_sqrt_of_sq_le (by norm_num)
    linarith [mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg (2 ^ m))]

lemma high_bound {x : ℝ} (hx : 0 ≤ x) (m : ℕ) :
    ∑ j : Fin m, Real.sqrt (2^j.val) * Real.sqrt (high x j.val) ≤ 24/7 * x := by
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.sqrt (2^j) * Real.sqrt (high x j))]
  induction m with
  | zero => simp; positivity
  | succ m ih =>
    by_cases h : x ≤ 2^m
    · simpa [sum_range_succ, high, h] using ih
    · calc
        _ = (∑ j ∈ range (m+1), Real.sqrt (2^j)) * Real.sqrt x := by
          rw [sum_mul]
          refine sum_congr rfl fun j hj => ?_
          have h' : ¬ x ≤ 2 ^ j := fun hj' => h (hj'.trans (pow_le hj))
          simp [high, h']
        _ ≤ 24/7 * Real.sqrt x * Real.sqrt x :=
          mul_le_mul_of_nonneg_right ((geometric m).trans
            (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_of_not_ge h)) (by norm_num)))
            (Real.sqrt_nonneg _)
        _ = _ := by rw [mul_assoc, Real.mul_self_sqrt hx]

end
end Estimate
end QuantumCDS
end


-- Quantum/Spectrum.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped ComplexOrder

variable {L R : Type} [Fintype L] [Fintype R]

variable {I : Type} [Fintype I] [DecidableEq I] {ρ : Matrix I I ℂ}

theorem spectrum_sum (hp : ρ.PosSemidef) (ht : ρ.trace = 1) :
    ∑ i, hp.isHermitian.eigenvalues i = 1 := by
  rw [hp.isHermitian.trace_eq_sum_eigenvalues] at ht
  apply Complex.ofReal_inj.mp
  rw [Complex.ofReal_one, Complex.ofReal_sum]
  exact ht

theorem entropy_eq (hp : ρ.PosSemidef) :
    entropy ρ = ∑ i, hp.isHermitian.eigenvalues i *
      (-Real.logb 2 (hp.isHermitian.eigenvalues i)) := by
  rw [entropy, dif_pos hp.isHermitian]
  simp only [mul_neg]

end QuantumCDS
end


-- Quantum/Deficit.lean

section

namespace QuantumCDS

noncomputable section

open Real Matrix Finset

open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ} {b : ℝ}

omit [DecidableEq I] in
lemma density.nonempty (hm : density M) : Nonempty I := by
  by_contra! h
  have ht := hm.2
  simp [Matrix.trace] at ht

lemma boundedSpectrum.eigen (hp : M.PosSemidef) (hs : boundedSpectrum M b) (i : I) :
    (Fintype.card I : ℝ) * hp.isHermitian.eigenvalues i ≤ 2^b := by
  let U : Matrix I I ℂ := hp.isHermitian.eigenvectorUnitary
  have he := hp.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  rw [Unitary.conjStarAlgAut_apply, Unitary.coe_star, star_star, star_eq_conjTranspose] at he
  have he' : Uᴴ * M * U = diagonal (RCLike.ofReal ∘ hp.isHermitian.eigenvalues) := he
  have hU : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hx := (hs.conjTranspose_mul_mul_same U).diag_nonneg (i := i)
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, hU, he'] at hx
  simpa [sub_nonneg, Complex.le_def] using hx

lemma density.deficit_eq (hm : density M) :
    deficit M = ∑ i, hm.1.isHermitian.eigenvalues i *
      logb 2 ((Fintype.card I : ℝ) * hm.1.isHermitian.eigenvalues i) := by
  have := hm.nonempty
  have hx : (Fintype.card I : ℝ) ≠ 0 := by positivity
  unfold deficit
  rw [entropy_eq hm.1, ← one_mul (logb _ _), ← spectrum_sum hm.1 hm.2,
    sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by
    by_cases h : hm.1.isHermitian.eigenvalues i = 0
    · simp [h]
    · rw [Real.logb_mul hx h]
      ring

lemma density.deficit_le (hm : density M) (hs : boundedSpectrum M b) : deficit M ≤ b := by
  have := hm.nonempty
  rw [hm.deficit_eq]
  calc
    _ ≤ ∑ i, hm.1.isHermitian.eigenvalues i * b := by
      apply sum_le_sum
      intro i _
      rcases (hm.1.eigenvalues_nonneg i).eq_or_lt with he|hl
      · simp [← he]
      refine mul_le_mul_of_nonneg_left ?_ hl.le
      exact (logb_le_logb_of_le (by norm_num : (1:ℝ) < 2)
        (by positivity) (hs.eigen hm.1 i)).trans_eq (logb_rpow (by norm_num) (by norm_num))
    _ = b := by rw [← sum_mul, spectrum_sum hm.1 hm.2, one_mul]

lemma density.deficit_nonneg (hm : density M) : 0 ≤ deficit M := by
  have := hm.nonempty
  have hd : 0 < (Fintype.card I : ℝ) := by positivity
  have hl : 0 < log 2 := log_pos (by norm_num)
  rw [hm.deficit_eq]
  apply nonneg_of_mul_nonneg_left _ hl
  rw [sum_mul]
  calc
    (0:ℝ) = ∑ i, (hm.1.isHermitian.eigenvalues i - (Fintype.card I : ℝ)⁻¹) := by
      rw [sum_sub_distrib, spectrum_sum hm.1 hm.2, sum_const, card_univ, nsmul_eq_mul,
        mul_inv_cancel₀ hd.ne', sub_self]
    _ ≤ _ := by
      refine sum_le_sum fun i _ => ?_
      let p := hm.1.isHermitian.eigenvalues i
      change p - _ ≤ p * logb 2 (_ * p) * log 2
      have hp : 0 ≤ p := hm.1.eigenvalues_nonneg i
      rcases hp.eq_or_lt with he|h
      · rw [← he]; simp
      have ht := Real.log_le_sub_one_of_pos
        (by positivity : 0 < ((Fintype.card I : ℝ) * p)⁻¹)
      rw [log_inv] at ht
      have ha := mul_le_mul_of_nonneg_left ht hp
      rw [mul_sub, mul_inv, mul_left_comm, mul_inv_cancel₀ h.ne', mul_one] at ha
      rw [logb, mul_assoc, div_mul_cancel₀ _ hl.ne']
      linarith

end
end QuantumCDS
end


-- Quantum/ProjectionNuclear.lean

section

namespace QuantumCDS

open Finset Matrix

open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {M : Matrix I I ℂ}

theorem singular_sum_sq (M : Matrix I I ℂ) :
    (∑ i, singular M i ^ 2) = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have hp := posSemidef_conjTranspose_mul_self M
  have he (i : I) : singular M i ^ 2 = hp.isHermitian.eigenvalues i :=
    Real.sq_sqrt (hp.eigenvalues_nonneg i)
  apply Complex.ofReal_injective
  simp only [he, Complex.ofReal_sum]
  have ht := hp.isHermitian.trace_eq_sum_eigenvalues
  refine Eq.trans ht.symm ?_
  unfold Matrix.trace
  rw [sum_comm (f := fun i j => ((‖M i j‖ ^ 2 : ℝ) : ℂ))]
  simp only [diag_apply, Matrix.mul_apply, conjTranspose_apply, Complex.star_def,
    ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]

theorem nuclear_sq_le (M : Matrix I I ℂ) :
    nuclear M ^ 2 ≤ (Fintype.card I : ℝ) * ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : I => (1:ℝ)) (singular M)
  simpa only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, singular_sum_sq,
    nuclear] using h

end QuantumCDS
end


-- Quantum/EstimateSpectrum.lean

section

namespace QuantumCDS.Estimate

open Matrix Finset

open scoped ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {m : ℕ}

def sqSize (M : Matrix I I ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖ ^ 2

def scale (P : Matrix I I ℂ) := (Fintype.card I : ℂ) • P

structure Split (m : ℕ) (P : Matrix I I ℂ) where
  small : Fin m → Matrix I I ℂ
  large : Fin m → Matrix I I ℂ
  avg : Fin m → ℝ
  split : ∀ j, small j + large j = scale P
  trace : ∀ j, (small j).trace = (Fintype.card I : ℂ) * (avg j : ℂ)
  low : (∑ j, sqSize (small j) / 2^j.val) ≤ 2 * Fintype.card I
  high : (∑ j, Real.sqrt (2^j.val) * loss (large j)) ≤ 24/7
  round : |(m - ∑ j, avg j) - deficit P| ≤ 7/4

lemma size_unitary {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (M : Matrix I I ℂ) :
    sqSize (U * M * Uᴴ) = sqSize M := by
  rw [sqSize, sqSize, ← singular_sum_sq, ← singular_sum_sq,
    singular_unitary hu (by rw [conjTranspose_conjTranspose, hu])]

def build (U : Matrix I I ℂ) (s : I → ℝ) := U * Loss.D s * Uᴴ

private lemma sums_build {U : Matrix I I ℂ} (hu : Uᴴ * U = 1)
    {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) (f : ℝ → ℝ) :
    (∑ i, f (singular (build U s) i)) = ∑ i, f (s i) := by
  rw [build, singular_unitary hu (by rw [conjTranspose_conjTranspose, hu])]
  apply Loss.sum_singular_of_gram (U := 1) (by simp) hs
  rw [mul_one, Loss.D_star, Loss.D_mul]
  simp [sq]

lemma nuclear_density {P : Matrix I I ℂ} (hp : density P) : nuclear P = 1 := by
  let U : Matrix I I ℂ := hp.1.isHermitian.eigenvectorUnitary
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hb : P = build U hp.1.isHermitian.eigenvalues := hp.1.isHermitian.spectral_theorem
  have h := sums_build hu hp.1.eigenvalues_nonneg id
  rw [← hb] at h
  exact h.trans (spectrum_sum hp.1 hp.2)

private lemma build_trace {U : Matrix I I ℂ} (hu : Uᴴ * U = 1) (s : I → ℝ) :
    (build U s).trace = (↑(∑ i, s i) : ℂ) := by
  rw [build, trace_mul_cycle, hu, one_mul, Loss.D, trace_diagonal, Complex.ofReal_sum]

private lemma size_build {U : Matrix I I ℂ} (hu : Uᴴ * U = 1)
    {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) :
    sqSize (build U s) = ∑ i, s i ^ 2 := by
  rw [sqSize, ← singular_sum_sq]
  exact sums_build hu hs (fun x => x ^ 2)

private lemma loss_build {U : Matrix I I ℂ} (hu : Uᴴ * U = 1)
    {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) :
    loss (build U s) = (∑ i, Real.sqrt (s i)) / Fintype.card I := by
  rw [loss, sums_build hu hs]

omit [DecidableEq I] in
private lemma round_error {s : I → ℝ} (hs : ∀ i, 0 ≤ s i) (hm : ∀ i, s i ≤ 2 ^ m)
    (ht : ∑ i, s i = (Fintype.card I : ℝ)) [Nonempty I] :
    |((m:ℝ) - ∑ j : Fin m, (∑ i, low (s i) j.val) / Fintype.card I) -
      (∑ i, s i * Real.logb 2 (s i)) / Fintype.card I| ≤ 7/4 := by
  have hd : (0:ℝ) < Fintype.card I := by positivity
  have he (j : Fin m) : (∑ i, low (s i) j.val) / Fintype.card I =
      1 - (∑ i, high (s i) j.val) / Fintype.card I := by
    apply eq_sub_of_add_eq
    rw [← add_div, ← sum_add_distrib, div_eq_iff hd.ne', one_mul]
    simpa only [low_add_high] using ht
  simp only [he, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, sub_sub_cancel, ← sum_div]
  rw [sum_comm, ← sub_div, abs_div, abs_of_pos hd, div_le_iff₀ hd]
  have hl (i : I) := rounded (hs i) (hm i)
  have he' (i : I) : ∑ j : Fin m, high (s i) j.val = ∑ j ∈ range m, high (s i) j :=
    Fin.sum_univ_eq_sum_range _ _
  simp only [he']
  rw [abs_of_nonneg (sub_nonneg.mpr (sum_le_sum (fun i _ => (hl i).1)))]
  have hu := sum_le_sum (s := univ) (fun i _ => (hl i).2)
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ht] at hu
  linarith

lemma split_exists {P : Matrix I I ℂ} (hp : density P) (hb : boundedSpectrum P m) :
    Nonempty (Split m P) := by
  have := hp.nonempty
  have hd : (0:ℝ) < Fintype.card I := by positivity
  let U : Matrix I I ℂ := hp.1.isHermitian.eigenvectorUnitary
  let s := fun i => (Fintype.card I : ℝ) * hp.1.isHermitian.eigenvalues i
  have hu : Uᴴ * U = 1 := Unitary.coe_star_mul_self _
  have hs : ∀ i, 0 ≤ s i := fun i => mul_nonneg hd.le (hp.1.eigenvalues_nonneg i)
  have hm : ∀ i, s i ≤ 2 ^ m := fun i => by simpa [s] using hb.eigen hp.1 i
  have ht : ∑ i, s i = (Fintype.card I : ℝ) := by
    rw [show (∑ i, s i) = _ from (mul_sum _ _ _).symm, spectrum_sum hp.1 hp.2, mul_one]
  let l := fun (j : Fin m) i => low (s i) j.val
  let r := fun (j : Fin m) i => high (s i) j.val
  have hl j i : 0 ≤ l j i := low_nonneg (hs i) _
  have hr j i : 0 ≤ r j i := high_nonneg (hs i) _
  refine ⟨⟨fun j => build U (l j), fun j => build U (r j),
    fun j => (∑ i, l j i) / Fintype.card I, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro j
    have he : P = build U hp.1.isHermitian.eigenvalues := hp.1.isHermitian.spectral_theorem
    rw [build, build, ← add_mul, ← mul_add, Loss.D_add, scale, he, build,
      ← smul_mul_assoc, ← mul_smul_comm]
    simp only [l, r, low_add_high, s, Loss.D, ← diagonal_smul,
      Complex.ofReal_mul, Complex.ofReal_natCast]
    rfl
  · intro j
    rw [build_trace hu, Complex.ofReal_div, Complex.ofReal_natCast, mul_div_cancel₀ _ (by positivity)]
  · simp only [size_build hu (hl _), l, sum_div]
    rw [sum_comm]
    simpa only [← mul_sum, ht] using sum_le_sum (s := univ) (fun i _ => low_bound (hs i) (hm i))
  · simp only [loss_build hu (hr _), r, ← mul_div_assoc, mul_sum, ← sum_div]
    rw [div_le_iff₀ hd, sum_comm]
    simpa only [← mul_sum, ht] using sum_le_sum (s := univ) (fun i _ => high_bound (hs i) m)
  · have he : deficit P = (∑ i, s i * Real.logb 2 (s i)) / Fintype.card I := by
      rw [hp.deficit_eq, eq_div_iff hd.ne', mul_comm, mul_sum]
      exact sum_congr rfl fun i _ => (mul_assoc _ _ _).symm
    rw [he]
    exact round_error hs hm ht

end
end Estimate
end QuantumCDS
end


-- Quantum/EstimateBounds.lean

section

namespace QuantumCDS.Estimate

open Matrix Finset

open scoped Kronecker

noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I]

lemma nuclear_sum_le (s : Finset J) (M : J → Matrix I I ℂ) :
    nuclear (∑ j ∈ s, M j) ≤ ∑ j ∈ s, nuclear (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := nuclear_smul 0 (0 : Matrix I I ℂ)
    simpa using h.le
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (nuclear_add_le _ _).trans (add_le_add le_rfl ih)

lemma loss_sum_le (s : Finset J) (M : J → Matrix I I ℂ) :
    loss (∑ j ∈ s, M j) ≤ ∑ j ∈ s, loss (M j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h := loss_smul 0 (0 : Matrix I I ℂ)
    simpa using h.le
  | @insert j s hj ih =>
    rw [sum_insert hj, sum_insert hj]
    exact (loss_add_le _ _).trans (add_le_add le_rfl ih)

lemma nuclear_sub_le (M N : Matrix I I ℂ) : nuclear (M-N) ≤ nuclear M + nuclear N := by
  have hn : nuclear (-N) = nuclear N := by simpa using nuclear_smul (-1) N
  simpa only [sub_eq_add_neg, hn] using nuclear_add_le M (-N)

lemma loss_sub_le (M N : Matrix I I ℂ) : loss (M-N) ≤ loss M + loss N := by
  have hn : loss (-N) = loss N := by simpa using loss_smul (-1) N
  simpa only [sub_eq_add_neg, hn] using loss_add_le M (-N)

lemma nuclear_one : nuclear (1 : Matrix I I ℂ) = Fintype.card I := by
  have h := Loss.sum_singular_of_gram (M := (1 : Matrix I I ℂ)) (U := 1)
    (s := fun _ => 1) (by simp) (fun _ => zero_le_one) (by simp [Loss.D]) id
  simpa [nuclear] using h

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {m : ℕ}

abbrev Mat (A B : Type) := Matrix (A × B) (A × B) ℂ

def mix (W : Family A B m) (j : Fin m) (T : Mat A B) : Mat A B :=
  ((2:ℂ)^j.val)⁻¹ • ∑ k, (W.a j k ⊗ₖ W.b j k) * T * (W.a j k ⊗ₖ W.b j k)ᴴ

private lemma unitary (W : Family A B m) (j : Fin m) (k : Fin (2 ^ j.val)) :
    (W.a j k ⊗ₖ W.b j k)ᴴ * (W.a j k ⊗ₖ W.b j k) = 1 := by
  rw [conjTranspose_kronecker, ← mul_kronecker_mul, W.ha, W.hb, one_kronecker_one]

lemma nuclear_mix (W : Family A B m) (j : Fin m) (T : Mat A B) :
    nuclear (mix W j T) ≤ nuclear T := by
  rw [mix, nuclear_smul]
  apply (mul_le_mul_of_nonneg_left (nuclear_sum_le _ _) (norm_nonneg _)).trans
  have he (k : Fin (2^j.val)) :
      nuclear ((W.a j k ⊗ₖ W.b j k) * T * (W.a j k ⊗ₖ W.b j k)ᴴ) = nuclear T :=
    nuclear_unitary (unitary W j k) (by rw [conjTranspose_conjTranspose, unitary]) T
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    norm_inv, norm_pow, Complex.norm_ofNat, inv_mul_cancel_left₀ (by positivity : (2:ℝ)^j.val ≠ 0)]
  exact le_rfl

lemma loss_mix (W : Family A B m) (j : Fin m) (T : Mat A B) :
    loss (mix W j T) ≤ Real.sqrt (2^j.val) * loss T := by
  rw [mix, loss_smul]
  apply (mul_le_mul_of_nonneg_left (loss_sum_le _ _) (Real.sqrt_nonneg _)).trans
  have he (k : Fin (2^j.val)) :
      loss ((W.a j k ⊗ₖ W.b j k) * T * (W.a j k ⊗ₖ W.b j k)ᴴ) = loss T :=
    loss_unitary (unitary W j k) (by rw [conjTranspose_conjTranspose, unitary]) T
  simp only [he, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat,
    norm_inv, norm_pow, Complex.norm_ofNat, Real.sqrt_inv]
  rw [← mul_assoc, inv_mul_eq_div, Real.div_sqrt]

lemma mix_add (W : Family A B m) (j : Fin m) (T R : Mat A B) :
    mix W j (T+R) = mix W j T + mix W j R := by
  simp [mix, mul_add, add_mul, sum_add_distrib, smul_add]

variable {P : Mat A B}

lemma deterministic (W : Family A B m) (hp : density P) (hb : boundedSpectrum P m) :
    loss (error W P) ≤ Real.sqrt (3 * m) := by
  have := hp.nonempty
  have hd : (0 : ℝ) < Fintype.card (A × B) := by positivity
  have ht : nuclear (scale P) = Fintype.card (A × B) := by
    rw [scale, nuclear_smul, nuclear_density hp]
    simp
  have hs : nuclear (∑ j, mix W j (scale P)) ≤ (m : ℝ) * Fintype.card (A × B) := by
    refine (nuclear_sum_le _ _).trans ?_
    have h := sum_le_sum (s := univ) (fun j _ => (nuclear_mix W j (scale P)).trans_eq ht)
    simpa using h
  have hc : nuclear (error W P) ≤ 3 * m * Fintype.card (A × B) := by
    change nuclear ((m : ℂ) • (1 : Mat A B) - (∑ j, mix W j (scale P)) -
      (deficit P : ℂ) • 1) ≤ _
    refine (nuclear_sub_le _ _).trans ((add_le_add (nuclear_sub_le _ _) le_rfl).trans ?_)
    rw [nuclear_smul, nuclear_smul, nuclear_one, Complex.norm_natCast, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hp.deficit_nonneg]
    linarith only [hs, mul_le_mul_of_nonneg_right (hp.deficit_le hb) hd.le]
  exact (loss_le_sqrt_nuclear_div _).trans (Real.sqrt_le_sqrt ((div_le_iff₀ hd).mpr hc))

def fluctuation (W : Family A B m) (S : Split m P) : Mat A B :=
  ∑ j, (mix W j (S.small j) - (S.avg j : ℂ) • 1)

private lemma decomp (W : Family A B m) (S : Split m P) :
    error W P = (↑(((m:ℝ) - ∑ j, S.avg j) - deficit P) : ℂ) • 1 -
      fluctuation W S - ∑ j, mix W j (S.large j) := by
  have he j : mix W j (scale P) = mix W j (S.small j) + mix W j (S.large j) := by
    rw [← mix_add, S.split]
  change (m : ℂ) • (1 : Mat A B) - (∑ j, mix W j (scale P)) - (deficit P : ℂ) • 1 = _
  simp only [he, sum_add_distrib, fluctuation, sum_sub_distrib, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_sum, sub_smul, sum_smul]
  abel

lemma error_le (W : Family A B m) (S : Split m P) (hp : density P) :
    loss (error W P) ≤ 4/3 + loss (fluctuation W S) + 24/7 := by
  have := hp.nonempty
  rw [decomp W S]
  refine (loss_sub_le _ _).trans (add_le_add ((loss_sub_le _ _).trans
    (add_le_add ?_ le_rfl)) ((loss_sum_le _ _).trans ?_))
  · rw [loss_smul, loss_one, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact (Real.sqrt_le_sqrt S.round).trans (Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩)
  · exact (sum_le_sum (fun j _ => loss_mix W j (S.large j))).trans S.high

end
end Estimate
end QuantumCDS
end


-- Quantum/Rigidity.lean

section

open OAI.NumberTheory.Transcendence.Tensor

namespace QuantumCDS

open Real Matrix QuantumCDS.Geometry Finset

open scoped BigOperators

noncomputable section

namespace Geometry

variable {n t : ℕ}

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

variable [Nonempty A] [Nonempty B]

end Geometry

/-- The uniform version used in the entropy argument. -/
theorem operator_rigidity : OperatorRigidity := by
  obtain ⟨c, δ, hc, hδ, h⟩ := mean_operator_rigidity
  refine ⟨c, δ, hc, hδ, ?_⟩
  intro n r A B _ _ _ _ _ _ M hr hm
  apply h n r A B M hr
  rw [mean_expect]
  exact expect_le univ_nonempty fun z _ => hm z.1 z.2

end
end QuantumCDS
end


-- Quantum/EstimateMoment.lean

section

namespace QuantumCDS.Estimate

open Matrix Finset

open scoped BigOperators ComplexConjugate

noncomputable section

variable {J R : Type} [Fintype J] [DecidableEq J] [Fintype R] [Nonempty R]

omit [Nonempty R] in
private lemma cross (i j : J) (f g : R → ℂ) (hg : 𝔼 r, g r = 0) (h : i ≠ j) :
    (𝔼 w : J → R, f (w i) * g (w j)) = 0 := by
  let G := fun p : R × ({ k // k ≠ j } → R) => f (p.2 ⟨i,h⟩) * g p.1
  rw [Fintype.expect_equiv (Equiv.funSplitAt j R) (fun w => f (w i) * g (w j)) G (fun _ => rfl),
    ← univ_product_univ, expect_product, expect_comm]
  simp [G, ← mul_expect, hg]

private lemma single (i : J) (f : R → ℂ) :
    (𝔼 w : J → R, f (w i)) = 𝔼 r, f r := by
  rw [Fintype.expect_equiv (Equiv.funSplitAt i R) (fun w => f (w i)) (fun p => f p.1) (fun _ => rfl),
    ← univ_product_univ, expect_product]
  simp

private lemma independent (f : J → R → ℂ) (hf : ∀ i, 𝔼 r, f i r = 0) :
    (𝔼 w : J → R, ‖∑ j, f j (w j)‖ ^ 2) = ∑ j, 𝔼 r, ‖f j r‖ ^ 2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, Complex.ofReal_expect, Complex.sq_norm,
    Complex.normSq_eq_conj_mul_self, map_sum]
  simp_rw [sum_mul, mul_sum, expect_sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · exact single i (fun r => conj (f i r) * f i r)
  · intro j _ h
    exact cross i j (fun r => conj (f i r)) (f j) (hf j) (Ne.symm h)
  · simp

lemma variance_le (f : R → ℂ) {a : ℂ} (ha : 𝔼 r, f r = a) :
    (𝔼 r, ‖f r - a‖^2) ≤ 𝔼 r, ‖f r‖^2 := by
  simp only [Complex.sq_norm, Complex.normSq_sub, expect_sub_distrib, expect_add_distrib,
    Fintype.expect_const, ← mul_expect, ← Complex.re_expect, ← expect_mul, ha,
    Complex.mul_conj, Complex.ofReal_re]
  linarith [Complex.normSq_nonneg a]

variable {I : Type} [Fintype I] [DecidableEq I]

omit [DecidableEq I] in
lemma independent_size (f : J → R → Matrix I I ℂ)
    (hf : ∀ j x y, 𝔼 r, f j r x y = 0) :
    (𝔼 w : J → R, sqSize (∑ j, f j (w j))) = ∑ j, 𝔼 r, sqSize (f j r) := by
  unfold sqSize
  simp only [Matrix.sum_apply, expect_sum_comm]
  calc
    _ = ∑ x, ∑ y, ∑ j, 𝔼 r, ‖f j r x y‖^2 := by
      exact sum_congr rfl fun x _ => sum_congr rfl fun y _ =>
        independent (fun j r => f j r x y) (fun j => hf j x y)
    _ = _ := by
      simp_rw [sum_comm (f := fun y j => 𝔼 r, ‖f j r _ y‖ ^ 2)]
      rw [sum_comm]

omit [DecidableEq I] in
lemma size_smul (c : ℂ) (M : Matrix I I ℂ) : sqSize (c • M) = ‖c‖ ^ 2 * sqSize M := by
  simp [sqSize, Matrix.smul_apply, mul_pow, mul_sum]

/-- A tangent upper bound chosen to make the average estimate a rational
calculation once the normalized second moment is at most two. -/
private lemma tangent [Nonempty I] (M : Matrix I I ℂ) :
    loss M ≤ 9/10 + (125/864 / Fintype.card I) * sqSize M := by
  have hd : (0 : ℝ) < Fintype.card I := by positivity
  let v := nuclear M / Fintype.card I
  have hx : loss M ^ 2 ≤ v := by
    refine (pow_le_pow_left₀ (loss_nonneg M) (loss_le_sqrt_nuclear_div M) 2).trans_eq ?_
    exact Real.sq_sqrt (div_nonneg (nuclear_nonneg M) hd.le)
  have hv : v ^ 2 ≤ sqSize M / Fintype.card I := by
    unfold v
    rw [div_pow, sq (Fintype.card I : ℝ), div_le_div_iff₀ (by positivity) hd, ← mul_assoc]
    apply mul_le_mul_of_nonneg_right _ hd.le
    rw [mul_comm]
    exact nuclear_sq_le M
  have hlin : loss M ≤ 9/10 + 125/864 * (sqSize M / Fintype.card I) := by
    linarith only [hx, hv, sq_nonneg (loss M - 6/5), sq_nonneg (v - 36/25)]
  convert hlin using 1
  ring

lemma average_loss [Nonempty I] (M : R → Matrix I I ℂ)
    (h : (𝔼 r, sqSize (M r)) ≤ 2 * Fintype.card I) : (𝔼 r, loss (M r)) ≤ 6/5 := by
  have hd : (0 : ℝ) < Fintype.card I := by positivity
  refine (expect_le_expect (s := univ) (fun r _ => tangent (M r))).trans ?_
  rw [expect_add_distrib, Fintype.expect_const, ← mul_expect]
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left h (by positivity))).trans ?_
  field_simp
  norm_num

end
end Estimate
end QuantumCDS
end


-- Quantum/EstimateTwirl.lean

section

namespace QuantumCDS.Estimate

open Matrix Finset

open scoped Kronecker BigOperators

noncomputable section

abbrev Draw (A : Type) := (A → Bool) × Equiv.Perm A

abbrev Pair (A B : Type) := Draw A × Draw B

variable {A B : Type} [DecidableEq A] [DecidableEq B]

private def sign (b : Bool) : ℂ := if b then -1 else 1

private lemma sign_star (b : Bool) : star (sign b) = sign b := by cases b <;> simp [sign]

private lemma sign_sq (b : Bool) : sign b * sign b = 1 := by cases b <;> simp [sign]

private lemma sign_not (b : Bool) : sign (!b) = -sign b := by cases b <;> simp [sign]

def signed (r : Draw A) : Matrix A A ℂ :=
  fun i j => if r.2 i = j then sign (r.1 i) else 0

def tensor (r : Pair A B) := signed r.1 ⊗ₖ signed r.2

private def perm (r : Pair A B) (i : A × B) : A × B :=
  (r.1.2 i.1, r.2.2 i.2)

private def phase (r : Pair A B) (i : A × B) := sign (r.1.1 i.1) * sign (r.2.1 i.2)

private lemma tensor_entry (r : Pair A B) (i j : A × B) :
    tensor r i j = if perm r i = j then phase r i else 0 := by
  rw [tensor, kroneckerMap_apply]
  by_cases ha : r.1.2 i.1 = j.1 <;> by_cases hb : r.2.2 i.2 = j.2 <;>
    simp [signed, perm, phase, Prod.ext_iff, ha, hb]

variable [Fintype A] [Fintype B]

lemma signed_unitary (r : Draw A) : (signed r)ᴴ * signed r = 1 := by
  rw [mul_eq_one_comm]
  ext i j
  rw [mul_apply, one_apply]
  simp only [signed, conjTranspose_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ↓reduceIte]
  by_cases h : i = j
  · subst j
    simp [sign_star, sign_sq]
  · simp [h, Ne.symm h]

lemma tensor_unitary (r : Pair A B) : (tensor r)ᴴ * tensor r = 1 := by
  rw [tensor, conjTranspose_kronecker, ← mul_kronecker_mul, signed_unitary, signed_unitary,
    one_kronecker_one]

def twirl (r : Pair A B) (M : Matrix (A × B) (A × B) ℂ) := tensor r * M * (tensor r)ᴴ

private lemma twirl_entry (r : Pair A B) (M : Matrix (A × B) (A × B) ℂ) (i j : A × B) :
    twirl r M i j = phase r i * M (perm r i) (perm r j) * phase r j := by
  simp only [twirl, mul_apply, tensor_entry, conjTranspose_apply, ite_mul, zero_mul, sum_ite_eq,
    mem_univ, ↓reduceIte, apply_ite star, star_zero, mul_ite, mul_zero, phase, star_mul, sign_star]
  ring

private def flip (i : A) (s : A → Bool) (x : A) := if i = x then !s x else s x

omit [Fintype A] in
private lemma flip_twice (i : A) (s : A → Bool) : flip i (flip i s) = s := by
  funext x
  by_cases h : i = x <;> simp [flip, h]

private def turn (i : A) : Equiv.Perm (Draw A) :=
  Equiv.prodCongr (⟨flip i, flip i, flip_twice i, flip_twice i⟩ : Equiv.Perm (A → Bool))
    (Equiv.refl _)

private lemma offdiag (M : Matrix (A × B) (A × B) ℂ) {i j : A × B} (h : i ≠ j) :
    (𝔼 r, twirl r M i j) = 0 := by
  have he : (𝔼 r, twirl r M i j) = (𝔼 r, -(twirl r M i j)) := by
    by_cases ha : i.1 = j.1
    · have hb : i.2 ≠ j.2 := fun hb => h (Prod.ext ha hb)
      apply Fintype.expect_equiv (Equiv.prodCongr (Equiv.refl _) (turn i.2))
      intro r
      simp [twirl_entry, phase, perm, turn, flip, hb, sign_not]
    · apply Fintype.expect_equiv (Equiv.prodCongr (turn i.1) (Equiv.refl _))
      intro r
      simp [twirl_entry, phase, perm, turn, flip, ha, sign_not]
  rw [expect_neg_distrib] at he
  apply mul_left_cancel₀ (show (2 : ℂ) ≠ 0 from by norm_num)
  rw [two_mul, mul_zero, ← sub_neg_eq_add, sub_eq_zero.mpr he]

private lemma twirl_diag (r : Pair A B) (M : Matrix (A × B) (A × B) ℂ) (i : A × B) :
    twirl r M i i = M (perm r i) (perm r i) := by
  rw [twirl_entry, mul_right_comm, phase, mul_mul_mul_comm (sign _) (sign _), sign_sq, sign_sq,
    one_mul, one_mul]

private def exchange (i j : A) : Equiv.Perm (Draw A) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.mulRight (Equiv.swap i j))

private lemma diag_eq (M : Matrix (A × B) (A × B) ℂ) (i j : A × B) :
    (𝔼 r, twirl r M i i) = (𝔼 r, twirl r M j j) := by
  apply Fintype.expect_equiv (Equiv.prodCongr (exchange i.1 j.1) (exchange i.2 j.2))
  intro r
  simp [twirl_diag, perm, exchange, Equiv.Perm.mul_apply]

lemma unbiased [Nonempty A] [Nonempty B] (M : Matrix (A × B) (A × B) ℂ)
    {a : ℝ} (ht : M.trace = (Fintype.card (A × B) : ℂ) * (a:ℂ)) (i j : A × B) :
    (𝔼 r, twirl r M i j) = ((a:ℂ) • (1 : Matrix (A × B) (A × B) ℂ)) i j := by
  rw [Matrix.smul_apply, one_apply, smul_eq_mul]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl, mul_one]
    apply mul_left_cancel₀ (show (Fintype.card (A × B) : ℂ) ≠ 0 from by exact_mod_cast Fintype.card_ne_zero)
    calc
      _ = ∑ _k : A × B, 𝔼 r, twirl r M i i := by simp
      _ = ∑ k : A × B, 𝔼 r, twirl r M k k := sum_congr rfl fun k _ => diag_eq M i k
      _ = 𝔼 r, (twirl r M).trace := by simp only [trace, diag_apply, expect_sum_comm]
      _ = M.trace := by
        have htr r : (twirl r M).trace = M.trace := by
          rw [twirl, trace_mul_cycle, tensor_unitary, one_mul]
        simp only [htr, Fintype.expect_const]
      _ = _ := ht
  · rw [if_neg h, mul_zero, offdiag M h]

end
end Estimate
end QuantumCDS
end


-- Quantum/Estimator.lean

section

namespace QuantumCDS

open Matrix Finset

open scoped BigOperators

noncomputable section

namespace Estimate

abbrev Slot (m : ℕ) := Σ j : Fin m, Fin (2 ^ j.val)

variable {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {m : ℕ}

def random (w : Slot m → Pair A B) : Family A B m where
  a j k := signed (w ⟨j,k⟩).1
  b j k := signed (w ⟨j,k⟩).2
  ha _ _ := signed_unitary _
  hb _ _ := signed_unitary _

variable {P : Mat A B}

private def centered (S : Split m P) (j : Fin m) (r : Pair A B) : Mat A B :=
  ((2:ℂ)^j.val)⁻¹ • (twirl r (S.small j) - (S.avg j : ℂ) • 1)

private lemma fluctuation_sum (S : Split m P) (w : Slot m → Pair A B) :
    fluctuation (random w) S = ∑ t : Slot m, centered S t.1 (w t) := by
  rw [Fintype.sum_sigma, fluctuation]
  apply sum_congr rfl
  intro j _
  simp only [centered]
  rw [← Finset.smul_sum, sum_sub_distrib, smul_sub, sum_const, card_univ, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat, inv_smul_smul₀ (pow_ne_zero _ (by norm_num : (2:ℂ) ≠ 0))]
  rfl

variable [Nonempty A] [Nonempty B]

private lemma centered_zero (S : Split m P) (j : Fin m) (x y : A × B) :
    (𝔼 r, centered S j r x y) = 0 := by
  simp only [centered, Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply,
    ← mul_expect, expect_sub_distrib, Fintype.expect_const]
  rw [unbiased (S.small j) (S.trace j)]
  simp

private lemma centered_size (S : Split m P) (j : Fin m) :
    (𝔼 r, sqSize (centered S j r)) ≤ ((2:ℝ)^j.val)⁻¹ ^ 2 * sqSize (S.small j) := by
  simp only [centered, size_smul, norm_inv, norm_pow, Complex.norm_ofNat, ← mul_expect]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have he (r : Pair A B) : sqSize (twirl r (S.small j)) = sqSize (S.small j) :=
    size_unitary (tensor_unitary r) _
  calc
    _ ≤ 𝔼 r, sqSize (twirl r (S.small j)) := by
      simp only [sqSize, Matrix.sub_apply, expect_sum_comm]
      exact sum_le_sum fun x _ => sum_le_sum fun y _ =>
        variance_le (fun r => twirl r (S.small j) x y) (unbiased _ (S.trace j) x y)
    _ = _ := by simp only [he, Fintype.expect_const]

lemma average_fluctuation (S : Split m P) :
    (𝔼 w, loss (fluctuation (random w) S)) ≤ 6/5 := by
  apply average_loss
  simp only [fluctuation_sum]
  rw [independent_size (J := Slot m) (fun t => centered S t.1)
    (fun t => centered_zero S t.1), Fintype.sum_sigma]
  refine (sum_le_sum (fun j _ => ?_)).trans S.low
  refine (sum_le_sum (fun _ _ => centered_size S j)).trans ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  field_simp
  exact le_rfl

lemma average_error (hp : density P) (hb : boundedSpectrum P m) :
    (𝔼 w : Slot m → Pair A B, loss (error (random w) P)) ≤ 6 := by
  obtain ⟨S⟩ := split_exists hp hb
  refine (expect_le_expect (s := univ) (fun w _ => error_le (random w) S hp)).trans ?_
  rw [expect_add_distrib, expect_add_distrib, Fintype.expect_const, Fintype.expect_const]
  linarith only [average_fluctuation S]

end Estimate

open Estimate

theorem estimator_exists : Estimator := by
  intro A B _ _ _ _ _ _ m _
  let Ω := Slot m → Pair A B
  let e := (Fintype.equivFin Ω).symm
  refine ⟨Fintype.card Ω, Fintype.card_pos, fun k => random (e k), ?_⟩
  intro P hp hb
  refine ⟨?_, fun k => deterministic (random (e k)) hp hb⟩
  have he := Fintype.expect_equiv e (fun k => loss (error (random (e k)) P))
    (fun w => loss (error (random w) P)) (fun _ => rfl)
  have h := he.trans_le (average_error hp hb)
  simpa only [Fintype.expect_eq_sum_div_card, Fintype.card_fin] using h

end
end QuantumCDS
end


-- Quantum/Diagonal.lean

section

namespace QuantumCDS

open Matrix Finset Real

open scoped ComplexOrder

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I]

structure Frame (P : Matrix I I ℂ) (p : I → ℝ) : Prop where
  gram : ∃ U : Matrix I I ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ P = U * Loss.D p * Uᴴ
  nn : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

variable {P : Matrix I I ℂ} {p : I → ℝ}

lemma density.frame (h : density P) : Frame P h.1.isHermitian.eigenvalues := by
  refine ⟨⟨h.1.isHermitian.eigenvectorUnitary, Unitary.coe_star_mul_self _,
    Unitary.coe_mul_star_self _,?_⟩, h.1.eigenvalues_nonneg,spectrum_sum h.1 h.2⟩
  have he := h.1.isHermitian.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at he
  exact he

lemma Frame.positive (h : Frame P p) : P.PosSemidef := by
  obtain ⟨U,_,_,rfl⟩ := h.gram
  exact (PosSemidef.diagonal (fun i => by exact_mod_cast h.nn i : ∀ i, (0:ℂ) ≤ (p i : ℂ))
    ).mul_mul_conjTranspose_same U

lemma Frame.density (h : Frame P p) : density P := by
  refine ⟨h.positive,?_⟩
  obtain ⟨U,hU,_,he⟩ := h.gram
  rw [he, trace_mul_comm, ← mul_assoc, hU, one_mul, Loss.D, trace_diagonal,
    ← Complex.ofReal_sum,h.sum, Complex.ofReal_one]

lemma Frame.sums (h : Frame P p) (f : ℝ → ℝ) :
    ∑ i, f (h.positive.isHermitian.eigenvalues i) = ∑ i, f (p i) := by
  obtain ⟨U,hU,_,he⟩ := h.gram
  have hr := h.positive.isHermitian.roots_charpoly_eq_eigenvalues
  have hc : P.charpoly = (Loss.D p).charpoly := by
    rw [he,charpoly_mul_comm,← mul_assoc,hU,one_mul]
  rw [hc, Loss.D,charpoly_diagonal,Polynomial.roots_prod] at hr
  · simp only [Polynomial.roots_X_sub_C,Multiset.bind_singleton] at hr
    have hh := congrArg (fun m : Multiset ℂ => (m.map fun z => f z.re).sum) hr
    simp only [Multiset.map_map] at hh
    exact hh.symm
  · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]

lemma Frame.entropy (h : Frame P p) :
    entropy P = ∑ i, p i * (-logb 2 (p i)) := by
  rw [entropy_eq h.positive]
  exact h.sums (fun a => a * (-logb 2 a))

lemma Frame.deficit (h : Frame P p) :
    deficit P = ∑ i, p i * logb 2 ((Fintype.card I : ℝ)*p i) := by
  rw [h.density.deficit_eq]
  exact h.sums (fun a => a * logb 2 ((Fintype.card I : ℝ)*a))

lemma Frame.bounded (h : Frame P p) {b : ℝ}
    (hb : ∀ i, (Fintype.card I : ℝ) * p i ≤ 2^b) : boundedSpectrum P b := by
  obtain ⟨U,_,hU,he⟩ := h.gram
  have hd : ((↑((2:ℝ)^b) : ℂ) • (1 : Matrix I I ℂ) -
      (Fintype.card I : ℂ) • Loss.D p).PosSemidef := by
    unfold Loss.D
    rw [← diagonal_one, ← diagonal_smul, ← diagonal_smul, diagonal_sub]
    apply PosSemidef.diagonal
    intro i
    simp only [Pi.smul_apply,Pi.zero_apply,smul_eq_mul,mul_one,sub_nonneg]
    exact_mod_cast hb i
  have hx := hd.mul_mul_conjTranspose_same U
  rw [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_one,hU,← he] at hx
  exact hx

variable {J : Type} [Fintype J] [DecidableEq J]

lemma Frame.relabel (h : Frame P p) (e : I ≃ J) :
    Frame (reindex e e P) (p ∘ e.symm) := by
  obtain ⟨U,hu,hv,he⟩ := h.gram
  let R := reindexAlgEquiv ℂ ℂ e
  have hr : R (Loss.D p) = Loss.D (p ∘ e.symm) := by
    ext i j
    by_cases hij : i = j <;> simp [R,Loss.D,reindex_apply,hij]
  refine ⟨⟨R U, ?_, ?_, ?_⟩, fun i => h.nn (e.symm i), (e.symm.sum_comp p).trans h.sum⟩
  · rw [show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..,← map_mul,hu,map_one]
  · rw [show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..,← map_mul,hv,map_one]
  · change R P = _
    rw [he,map_mul,map_mul,hr,show (R U)ᴴ = R Uᴴ from conjTranspose_reindex ..]

lemma density.relabel (h : density P) (e : I ≃ J) : density (reindex e e P) :=
  (h.frame.relabel e).density

lemma density.deficit_relabel (h : density P) (e : I ≃ J) :
    deficit (reindex e e P) = deficit P := by
  rw [deficit,deficit,(h.frame.relabel e).entropy, h.frame.entropy,
    Fintype.card_congr e]
  exact congrArg (_ - ·) (e.symm.sum_comp (fun i => h.1.isHermitian.eigenvalues i *
    (-logb 2 (h.1.isHermitian.eigenvalues i))))

lemma boundedSpectrum.relabel {b : ℝ} (h : boundedSpectrum P b) (hd : density P)
    (e : I ≃ J) : boundedSpectrum (reindex e e P) b := by
  apply (hd.frame.relabel e).bounded
  intro i
  rw [← Fintype.card_congr e]
  exact h.eigen hd.1 (e.symm i)

end
end QuantumCDS
end


-- Quantum/Mixture.lean

section

namespace QuantumCDS

noncomputable section

open Matrix Real Finset

open scoped BigOperators

variable {I K : Type} [Fintype I] [DecidableEq I] [Fintype K] [DecidableEq K]
  [Nonempty K]

def mix (P : K → Matrix I I ℂ) : Matrix (I × K) (I × K) ℂ :=
  (Fintype.card K : ℂ)⁻¹ • blockDiagonal P

lemma mix_frame {P : K → Matrix I I ℂ} {p : K → I → ℝ} (h : ∀ k, Frame (P k) (p k)) :
    Frame (mix P) (fun z => p z.2 z.1 / (Fintype.card K : ℝ)) := by
  choose U hu hv he using fun k => (h k).gram
  refine ⟨⟨blockDiagonal U, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hu]
    exact blockDiagonal_one
  · rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul]
    simp only [hv]
    exact blockDiagonal_one
  · have hd : Loss.D (fun z : I × K => p z.2 z.1 / (Fintype.card K : ℝ)) =
        (Fintype.card K : ℂ)⁻¹ • blockDiagonal (fun k => Loss.D (p k)) := by
      unfold Loss.D
      rw [blockDiagonal_diagonal,← diagonal_smul]
      congr 1
      funext i
      simp [div_eq_mul_inv,mul_comm]
    unfold mix
    rw [hd, Matrix.mul_smul,Matrix.smul_mul, blockDiagonal_conjTranspose,
      ← blockDiagonal_mul, ← blockDiagonal_mul]
    simp_rw [← he]
  · intro i
    exact div_nonneg ((h _).nn _) (by positivity)
  · rw [Fintype.sum_prod_type_right]
    simp only [← sum_div, (h _).sum,sum_const,card_univ,nsmul_eq_mul]
    field_simp

lemma mix_density {P : K → Matrix I I ℂ} (h : ∀ k, density (P k)) :
    density (mix P) := (mix_frame fun k => (h k).frame).density

lemma mix_bound {P : K → Matrix I I ℂ} (h : ∀ k, density (P k))
    {b : ℝ} (hb : ∀ k, boundedSpectrum (P k) b) : boundedSpectrum (mix P) b := by
  apply (mix_frame fun k => (h k).frame).bounded
  rintro ⟨i,k⟩
  rw [Fintype.card_prod,Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ (by positivity)]
  exact (hb k).eigen (h k).1 i

lemma mix_deficit {P : K → Matrix I I ℂ} (h : ∀ k, density (P k)) :
    deficit (mix P) = 𝔼 k, deficit (P k) := by
  rw [(mix_frame fun k => (h k).frame).deficit, Fintype.sum_prod_type_right,
    Fintype.expect_eq_sum_div_card,sum_div]
  refine sum_congr rfl fun k _ => ?_
  rw [(h k).deficit_eq,sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.card_prod,Nat.cast_mul,mul_assoc (Fintype.card I : ℝ),
    mul_div_cancel₀ _ (by positivity),div_mul_eq_mul_div]

omit [Nonempty K] in
lemma mix_nuclear (P R : K → Matrix I I ℂ) :
    nuclear (mix P - mix R) = 𝔼 k, nuclear (P k - R k) := by
  rw [mix,mix,← smul_sub,← blockDiagonal_sub,nuclear_smul,nuclear_blockDiagonal,
    norm_inv,Complex.norm_natCast,Fintype.expect_eq_sum_div_card,inv_mul_eq_div]
  rfl

end
end QuantumCDS
end


-- Quantum/Horizontal.lean

section

namespace QuantumCDS

noncomputable section

open Finset

variable {n r s : ℕ} {A B : Type} {M N : Table n A B}

lemma HasRank.of_factors {I : Type} [Fintype I] (hr : Fintype.card I = r)
    (u : Word n → A → A → I → ℂ) (v : Word n → B → B → I → ℂ)
    (h : ∀ x y i j k l, M x y (i,k) (j,l) = ∑ t, u x i j t * v y k l t) :
    HasRank M r := by
  let e := (Fintype.equivFinOfCardEq hr).symm
  exact ⟨fun x i j t => u x i j (e t), fun y k l t => v y k l (e t),
    fun x y i j k l => (h x y i j k l).trans (e.sum_comp fun t => u x i j t * v y k l t).symm⟩

lemma HasRank.add (h : HasRank M r) (g : HasRank N s) : HasRank (M + N) (r+s) := by
  obtain ⟨u,v,H⟩ := h
  obtain ⟨u',v',G⟩ := g
  apply HasRank.of_factors (I := Fin r ⊕ Fin s) (by simp)
    (fun x i j => Sum.elim (u x i j) (u' x i j))
    (fun y k l => Sum.elim (v y k l) (v' y k l))
  intro x y i j k l
  simp only [Pi.add_apply, Matrix.add_apply, H, G, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

lemma HasRank.localize (h : HasRank M r) (a b : Word n → ℂ) (f g : Word n → Word n) :
    HasRank (fun x y => (a x * b y) • M (f x) (g y)) r := by
  obtain ⟨u,v,H⟩ := h
  refine ⟨fun x i j t => a x * u (f x) i j t, fun y k l t => b y * v (g y) k l t, ?_⟩
  intro x y i j k l
  simp only [Matrix.smul_apply, smul_eq_mul, H, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

lemma HasRank.scale (h : HasRank M r) (a : ℂ) : HasRank (fun x y => a • M x y) r := by
  simpa using h.localize (fun _ => a) (fun _ => 1) id id

lemma HasRank.one [DecidableEq A] [DecidableEq B] :
    HasRank (fun _ _ => 1 : Table n A B) 1 := by
  refine ⟨fun _ i j _ => if i = j then 1 else 0,
    fun _ k l _ => if k = l then 1 else 0, ?_⟩
  intro x y i j k l
  by_cases h : i = j <;> by_cases g : k = l <;> simp [Matrix.one_apply,h,g]

lemma HasRank.choose (h : HasRank M r) (g : HasRank N s) (p q : Word n → Bool)
    (f f' : Word n → Word n) :
    HasRank (fun x y => if p x = q y then M (f x) (f' y) else N (f x) (f' y))
      (r+r+(s+s)) := by
  let a (b : Bool) (x : Word n) : ℂ := if p x = b then 1 else 0
  let d (b : Bool) (y : Word n) : ℂ := if q y = b then 1 else 0
  have H := ((h.localize (a false) (d false) f f').add
    (h.localize (a true) (d true) f f')).add
      ((g.localize (a true) (d false) f f').add (g.localize (a false) (d true) f f'))
  convert H using 1
  funext x y
  cases e : p x <;> cases j : q y <;> simp [e,j,a,d]

end
end QuantumCDS
end


-- Quantum/Reduction.lean

section

namespace QuantumCDS

open Finset

noncomputable section

variable {L R X Y U V : Type} [Fintype L] [Fintype R] [Fintype X] [Fintype Y]
  [Fintype U] [Fintype V] {n : ℕ}

theorem mean_mono {f g : Word n → Word n → ℝ} (h : ∀ x y, f x y ≤ g x y) :
    mean f ≤ mean g :=
  div_le_div_of_nonneg_right (sum_le_sum fun x _ => sum_le_sum fun y _ => h x y)
    (by positivity)

@[simp] theorem mean_const (n : ℕ) (c : ℝ) :
    mean (fun (_ _ : Word n) => c) = c := by
  unfold mean
  simp only [sum_const, card_univ, nsmul_eq_mul, Word, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  rw [div_eq_iff (by positivity), show (4:ℝ) = 2*2 by norm_num, mul_pow]
  ring

end
end QuantumCDS
end


-- Quantum/Dimension.lean

section

namespace QuantumCDS

open Finset Compression

open scoped ComplexOrder

noncomputable section

theorem bias_lipschitz {n : ℕ} {f g : Word n → Word n → ℝ} {t : ℝ}
    (h : ∀ x y, |f x y - g x y| ≤ t) : |bias f - bias g| ≤ t := by
  have cmp (a b : Word n → Word n → ℝ) (hab : ∀ x y, |a x y - b x y| ≤ t) :
      bias a - bias b ≤ t := by
    let d := fun x y => (if ip x y then -a x y else a x y) -
      (if ip x y then -b x y else b x y)
    have he : bias a - bias b = mean d := by
      unfold bias mean d
      rw [← sub_div, ← sum_sub_distrib]
      simp only [sum_sub_distrib]
    rw [he, ← mean_const n t]
    apply mean_mono
    intro x y
    have hh := abs_sub_le_iff.mp (hab x y)
    unfold d
    split <;> linarith only [hh.1, hh.2]
  exact abs_sub_le_iff.mpr ⟨cmp f g h, cmp g f (fun x y => by
    rw [abs_sub_comm]; exact h x y)⟩

end
end QuantumCDS
end


-- Quantum/Analytic.lean

section

namespace QuantumCDS

noncomputable section

open Real Finset Filter

/-- A nonzero Walsh coefficient of the spectrum's entropy deficit. -/
def EntropyBound : Prop :=
  ∀ h c : ℝ, 0 < h → 1 ≤ c → ∃ d : ℝ, 0 < d ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n A B), Prepared M c b →
      h ≤ |bias (fun x y => deficit (M x y))| → d * Real.sqrt n ≤ b

theorem bias_combo {m n : ℕ} (a : Fin m → ℝ) (f : Fin m → Word n → Word n → ℝ) :
    bias (fun x y => ∑ i, a i * f i x y) = ∑ i, a i * bias (f i) := by
  have ha (x y : Word n) :
      (if ip x y then -(∑ i, a i * f i x y) else ∑ i, a i * f i x y) =
      ∑ i, a i * (if ip x y then -f i x y else f i x y) := by
    split <;> simp_all only [mul_neg, sum_neg_distrib]
  unfold bias mean
  simp only [ha, ← mul_div_assoc, mul_sum, ← sum_div]
  congr 1
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]

theorem recovery_of_entropy (hd : DecoderApproximation) (he : EntropyBound) :
    RecoveryBound := by
  intro h c hh hc
  let η := min (h/4) (1/20)
  obtain ⟨C,K,hC,hK,H⟩ := hd η c (by unfold η; positivity)
    ((min_le_right _ _).trans_lt (by norm_num)) hc
  obtain ⟨d,hpos,n₀,h₀⟩ := he (h/(2*K)) C (by positivity) hC
  refine ⟨d,hpos,n₀,?_⟩
  intro n hn b hb A B _ _ _ _ M hm hM
  obtain ⟨m,a,f,ha,hf,hcomp⟩ := H n b hb A B M hm
  have hgood := abs_sub_abs_le_abs_sub (bias (fun x y => best (M x y)))
    (bias (fun x y => ∑ i, a i * f i x y))
  have hl := hgood.trans (bias_lipschitz hcomp)
  rw [bias_combo] at hl
  by_contra ht
  have hs (i : Fin m) : |bias (f i)| ≤ h / (2*K) := by
    apply le_of_not_gt
    intro hi
    obtain ⟨A',B',_,_,_,_,T,hT,hf'⟩ := hf i
    rw [hf'] at hi
    exact ht (h₀ n hn b hb A' B' T hT hi.le)
  have he' : |∑ i, a i * bias (f i)| ≤ h / 2 := by
    calc
      _ ≤ ∑ i, |a i * bias (f i)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |a i| * (h / (2*K)) := sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hs i) (abs_nonneg _)
      _ = (∑ i, |a i|) * (h / (2*K)) := (sum_mul ..).symm
      _ ≤ K * (h / (2*K)) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ = h / 2 := by field_simp
  have hη : η ≤ h/4 := min_le_left _ _
  linarith

end
end QuantumCDS
end


-- Quantum/Blocks.lean

section

namespace QuantumCDS

noncomputable section

open Real Matrix Finset

open scoped BigOperators

variable {n : ℕ} {A B K : Type} [Fintype K] [DecidableEq K]

def stack (M : K → Table n A B) : Table n A (B × K) :=
  fun x y => reindex (Equiv.prodAssoc A B K) (Equiv.prodAssoc A B K)
    (blockDiagonal fun k => M k x y)

lemma rank_stack {M : K → Table n A B} {r : K → ℕ} (h : ∀ k, HasRank (M k) (r k)) :
    HasRank (stack M) (∑ k, r k) := by
  choose u v huv using h
  apply HasRank.of_factors (I := Σ k, Fin (r k)) (by simp)
    (fun x i j a => u a.1 x i j a.2)
    (fun y k l a => if k.2 = a.1 ∧ k.2 = l.2 then v a.1 y k.1 l.1 a.2 else 0)
  rintro x y i j ⟨k,s⟩ ⟨l,t⟩
  change blockDiagonal (fun a => M a x y) ((i,k),s) ((j,l),t) = _
  rw [blockDiagonal_apply',Fintype.sum_sigma]
  by_cases hs : s = t
  · subst t
    rw [if_pos rfl, huv, sum_eq_single s]
    · simp
    · intro a _ ha
      simp [Ne.symm ha]
    · simp
  · simp [hs]

def stackMix (M : K → Table n A B) : Table n A (B × K) :=
  fun x y => (Fintype.card K : ℂ)⁻¹ • stack M x y

lemma stackMix_eq (M : K → Table n A B) (x y : Word n) :
    stackMix M x y = reindex (Equiv.prodAssoc A B K) (Equiv.prodAssoc A B K)
      (mix fun k => M k x y) := rfl

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty K]

lemma stackMix_deficit {M : K → Table n A B} (x y : Word n)
    (h : ∀ k, density (M k x y)) : deficit (stackMix M x y) = 𝔼 k, deficit (M k x y) := by
  rw [stackMix_eq, (mix_density h).deficit_relabel, mix_deficit h]

lemma boundedSpectrum.mono {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ}
    {b d : ℝ} (hs : boundedSpectrum P b) (hd : density P) (h : b ≤ d) :
    boundedSpectrum P d :=
  hd.frame.bounded fun i => (hs.eigen hd.1 i).trans
    (rpow_le_rpow_of_exponent_le (by norm_num) h)

omit [DecidableEq K] in
lemma rank_log_sum {r : K → ℕ} {a : ℝ} (hr : ∀ k, logb 2 (1+(r k:ℝ)) ≤ a) :
    logb 2 (1+(↑(∑ k, r k) : ℝ)) ≤ logb 2 (1+(Fintype.card K:ℝ)) + a := by
  have ht : (1:ℝ) < 2 := by norm_num
  have h : (∑ k, (1+(r k:ℝ))) ≤ (Fintype.card K : ℝ) * 2^a := by
    simpa using sum_le_sum (s := univ) (fun k _ =>
      (logb_le_iff_le_rpow ht (by positivity)).mp (hr k))
  simp only [sum_add_distrib, sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  have hK : 1 ≤ (Fintype.card K : ℝ) := by exact_mod_cast Fintype.card_pos (α := K)
  rw [← logb_rpow (b := 2) (x := a) (by norm_num) (by norm_num),← logb_mul (by positivity) (by positivity)]
  apply logb_le_logb_of_le ht (by positivity)
  rw [Nat.cast_sum]
  linarith [show (0:ℝ) ≤ 2^a by positivity]

lemma prepared_stackMix {c C b : ℝ} (hC : 1 ≤ C) (hb : 1 ≤ b)
    {M : K → Table n A B} (h : ∀ k, Prepared (M k) c b)
    (hs : logb 2 (1 + (Fintype.card K : ℝ)) ≤ C*b) :
    Prepared (stackMix M) (c+C) b := by
  constructor
  · intro x y
    have hd := mix_density (fun k => ((h k).1 x y).1)
    rw [stackMix_eq]
    refine ⟨hd.relabel _, ?_⟩
    exact ((mix_bound (fun k => ((h k).1 x y).1)
      (fun k => ((h k).1 x y).2)).mono hd (by nlinarith : c*b ≤ (c+C)*b)).relabel hd _
  intro ξ hξ hξ'
  choose R r hr hl he using fun k => (h k).2 ξ hξ hξ'
  refine ⟨stackMix R,_,(rank_stack hr).scale _,?_,?_⟩
  · have hg := logb_nonneg (by norm_num : (1:ℝ)<2)
      ((le_div_iff₀ hξ).mpr (by linarith) : 1 ≤ 1/ξ)
    linarith [rank_log_sum hl, mul_nonneg (zero_le_one.trans hC) hg]
  · intro x y
    rw [stackMix_eq,stackMix_eq]
    change nuclear (reindex (Equiv.prodAssoc A B K) (Equiv.prodAssoc A B K)
      (mix (fun k => M k x y) - mix (fun k => R k x y))) ≤ ξ
    rw [nuclear_reindex,mix_nuclear]
    exact (expect_le_expect (g := fun _ => ξ) (fun k _ => he k x y)).trans_eq (Fintype.expect_const _)

end
end QuantumCDS
end


-- Quantum/EstimateRank.lean

section

namespace QuantumCDS

open Real Matrix Finset

open scoped Kronecker

noncomputable section

variable {A B K : Type} {n m r : ℕ}

lemma HasRank.sum {M : K → Table n A B} [Fintype K] {s : K → ℕ}
    (h : ∀ k, HasRank (M k) (s k)) :
    HasRank (fun x y => ∑ k, M k x y) (∑ k, s k) := by
  choose u v huv using h
  apply HasRank.of_factors (I := Σ k, Fin (s k)) (by simp)
    (fun x i j a => u a.1 x i j a.2) (fun y k l a => v a.1 y k l a.2)
  intro x y i j k l
  simp only [Matrix.sum_apply,huv,Fintype.sum_sigma]

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

omit [DecidableEq A] [DecidableEq B] in
lemma HasRank.conj {M : Table n A B} (hr : HasRank M r) (C : Matrix A A ℂ) (D : Matrix B B ℂ) :
    HasRank (fun x y => (C ⊗ₖ D) * M x y * (C ⊗ₖ D)ᴴ) r := by
  obtain ⟨u,v,h⟩ := hr
  let L (x : Word n) (t : Fin r) : Matrix A A ℂ := fun i j => u x i j t
  let R (y : Word n) (t : Fin r) : Matrix B B ℂ := fun k l => v y k l t
  have he (x y) : M x y = ∑ t, L x t ⊗ₖ R y t := by
    ext ⟨i,k⟩ ⟨j,l⟩
    rw [Matrix.sum_apply]
    exact h x y i j k l
  refine ⟨fun x i j t => (C * L x t * Cᴴ) i j,fun y k l t => (D * R y t * Dᴴ) k l,?_⟩
  intro x y i j k l
  dsimp only
  rw [he,Finset.mul_sum,Finset.sum_mul,conjTranspose_kronecker, Matrix.sum_apply]
  refine sum_congr rfl fun t _ => ?_
  rw [← mul_kronecker_mul, ← mul_kronecker_mul]
  rfl

namespace Estimate

def cost (m r : ℕ) := 1 + ∑ j : Fin m, 2^j.val * r

lemma rank_Z {M : Table n A B} (hr : HasRank M r) (W : Family A B m) :
    HasRank (fun x y => Z W (scale (M x y))) (cost m r) := by
  have h := hr.scale (Fintype.card (A × B) : ℂ)
  have hj (j : Fin m) : HasRank (fun x y => mix W j (scale (M x y))) (2^j.val * r) := by
    have hs := HasRank.sum (fun k => h.conj (W.a j k) (W.b j k))
    simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hs
    exact hs.scale _
  have hs := (HasRank.one.scale (m:ℂ)).add ((HasRank.sum hj).scale (-1))
  unfold cost
  convert hs using 1
  funext x y
  simp only [Pi.add_apply,neg_one_smul,sub_eq_add_neg,Z,mix]

lemma log_cost (m r : ℕ) :
    logb 2 (1+(cost m r : ℝ)) ≤ 1 + m + logb 2 (1+(r:ℝ)) := by
  have hg : (∑ j : Fin m, (2:ℝ)^j.val) + 1 = 2^m := by
    rw [Fin.sum_univ_eq_sum_range]
    have := geom_sum_mul (2:ℝ) m
    linarith
  have hx : logb 2 (2 * 2^m * (1+(r:ℝ))) = 1 + m + logb 2 (1+(r:ℝ)) := by
    rw [logb_mul (by positivity) (by positivity),logb_mul (by positivity) (by positivity),
      logb_pow,logb_self_eq_one (by norm_num),mul_one]
  rw [← hx]
  apply logb_le_logb_of_le (by norm_num) (by positivity)
  unfold cost
  push_cast
  rw [← sum_mul]
  nlinarith [show 1 ≤ (2:ℝ)^m from one_le_pow₀ (by norm_num),
    Nat.cast_nonneg (α := ℝ) r, mul_nonneg (show (0:ℝ) ≤ 2^m by positivity)
      (Nat.cast_nonneg (α := ℝ) r)]

end Estimate
end
end QuantumCDS
end


-- Quantum/EstimatePerturb.lean

section

namespace QuantumCDS

open Real Matrix Finset

open scoped BigOperators

noncomputable section

variable {A B K : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {n m : ℕ}

namespace Estimate

lemma nuclear_change (W : Family A B m) (P R : Mat A B) :
    nuclear (Z W P - Z W R) ≤ m * nuclear (R-P) := by
  have he : Z W P - Z W R = ∑ j, mix W j (R-P) := by
    change ((m:ℂ) • 1 - ∑ j, mix W j P) - ((m:ℂ) • 1 - ∑ j, mix W j R) = _
    rw [sub_sub_sub_cancel_left, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have h := mix_add W j (R-P) P
    rw [sub_add_cancel] at h
    exact sub_eq_of_eq_add h
  rw [he]
  refine (nuclear_sum_le _ _).trans ?_
  simpa using sum_le_sum (s := univ) (fun j => fun _ => nuclear_mix W j (R-P))

lemma perturb (W : Family A B m) {P R : Mat A B} (hd : density P)
    (he : nuclear (P-R) ≤ 1/(4*(m:ℝ))) :
    loss (Z W (scale R) - (deficit P : ℂ) • 1) ≤ 1 + loss (error W P) := by
  have := hd.nonempty
  have hD : 0 < (Fintype.card (A × B) : ℝ) := by positivity
  have hl : loss (Z W (scale R) - Z W (scale P)) ≤ 1 := by
    apply (loss_le_sqrt_nuclear_div _).trans
    rw [sqrt_le_iff,div_le_iff₀ hD,one_pow,one_mul]
    refine ⟨zero_le_one,(nuclear_change W _ _).trans ?_⟩
    rw [scale,scale,← smul_sub,nuclear_smul,Complex.norm_natCast, mul_left_comm]
    have hm : (m:ℝ) * nuclear (P-R) ≤ 1 := by
      by_cases h : m = 0
      · simp [h]
      · linarith [(le_div_iff₀ (by positivity : 0 < 4*(m:ℝ))).mp he]
    exact mul_le_of_le_one_right hD.le hm
  rw [← sub_add_sub_cancel _ (Z W (scale P))]
  exact (loss_add_le _ _).trans (add_le_add_left hl _)

end Estimate

variable [Fintype K] [DecidableEq K]

lemma loss_stack (M : K → Table n A B) (x y : Word n) (a : ℂ) :
    loss (stack M x y - a • 1) = 𝔼 k, loss (M k x y - a • 1) := by
  let e := Equiv.prodAssoc A B K
  let T (k : K) := M k x y
  have he : stack M x y - a • 1 =
      reindex e e (blockDiagonal (T - a • (1 : K → Matrix (A × B) (A × B) ℂ))) := by
    rw [blockDiagonal_sub,blockDiagonal_smul,blockDiagonal_one]
    change _ = reindexLinearEquiv ℂ ℂ e e (blockDiagonal T - a • 1)
    rw [map_sub,map_smul,reindexLinearEquiv_one]
    rfl
  rw [he,loss_reindex,loss_blockDiagonal,Fintype.expect_eq_sum_div_card]
  rfl

end
end QuantumCDS
end


-- Quantum/Products.lean

section

namespace QuantumCDS

noncomputable section

open Real Matrix Finset

open scoped Kronecker ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I] {P : Matrix I I ℂ} {p : I → ℝ}

lemma Frame.square (h : Frame P p) :
    Frame (P ⊗ₖ P) (fun z => p z.1 * p z.2) := by
  obtain ⟨U,hu,hv,he⟩ := h.gram
  refine ⟨⟨U ⊗ₖ U, ?_, ?_, ?_⟩,fun i => mul_nonneg (h.nn _) (h.nn _), ?_⟩
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul,hu,one_kronecker_one]
  · rw [conjTranspose_kronecker, ← mul_kronecker_mul,hv,one_kronecker_one]
  · rw [he,mul_kronecker_mul,mul_kronecker_mul,conjTranspose_kronecker]
    simp [Loss.D,diagonal_kronecker_diagonal]
  · rw [Fintype.sum_prod_type]
    simp [← mul_sum,h.sum]

lemma density.deficit_square (h : density P) : deficit (P ⊗ₖ P) = 2*deficit P := by
  have := h.nonempty
  have hd : (Fintype.card I : ℝ) ≠ 0 := by positivity
  have ht (x y : ℝ) :
      x*y * logb 2 ((Fintype.card I : ℝ)*Fintype.card I*(x*y)) =
      x*logb 2 ((Fintype.card I : ℝ)*x)*y + x*(y*logb 2 ((Fintype.card I : ℝ)*y)) := by
    by_cases hx : x = 0
    · simp [hx]
    by_cases hy : y = 0
    · simp [hy]
    rw [mul_mul_mul_comm, logb_mul (mul_ne_zero hd hx) (mul_ne_zero hd hy)]
    ring
  rw [h.frame.square.deficit, h.deficit_eq, Fintype.card_prod,Nat.cast_mul,Fintype.sum_prod_type]
  simp only [ht,sum_add_distrib,← mul_sum, ← sum_mul, spectrum_sum h.1 h.2,one_mul,mul_one,two_mul]

lemma boundedSpectrum.square {b : ℝ} (hs : boundedSpectrum P b) (hd : density P) :
    boundedSpectrum (P ⊗ₖ P) (2*b) := by
  apply hd.frame.square.bounded
  intro i
  rw [Fintype.card_prod,Nat.cast_mul,mul_mul_mul_comm,two_mul,rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul (hs.eigen hd.1 i.1) (hs.eigen hd.1 i.2)
    (mul_nonneg (by positivity) (hd.1.eigenvalues_nonneg _)) (by positivity)

lemma nuclear_neg (M : Matrix I I ℂ) : nuclear (-M) = nuclear M := by
  simpa using nuclear_smul (-1) M

lemma density.square_error (h : density P) {M : Matrix I I ℂ} {ξ : ℝ}
    (hξ : ξ < 1 / 2) (he : nuclear (P-M) ≤ ξ / 4) :
    nuclear (P ⊗ₖ P - M ⊗ₖ M) ≤ ξ := by
  have hp := Estimate.nuclear_density h
  have hl := nuclear_nonneg (P-M)
  have hm : nuclear M ≤ 2 := by
    have hg := nuclear_add_le P (-(P-M))
    rw [← sub_eq_add_neg, sub_sub_cancel, nuclear_neg] at hg
    linarith
  have hid : P ⊗ₖ P - M ⊗ₖ M = (P-M) ⊗ₖ P + M ⊗ₖ (P-M) := by
    ext i j
    simp [kroneckerMap_apply]
    ring
  rw [hid]
  apply (nuclear_add_le _ _).trans
  rw [nuclear_kronecker, nuclear_kronecker, hp]
  nlinarith

end
end QuantumCDS
end


-- Quantum/Square.lean

section

namespace QuantumCDS

open Matrix Real Finset

open scoped Kronecker

noncomputable section

variable {n r : ℕ} {A B : Type}

def squared (M : Table n A B) : Table n (A × A) (B × B) :=
  fun x y => reindex (Equiv.prodProdProdComm A B A B) (Equiv.prodProdProdComm A B A B)
    (M x y ⊗ₖ M x y)

lemma HasRank.square {M : Table n A B} (hr : HasRank M r) :
    HasRank (squared M) (r^2) := by
  obtain ⟨u,v,h⟩ := hr
  apply HasRank.of_factors (I := Fin r × Fin r) (by simp [pow_two])
    (fun x i j a => u x i.1 j.1 a.1 * u x i.2 j.2 a.2)
    (fun y k l a => v y k.1 l.1 a.1 * v y k.2 l.2 a.2)
  intro x y i j k l
  change M x y (i.1,k.1) (j.1,l.1) * M x y (i.2,k.2) (j.2,l.2) = _
  rw [h,h,Fintype.sum_prod_type,sum_mul]
  exact sum_congr rfl fun a _ => by
    rw [mul_sum]
    exact sum_congr rfl fun b _ => by ring

variable [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
  {c b : ℝ} {M : Table n A B}

lemma squared_deficit (hm : Prepared M c b) (x y : Word n) :
    deficit (squared M x y) = 2*deficit (M x y) := by
  rw [squared, (hm.1 x y).1.frame.square.density.deficit_relabel, (hm.1 x y).1.deficit_square]

lemma prepared_squared (hc : 1 ≤ c) (hb : 1 ≤ b) (hm : Prepared M c b) :
    Prepared (squared M) (6*c) b := by
  constructor
  · intro x y
    obtain ⟨hd,hs⟩ := hm.1 x y
    have hg := hd.frame.square.density
    have hcb : 0 ≤ c*b := mul_nonneg (by linarith) (by linarith)
    exact ⟨hg.relabel _,((hs.square hd).mono hg (by linarith : 2*(c*b) ≤ 6*c*b)).relabel hg _⟩
  intro ξ hξ hξ'
  obtain ⟨R,r,hr,hl,he⟩ := hm.2 (ξ/4) (by positivity) (by linarith)
  refine ⟨squared R,r^2,hr.square,?_,?_⟩
  · have H : logb 2 (1/(ξ/4)) = 2 + logb 2 (1/ξ) := by
      rw [show 1/(ξ/4) = 2^2 * (1/ξ) by ring,logb_mul (by positivity) (by positivity),
        logb_pow,logb_self_eq_one (by norm_num)]
      norm_num
    rw [H] at hl
    have hg := logb_nonneg (by norm_num : (1:ℝ) < 2)
      ((le_div_iff₀ hξ).mpr (by linarith) : 1 ≤ 1/ξ)
    calc
      _ ≤ logb 2 ((1+(r:ℝ))^2) := logb_le_logb_of_le (by norm_num) (by positivity)
        (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r])
      _ ≤ _ := by
        rw [logb_pow]
        push_cast
        linarith [mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ c),
          mul_nonneg (by linarith : 0 ≤ c) hg]
  · intro x y
    change nuclear (reindex (Equiv.prodProdProdComm A B A B) (Equiv.prodProdProdComm A B A B)
      (M x y ⊗ₖ M x y - R x y ⊗ₖ R x y)) ≤ ξ
    rw [nuclear_reindex]
    exact (hm.1 x y).1.square_error hξ' (he x y)

end
end QuantumCDS
end


-- Quantum/Accuracy.lean

section

namespace QuantumCDS

noncomputable section

open Real

def ScalarModel {n : ℕ} (f : Word n → Word n → ℝ) (d η : ℝ) : Prop :=
  ∃ (A B : Type) (_ : Fintype A) (_ : Fintype B) (_ : DecidableEq A) (_ : DecidableEq B)
    (_ : Nonempty A) (_ : Nonempty B) (M : Table n A B) (r : ℕ),
    HasRank M r ∧ logb 2 (1+(r:ℝ)) ≤ d ∧ ∀ x y, loss (M x y - (f x y : ℂ) • 1) ≤ η

def DeficitModels (η : ℝ) : Prop :=
  ∀ c : ℝ, 1 ≤ c → ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n A B), Prepared M c b →
      ScalarModel (fun x y => deficit (M x y)) (C*b) η

lemma ScalarModel.halve {n : ℕ} {f : Word n → Word n → ℝ} {d η : ℝ}
    (h : ScalarModel (fun x y => 2 * f x y) d η) : ScalarModel f d (η / √2) := by
  obtain ⟨A,B,_,_,_,_,_,_,M,r,hr,hl,he⟩ := h
  refine ⟨A,B,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,_,r,hr.scale (2:ℂ)⁻¹,hl,?_⟩
  intro x y
  have ha : (2:ℂ)⁻¹ • M x y - (f x y : ℂ) • 1 =
      (2:ℂ)⁻¹ • (M x y - (↑(2*f x y) : ℂ) • 1) := by
    rw [smul_sub,smul_smul]
    push_cast
    rw [inv_mul_cancel_left₀ (by norm_num : (2:ℂ) ≠ 0)]
  rw [ha, loss_smul, norm_inv, Complex.norm_ofNat, Real.sqrt_inv, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (he x y) (by positivity)

lemma DeficitModels.halve {η : ℝ} (h : DeficitModels η) : DeficitModels (η/√2) := by
  intro c hc
  obtain ⟨C,hC,H⟩ := h (6*c) (by linarith)
  refine ⟨C,hC,?_⟩
  intro n b hb A B _ _ _ _ M hm
  have hh := H n b hb _ _ _ (prepared_squared hc hb.1 hm)
  simp_rw [squared_deficit hm] at hh
  exact hh.halve

lemma DeficitModels.improve (h : DeficitModels 8) {η : ℝ} (hη : 0 < η) :
    DeficitModels η := by
  have hh (k : ℕ) : DeficitModels (8 / (√2)^k) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ,← div_div]; exact ih.halve
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt (8/η) (by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]; norm_num : (1:ℝ) < √2)
  have he : 8 / (√2)^k ≤ η := (div_le_iff₀ (by positivity)).mpr
    (by linarith [(div_lt_iff₀ hη).mp hk])
  intro c hc
  obtain ⟨C,hC,H⟩ := hh k c hc
  refine ⟨C,hC,?_⟩
  intro n b hb A B _ _ _ _ M hm
  obtain ⟨D,E,_,_,_,_,_,_,L,r,hr,hl,hf⟩ := H n b hb A B M hm
  exact ⟨D,E,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,L,r,hr,hl,fun x y => (hf x y).trans he⟩

end
end QuantumCDS
end


-- Quantum/Switch.lean

section

namespace QuantumCDS

noncomputable section

open Real Matrix

open scoped ComplexOrder

variable {I A B : Type} [Fintype I] [DecidableEq I]

def flat (I : Type) [Fintype I] [DecidableEq I] : Matrix I I ℂ :=
  (Fintype.card I : ℂ)⁻¹ • 1

lemma flat_density [Nonempty I] : density (flat I) := by
  refine ⟨PosSemidef.smul PosSemidef.one ?_, ?_⟩
  · exact inv_nonneg.mpr (Nat.cast_nonneg _)
  · rw [flat, trace_smul, trace_one, smul_eq_mul, inv_mul_cancel₀ (by positivity)]

lemma flat_bound [Nonempty I] {b : ℝ} (hb : 0 ≤ b) : boundedSpectrum (flat I) b := by
  unfold boundedSpectrum flat
  rw [smul_smul, mul_inv_cancel₀ (by positivity), ← sub_smul]
  exact PosSemidef.one.smul (sub_nonneg.mpr (by
    exact_mod_cast Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hb))

lemma flat_deficit [Nonempty I] : deficit (flat I) = 0 :=
  le_antisymm (flat_density.deficit_le (flat_bound le_rfl)) flat_density.deficit_nonneg

variable {n : ℕ} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]

def switchTable (M : Table n A B) (u : Cells n) : Table n A B :=
  fun x y => if ip x u.2 = localSign u.1 u.2 y then M (shift x u.1) (shift y u.2)
    else flat (A × B)

lemma switch_prepared {c b : ℝ} (hc : 1 ≤ c) (hb : 1 ≤ b) {M : Table n A B}
    (hm : Prepared M c b) (u : Cells n) : Prepared (switchTable M u) (c+2) b := by
  have := (hm.1 u.1 u.2).1.nonempty
  have hb' : 0 < b := by linarith
  have hc' : 0 < c := by linarith
  constructor
  · intro x y
    unfold switchTable
    split
    · obtain ⟨hd,hs⟩ := hm.1 (shift x u.1) (shift y u.2)
      refine ⟨hd, ?_⟩
      have ha : (↑((2:ℝ)^(c*b)) : ℂ) ≤ (↑((2:ℝ)^((c+2)*b)) : ℂ) :=
        by exact_mod_cast Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) (by linarith : c*b ≤ (c+2)*b)
      have ht := hs.add ((PosSemidef.one (n := A × B)).smul (sub_nonneg.mpr ha))
      rw [sub_smul, add_comm, sub_add_sub_cancel] at ht
      exact ht
    · exact ⟨flat_density,flat_bound (by positivity)⟩
  intro ξ hξ hξ'
  obtain ⟨P,r,hr,hl,he⟩ := hm.2 ξ hξ hξ'
  refine ⟨switchTable P u, r+r+(1+1), hr.choose
    (HasRank.one.scale (Fintype.card (A × B) : ℂ)⁻¹) (fun x => ip x u.2)
    (localSign u.1 u.2) (fun x => shift x u.1) (fun y => shift y u.2), ?_, ?_⟩
  · push_cast
    have hg : 0 ≤ logb 2 (1/ξ) := logb_nonneg (by norm_num)
      ((le_div_iff₀ hξ).mpr (by linarith))
    calc
      _ ≤ logb 2 ((2:ℝ)^2 * (1+(r:ℝ))) :=
        logb_le_logb_of_le (by norm_num) (by positivity) (by linarith [Nat.cast_nonneg (α := ℝ) r])
      _ ≤ _ := by
        rw [logb_mul (by positivity) (by positivity), logb_pow, logb_self_eq_one (by norm_num)]
        push_cast
        linarith
  · intro x y
    unfold switchTable
    split
    · exact he _ _
    · rw [sub_self, show nuclear (0 : Matrix (A × B) (A × B) ℂ) = 0 by
        simpa using nuclear_smul 0 (flat (A × B))]
      exact hξ.le

end
end QuantumCDS
end


-- Quantum/ProjectionSample.lean

section

namespace QuantumCDS.Projection

open Finset

open scoped BigOperators

variable {Ω T : Type} [Fintype Ω] [Nonempty Ω] [Fintype T]

private theorem mgf (z : Ω → ℝ) (hz : 𝔼 s, z s = 0)
    (hv : (𝔼 s, z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    (𝔼 s, Real.exp (t * z s)) ≤ Real.exp (3 * t^2) := by
  calc
    _ ≤ 𝔼 s, (1 + t * z s + t^2 * z s ^ 2) := by
      refine expect_le_expect fun s _ => ?_
      have h := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (hb s))).2
      linarith
    _ = 1 + t^2 * (𝔼 s, z s ^ 2) := by
      rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect,
        Fintype.expect_const, hz, mul_zero, add_zero]
    _ ≤ 3*t^2 + 1 := by linarith [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]
    _ ≤ _ := Real.add_one_le_exp _

private theorem product_mgf (m : ℕ) (z : Ω → ℝ) (hz : 𝔼 s, z s = 0)
    (hv : (𝔼 s, z s ^ 2) ≤ 3) {t : ℝ} (hb : ∀ s, |t * z s| ≤ 1) :
    (𝔼 p : Fin m → Ω, Real.exp (t * ∑ i, z (p i))) ≤ Real.exp (m * (3*t^2)) := by
  have hh := pow_le_pow_left₀
    (expect_nonneg fun s _ => Real.exp_nonneg (t * z s)) (mgf z hz hv hb) m
  rw [expect_pow, Fintype.piFinset_univ] at hh
  simp only [mul_sum, Real.exp_sum, Real.exp_nat_mul]
  exact hh

theorem finite_sample (z : T → Ω → ℝ)
    (hz : ∀ j, (𝔼 s, z j s) = 0) (hv : ∀ j, (𝔼 s, z j s ^ 2) ≤ 3)
    {t : ℝ} (ht : 0 < t) (hb : ∀ j s, |t * z j s| ≤ 1)
    {m : ℕ} (hm : 0 < m) (hmul : Real.log (2 + (Fintype.card T : ℝ)) ≤ m * (9*t^2)) :
    ∃ p : Fin m → Ω, ∀ j, (𝔼 i, z j (p i)) ≤ 12*t := by
  let F (p : Fin m → Ω) (j : T) := Real.exp (t * ∑ i, z j (p i))
  have hav : (𝔼 p, ∑ j, F p j) ≤ (Fintype.card T : ℝ) * Real.exp (m * (3*t^2)) := by
    rw [expect_sum_comm]
    calc
      _ ≤ ∑ _ : T, Real.exp (m * (3*t^2)) :=
        sum_le_sum fun j _ => product_mgf m (z j) (hz j) (hv j) (hb j)
      _ = _ := by simp
  obtain ⟨p, _, hp⟩ := exists_le_of_expect_le univ_nonempty hav
  refine ⟨p, fun j => ?_⟩
  have hc : (Fintype.card T : ℝ) ≤ Real.exp (m * (9*t^2)) := by
    calc
      _ ≤ 2 + (Fintype.card T : ℝ) := le_add_of_nonneg_left (by norm_num)
      _ = Real.exp (Real.log (2 + (Fintype.card T : ℝ))) := (Real.exp_log (by positivity)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hmul
  have hl : F p j ≤ Real.exp (m * (9*t^2) + m * (3*t^2)) := by
    rw [Real.exp_add]
    exact (single_le_sum (f := F p) (fun _ _ => Real.exp_nonneg _) (mem_univ j)).trans
      (hp.trans (mul_le_mul_of_nonneg_right hc (Real.exp_nonneg _)))
  have hx := Real.exp_le_exp.mp hl
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_fin, div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ ht
  linarith

end Projection
end QuantumCDS
end


-- Quantum/MessageBudget.lean

section

namespace QuantumCDS

namespace Message

private theorem log_entries (n : ℕ) {D : ℝ} (hD : 1 ≤ D) :
    Real.log (2 + 4*((2:ℝ)^n * D)^2) ≤ 6*(n+2)*D := by
  have hD' : 0 < D := by linarith
  have h1 : 1 ≤ ((2:ℝ)^n * D)^2 := by
    exact one_le_pow₀ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hD)
  calc
    _ ≤ Real.log (6 * ((2:ℝ)^n * D)^2) :=
      Real.log_le_log (by positivity) (by linarith)
    _ = Real.log 6 + 2 * (n * Real.log 2 + Real.log D) := by
      rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
        Real.log_mul (by positivity) hD'.ne', Real.log_pow]
      norm_num
    _ ≤ _ := by
      have hn : (0:ℝ) ≤ n := by positivity
      have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos
        (by norm_num : (0:ℝ) < 2)) hn
      nlinarith [Real.log_le_sub_one_of_pos hD',
        Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]

theorem log_rank (n : ℕ) {D ξ r : ℝ} (hD : 1 ≤ D) (hξ : 0 < ξ) (hξ1 : ξ < 1 / 2)
    (hr : 0 ≤ r) (hr' : r ≤ 1 + 256 * Real.log (2 + 4*((2:ℝ)^n * D)^2) / (ξ/D^2)^2) :
    Real.logb 2 (1+r) ≤ 64*(Real.logb 2 D + Real.logb 2 ((n:ℝ)+2) + Real.logb 2 (1/ξ)) := by
  have hD' : 0 < D := by linarith
  have hi : 1 ≤ 1/ξ := (le_div_iff₀ hξ).mpr (by linarith)
  have hn : (2:ℝ) ≤ n+2 := by simp
  have hproduct : 1 ≤ (n+2) * D^5 * (1/ξ)^2 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hD)) (one_le_pow₀ hi)
  have hbound : 1 + r ≤ 2^11 * (n+2) * D^5 * (1/ξ)^2 := by
    calc
      _ ≤ 1 + (1 + 256 * (6*(n+2)*D) / (ξ/D^2)^2) := by
        refine add_le_add_right (hr'.trans ?_) _
        gcongr
        exact log_entries n hD
      _ = 2 + 1536 * ((n+2) * D^5 * (1/ξ)^2) := by field_simp; ring
      _ ≤ _ := by linarith
  have hb : (1:ℝ) < 2 := by norm_num
  have hlog := Real.logb_le_logb_of_le hb (by positivity) hbound
  have hself := Real.logb_self_eq_one hb
  have hlogn := Real.logb_le_logb_of_le hb (by norm_num : (0:ℝ) < 2) hn
  rw [hself] at hlogn
  rw [Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_mul (by positivity) (by positivity),
    Real.logb_pow, Real.logb_pow, Real.logb_pow, hself] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  linarith [Real.logb_nonneg hb hD, Real.logb_nonneg hb hi]

end Message
end QuantumCDS
end


-- Quantum/FiniteMean.lean

section

namespace QuantumCDS

noncomputable section

open Real Finset

open scoped BigOperators

lemma logb_linear (x : ℝ) (hx : 0 < x) : logb 2 x ≤ x / log 2 := by
  exact div_le_div_of_nonneg_right (by linarith [log_le_sub_one_of_pos hx])
    (log_pos (by norm_num : (1:ℝ) < 2)).le

variable {n : ℕ} {Ω : Type} [Fintype Ω] [Nonempty Ω]

private lemma sample_size {t : ℝ} (ht : 0 < t) (ht' : t < 1 / 2) (n : ℕ) :
    ∃ m : ℕ, 0 < m ∧
      log (2 + (Fintype.card (Cells n × Bool) : ℝ)) ≤ m * (9*t^2) ∧
      logb 2 (1+(m:ℝ)) ≤ 64*(logb 2 ((n:ℝ)+2) + logb 2 (1/t)) := by
  let L := log (2 + (Fintype.card (Cells n × Bool) : ℝ))
  have hL : 0 < L := log_pos (by linarith [show (0:ℝ) ≤ Fintype.card (Cells n × Bool) by positivity])
  refine ⟨⌈L / (9*t^2)⌉₊, Nat.ceil_pos.mpr (by positivity),
    (div_le_iff₀ (by positivity)).mp (Nat.le_ceil _), ?_⟩
  have H : L ≤ log (2 + 4*((2:ℝ)^n * 1)^2) := by
    unfold L
    rw [Fintype.card_prod, cells_card, Fintype.card_bool]
    norm_num only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,mul_one,← pow_mul,
      mul_comm n 2, pow_mul]
    apply log_le_log (by positivity)
    rw [← pow_mul, mul_comm n 2, pow_mul]; norm_num
    linarith [show (0:ℝ) ≤ 4^n by positivity]
  have he := Nat.ceil_lt_add_one (by positivity : 0 ≤ L / (9*t^2))
  have H' : (⌈L/(9*t^2)⌉₊:ℝ) ≤ 1 + 256 * log (2 + 4*((2:ℝ)^n * 1)^2) / (t/1^2)^2 := by
    rw [one_pow, div_one]
    apply he.le.trans
    rw [add_comm]
    apply add_le_add_right
    field_simp
    rw [mul_one] at H
    linarith
  simpa using Message.log_rank n (le_refl 1) ht ht' (by positivity) H'

lemma finite_means {c η : ℝ} (hc : 1 ≤ c) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ b : ℝ, Scale n b →
      ∀ (Ω : Type) [Fintype Ω] [Nonempty Ω] (f : Cells n → Ω → ℝ),
      (∀ j s, f j s ∈ Set.Icc (0:ℝ) (c*b)) →
      ∃ (m : ℕ) (_ : NeZero m) (p : Fin m → Ω),
        logb 2 (1+(m:ℝ)) ≤ C*b ∧
        ∀ j, |(𝔼 i, f j (p i)) - 𝔼 s, f j s| ≤ η := by
  have hc' : 0 < c := by linarith
  let a := min (η / (12*c)) (1/4)
  have ha : 0 < a := by unfold a; positivity
  have ha' : a ≤ 1/4 := min_le_right _ _
  have hw : 0 < log 2 := log_pos (by norm_num)
  refine ⟨64 * (1 + 1/(a*log 2)), by linarith [show 0 < 1/(a*log 2) by positivity], ?_⟩
  intro n b hb Ω _ _ f hf
  have hb' : 0 < b := zero_lt_one.trans_le hb.1
  let t := a/b
  have ht : 0 < t := by unfold t; positivity
  have ht' : t < 1/2 := (div_lt_iff₀ hb').mpr (by linarith [hb.1])
  obtain ⟨m, hm, hsize, hlog⟩ := sample_size ht ht' n
  let d (j : Cells n) (s : Ω) := (f j s - 𝔼 u, f j u)/(c*b)
  let z (j : Cells n × Bool) (s : Ω) := if j.2 then d j.1 s else -d j.1 s
  have hd (j : Cells n) (s : Ω) : |d j s| ≤ 1 := by
    have h₀ : 0 ≤ 𝔼 u, f j u := expect_nonneg fun u _ => (hf j u).1
    have h₁ : (𝔼 u, f j u) ≤ c*b := (expect_le_expect (g := fun _ => c*b)
      (fun u _ => (hf j u).2)).trans_eq (Fintype.expect_const _)
    unfold d; rw [abs_div, abs_of_pos (by positivity : 0 < c*b), div_le_iff₀ (by positivity), abs_le]
    constructor <;> linarith [(hf j s).1,(hf j s).2]
  have hz (j : Cells n × Bool) (s : Ω) : |z j s| ≤ 1 := by
    unfold z
    split <;> simp [hd]
  have he (j : Cells n × Bool) : 𝔼 s, z j s = 0 := by
    rcases j with ⟨j,b'⟩
    cases b' <;> simp [z,d,← expect_div,expect_sub_distrib]
  have hv (j : Cells n × Bool) : (𝔼 s, z j s ^ 2) ≤ 3 := by
    apply le_trans _ (Fintype.expect_const (ι := Ω) (3:ℝ)).le
    exact expect_le_expect fun s _ => by nlinarith [sq_abs (z j s), hz j s,abs_nonneg (z j s)]
  obtain ⟨p,hp⟩ := Projection.finite_sample z he hv ht (fun j s => by
    rw [abs_mul, abs_of_pos ht]
    nlinarith [hz j s]) hm hsize
  refine ⟨m,⟨hm.ne'⟩,p,hlog.trans ?_,?_⟩
  · have H := logb_linear (1/t) (by positivity)
    have h' : (1/t)/log 2 = 1/(a*log 2)*b := by unfold t; field_simp
    rw [h'] at H
    linarith [hb.2]
  intro j
  have : NeZero m := ⟨hm.ne'⟩
  have hl := hp (j,false)
  have hu := hp (j,true)
  simp only [z,Bool.false_eq_true,↓reduceIte,expect_neg_distrib] at hl hu
  have H : |𝔼 i, d j (p i)| ≤ 12*t := abs_le.mpr ⟨by linarith,hu⟩
  unfold d at H
  rw [← expect_div,expect_sub_distrib,Fintype.expect_const, abs_div,
    abs_of_pos (by positivity : 0 < c*b), div_le_iff₀ (by positivity)] at H
  refine H.trans ?_
  unfold t
  have := (le_div_iff₀ (by positivity : 0 < 12*c)).mp (show a ≤ η/(12*c) from min_le_left _ _)
  field_simp
  linarith

end
end QuantumCDS
end


-- Quantum/Shifted.lean

section

namespace QuantumCDS

open Real

open scoped BigOperators

noncomputable section

lemma shifted_signal {c η : ℝ} (hc : 1 ≤ c) (hη : 0 < η) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, ∀ b : ℝ, Scale n b →
    ∀ (A B : Type) [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
      (M : Table n A B), Prepared M c b →
    ∃ (m : ℕ) (T : Table n A (B × Fin m)), Prepared T C b ∧
      ∀ x y, |deficit (T x y) - (mean (fun i j => deficit (M i j)) / 2 +
        bias (fun i j => deficit (M i j)) / 2 * walsh x y)| ≤ η := by
  obtain ⟨C,hC,H⟩ := finite_means hc hη
  refine ⟨c+2+C,by linarith,?_⟩
  intro n b hb A B _ _ _ _ M hm
  let f (x y : Word n) := deficit (M x y)
  have h : ∀ j s, test f j s ∈ Set.Icc (0:ℝ) (c*b) := by
    intro j s
    unfold test
    split
    · obtain ⟨hd,hs⟩ := hm.1 (shift j.1 s.1) (shift j.2 s.2)
      exact ⟨hd.deficit_nonneg,hd.deficit_le hs⟩
    · exact ⟨le_rfl,mul_nonneg (by linarith) (by linarith [hb.1])⟩
  obtain ⟨m,_,p,hlog,hp⟩ := H n b hb (Cells n) (test f) h
  let R (i : Fin m) := switchTable M (p i)
  refine ⟨m, stackMix R, prepared_stackMix hC hb.1
    (fun i => switch_prepared hc hb.1 hm (p i)) (by simpa using hlog),?_⟩
  intro x y
  have := (hm.1 x y).1.nonempty
  have he (i : Fin m) : deficit (R i x y) = test f (x,y) (p i) := by
    dsimp [R,switchTable,test,f]
    split <;> simp [flat_deficit]
  have hh := hp (x,y)
  rw [test_mean] at hh
  rw [stackMix_deficit (M := R) x y (fun i => ((switch_prepared hc hb.1 hm (p i)).1 x y).1)]
  simp_rw [he]
  exact hh

end
end QuantumCDS
end


-- Quantum/Signal.lean

section

namespace QuantumCDS

open Real

noncomputable section

lemma loss_translate {I : Type} [Fintype I] [DecidableEq I] [Nonempty I]
    (M : Matrix I I ℂ) {a z μ w η : ℝ} (hμ : μ ≠ 0) (hη : 0 ≤ η)
    (h : loss (M - (a:ℂ) • 1) ≤ η) (he : |a - (z + μ*w)| ≤ η^2) :
    loss ((μ:ℂ)⁻¹ • (M + (-↑z : ℂ) • 1) - (w:ℂ) • 1) ≤ 2*η / √|μ| := by
  have H : (μ:ℂ)⁻¹ • (M + (-↑z : ℂ) • 1) - (w:ℂ) • 1 =
      (μ:ℂ)⁻¹ • ((M - (a:ℂ) • 1) + (↑(a - (z + μ*w)) : ℂ) • 1) := by
    apply_fun fun X : Matrix I I ℂ => (μ:ℂ) • X using
      (smul_right_injective _ (by exact_mod_cast hμ : (μ:ℂ) ≠ 0))
    dsimp only
    rw [smul_sub,smul_inv_smul₀ (by exact_mod_cast hμ : (μ:ℂ) ≠ 0),
      smul_inv_smul₀ (by exact_mod_cast hμ : (μ:ℂ) ≠ 0)]
    push_cast
    module
  rw [H, loss_smul, norm_inv, Complex.norm_real,Real.norm_eq_abs, Real.sqrt_inv,inv_mul_eq_div]
  refine div_le_div_of_nonneg_right ((loss_add_le _ _).trans ?_) (by positivity)
  rw [loss_smul,loss_one,mul_one,Complex.norm_real, Real.norm_eq_abs]
  linarith [(Real.sqrt_le_iff).mpr ⟨hη,he⟩]

theorem entropy_of_models (hrig : OperatorRigidity) (hmod : DeficitModels 8) :
    EntropyBound := by
  obtain ⟨k,δ,hk,hδ,H⟩ := hrig
  intro h c hh hc
  let η := δ * √(h/2) / 2
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨C,hC,hs⟩ := shifted_signal hc (show 0 < η^2 by positivity)
  obtain ⟨D,hD,hm⟩ := hmod.improve hη C hC
  have hD' : 0 < D+1 := by linarith
  refine ⟨k/(D+1),by positivity,0,?_⟩
  intro n _ b hb A B _ _ _ _ M hp hM
  let f (x y : Word n) := deficit (M x y)
  let μ := bias f / 2
  have hm' : h/2 ≤ |μ| := by
    unfold μ
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact div_le_div_of_nonneg_right hM (by norm_num)
  have hμ : 0 < |μ| := lt_of_lt_of_le (by positivity) hm'
  have ht : 2*η / √|μ| ≤ δ := by
    apply (div_le_iff₀ (by positivity)).mpr
    unfold η
    linarith [mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hm') hδ.le]
  obtain ⟨m,T,hT,ht'⟩ := hs n b hb A B M hp
  obtain ⟨X,Y,_,_,_,_,_,_,L,r,hr,hl,he⟩ := hm n b hb A (B × Fin m) T hT
  let z := mean f / 2
  have hr' := (hr.add (HasRank.one.scale (-↑z : ℂ))).scale (μ:ℂ)⁻¹
  have hx := H n (r+1) X Y _ hr' (fun x y =>
    (loss_translate (L x y) (abs_pos.mp hμ) hη.le (he x y) (ht' x y)).trans ht)
  have hlog : logb 2 (1+((r+1:ℕ):ℝ)) ≤ 1 + logb 2 (1+(r:ℝ)) := by
    have hh : logb 2 (2*(1+(r:ℝ))) = 1 + logb 2 (1+(r:ℝ)) := by
      rw [logb_mul (by positivity) (by positivity),logb_self_eq_one (by norm_num)]
    rw [← hh]
    apply logb_le_logb_of_le (by norm_num) (by positivity)
    push_cast
    linarith [Nat.cast_nonneg (α := ℝ) r]
  rw [div_mul_eq_mul_div,div_le_iff₀ hD']
  linarith [hb.1]

end
end QuantumCDS
end


-- Quantum/Common.lean

section

namespace QuantumCDS

open Real Matrix Finset

open scoped BigOperators

noncomputable section

namespace Estimate

lemma sizes {b c : ℝ} (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ∃ m : ℕ, 1 ≤ m ∧ c*b ≤ m ∧ (m:ℝ) ≤ (c+1)*b ∧
      0 < 1 / (4*(m:ℝ)) ∧ 1 / (4*(m:ℝ)) < 1/2 ∧
      logb 2 (1 / (1 / (4*(m:ℝ)))) ≤ 4*(c+1)/log 2*b := by
  let m := ⌈c*b⌉₊
  have ha : c*b ≤ (m:ℝ) := Nat.le_ceil _
  have hm : 1 ≤ m := by exact_mod_cast (one_le_mul_of_one_le_of_one_le hc hb).trans ha
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hu : (m:ℝ) ≤ (c+1)*b := by
    have hg : (m:ℝ) < c*b + 1 := Nat.ceil_lt_add_one (by nlinarith)
    linarith
  refine ⟨m,hm,ha,hu,by positivity, (div_lt_iff₀ (by positivity)).mpr (by linarith),?_⟩
  rw [one_div_one_div,div_mul_eq_mul_div]
  exact (logb_linear _ (by positivity)).trans (div_le_div_of_nonneg_right
    (by linarith) (log_pos (by norm_num : (1:ℝ)<2)).le)

lemma common : DeficitModels 8 := by
  intro c hc
  obtain ⟨C,hC,H⟩ := finite_means (c := 3*(c+1)) (by linarith) (show (0:ℝ) < 1 by norm_num)
  let d := 4*(c+1)/log 2
  have hd : 0 < d := by
    have := Real.log_pos (by norm_num : (1:ℝ)<2)
    unfold d
    have h : 0 < c := by linarith
    positivity
  refine ⟨C + 1 + (c+1) + c*(1+d),by nlinarith,?_⟩
  intro n b hb A B _ _ _ _ M hp
  obtain ⟨m,hm,ha,hu,hξ,hξ',hg⟩ := sizes hb.1 hc
  obtain ⟨⟨a,b'⟩⟩ := (hp.1 (fun _ => false) (fun _ => false)).1.nonempty
  have : Nonempty A := ⟨a⟩
  have : Nonempty B := ⟨b'⟩
  obtain ⟨N,hN,W,hW⟩ := estimator_exists A B m hm
  have : NeZero N := ⟨hN.ne'⟩
  let f (z : Cells n) (i : Fin N) := loss (error (W i) (M z.1 z.2))
  have hs (x y : Word n) := hW (M x y) (hp.1 x y).1 ((hp.1 x y).2.mono (hp.1 x y).1 ha)
  have hf (z : Cells n) (i : Fin N) : f z i ∈ Set.Icc (0:ℝ) (3*(c+1)*b) := by
    refine ⟨loss_nonneg _, ((hs z.1 z.2).2 i).trans ?_⟩
    have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hh : √(3*(m:ℝ)) ≤ 3*m := Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith⟩
    exact hh.trans (by linarith)
  obtain ⟨k,_,p,hlog,hp'⟩ := H n b hb (Fin N) f hf
  obtain ⟨R,r,hr,hl,he⟩ := hp.2 _ hξ hξ'
  let L : Fin k → Table n A B := fun i x y => Z (W (p i)) (scale (R x y))
  have hL (i : Fin k) : HasRank (L i) (cost m r) := rank_Z hr (W (p i))
  refine ⟨A,B × Fin k,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,inferInstance,stack L,_,rank_stack hL,?_,?_⟩
  · have hs' := rank_log_sum (K := Fin k) (r := fun _ => cost m r) (fun _ => log_cost m r)
    rw [Fintype.card_fin] at hs'
    apply hs'.trans
    have H' := mul_le_mul_of_nonneg_left hg (by linarith : 0 ≤ c)
    unfold d
    linarith [hb.1]
  · intro x y
    rw [loss_stack]
    have hm' : (𝔼 i, f (x,y) i) ≤ 6 := by
      rw [Fintype.expect_eq_sum_div_card,Fintype.card_fin]
      exact (hs x y).1
    have hs' := (le_abs_self _).trans (hp' (x,y))
    calc
      _ ≤ 𝔼 i, (1 + f (x,y) (p i)) := expect_le_expect fun i _ =>
        perturb (W (p i)) (hp.1 x y).1 (he x y)
      _ ≤ 8 := by rw [expect_add_distrib,Fintype.expect_const]; linarith

end Estimate

theorem entropy_of_rigidity (hr : OperatorRigidity) : EntropyBound :=
  entropy_of_models hr Estimate.common

end
end QuantumCDS
end


-- Proofs.lean

section

namespace QuantumCDS

theorem entropy_bound : EntropyBound := entropy_of_rigidity operator_rigidity

end QuantumCDS
end

open QuantumCDS

theorem solution : RecoveryBound :=
  recovery_of_entropy decoder_approximation entropy_bound
