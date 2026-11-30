-- Prove2me | solution 1 for RationalQuadraticForm.bounded_euclidean_approximation
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-11-27T18:21:16.429088+00:00
-- url     : https://prove2.me/submissions/2b294d12-5371-4852-8d9a-7b6237a62470

import Definitions.hex_37.hex_1d.Def_EdgeSublinearMWIS_Main_RationalEllipsoids

/-! Used for bounded integer feasibility. Arithmetic and binary LLL infrastructure adapted from the Apache-2.0 Prove2Me proofs of EdgeSublinearMWIS.Main.integer_lll_bit_clock and EdgeSublinearMWIS.Main.rounded_ellipsoid_estimates. -/

section
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000

-- Solutions.GLSRationalRounding
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/RationalRounding.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Computable rational rounding primitives with real error guarantees and grid
encoding bounds. These do not yet supply a RAM implementation.
-/

namespace EdgeSublinearMWIS.Main.GLS.RationalRounding





/-- Reducing a grid rational can only reduce its numerator and denominator. -/
theorem grid_num_den_bound (k : ℤ) (D : ℕ) (hD : 0 < D) :
    ((k : ℚ) / D).num.natAbs ≤ k.natAbs ∧ ((k : ℚ) / D).den ≤ D := by
  obtain ⟨c, hnum, hden⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den k
    (d := (D : ℤ)) (by exact_mod_cast ne_of_gt hD)
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hden
    have hDn : (D : ℤ) ≠ 0 := by exact_mod_cast ne_of_gt hD
    exact hDn hden
  have hcpos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
  have hnumAbs : k.natAbs = c.natAbs * ((k : ℚ) / D).num.natAbs := by
    simpa only [Int.natAbs_mul, Int.cast_natCast] using congrArg Int.natAbs hnum
  have hdenAbs : D = c.natAbs * ((k : ℚ) / D).den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast, Int.cast_natCast] using
      congrArg Int.natAbs hden
  constructor
  · calc
      _ ≤ c.natAbs * ((k : ℚ) / D).num.natAbs := Nat.le_mul_of_pos_left _ hcpos
      _ = _ := hnumAbs.symm
  · calc
      _ ≤ c.natAbs * ((k : ℚ) / D).den := Nat.le_mul_of_pos_left _ hcpos
      _ = _ := hdenAbs.symm

private theorem abs_le_num (q : ℚ) : |q| ≤ (q.num.natAbs : ℚ) := by
  have hden : (0 : ℚ) < q.den := by exact_mod_cast q.den_pos
  have hden₁ : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  have hnum : (q.num.natAbs : ℚ) = |(q.num : ℚ)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  conv_lhs => rw [← q.num_div_den]
  rw [abs_div, abs_of_nonneg (le_of_lt hden), ← hnum]
  apply (div_le_iff₀ hden).mpr
  simpa using mul_le_mul_of_nonneg_left hden₁ (Nat.cast_nonneg q.num.natAbs)

/-- A magnitude bound controls the grid numerator independently of the input denominator. -/
theorem roundDown_floor_magnitude_bound (q : ℚ) (M D : ℕ) (hq : |q| ≤ M) :
    (Int.floor (q * D)).natAbs ≤ M * D + 1 := by
  let k := Int.floor (q * D)
  have hab := abs_le.mp hq
  have hD : (0 : ℚ) ≤ D := Nat.cast_nonneg _
  have hupper := mul_le_mul_of_nonneg_right hab.2 hD
  have hlower := mul_le_mul_of_nonneg_right hab.1 hD
  have hfloor : (k : ℚ) ≤ q * D := Int.floor_le _
  have hfloor' : q * D < (k : ℚ) + 1 := Int.lt_floor_add_one _
  have hk : |(k : ℚ)| ≤ (M : ℚ) * D + 1 := by
    apply abs_le.mpr
    constructor <;> linarith
  have hk' : (k.natAbs : ℚ) ≤ ((M * D + 1 : ℕ) : ℚ) := by
    simpa only [Nat.cast_natAbs, Int.cast_abs, Nat.cast_add, Nat.cast_mul,
      Nat.cast_one] using hk
  exact Nat.cast_le.mp hk'

/-- The integer numerator before grid reduction has a polynomial bit bound. -/
theorem roundDown_floor_bound (q : ℚ) (D : ℕ) :
    (Int.floor (q * D)).natAbs ≤ q.num.natAbs * D + 1 :=
  roundDown_floor_magnitude_bound q q.num.natAbs D (abs_le_num q)

theorem roundDown_le (q : ℚ) (D : ℕ) (hD : 0 < D) : roundDown q D ≤ q := by
  unfold roundDown
  apply (div_le_iff₀ (by exact_mod_cast hD)).mpr
  exact Int.floor_le _

theorem lt_roundDown_add (q : ℚ) (D : ℕ) (hD : 0 < D) :
    q < roundDown q D + 1 / D := by
  have hp : (0 : ℚ) < D := by exact_mod_cast hD
  unfold roundDown
  rw [← add_div, lt_div_iff₀ hp]
  exact Int.lt_floor_add_one _

/-- The grid error is less than one grid spacing, including negative inputs. -/
theorem roundDown_error (q : ℚ) (D : ℕ) (hD : 0 < D) :
    0 ≤ (q : ℝ) - (roundDown q D : ℝ) ∧
      (q : ℝ) - (roundDown q D : ℝ) < 1 / (D : ℝ) := by
  have h₁ : (roundDown q D : ℝ) ≤ (q : ℝ) := by
    exact_mod_cast roundDown_le q D hD
  have h₂ : (q : ℝ) < (roundDown q D : ℝ) + 1 / (D : ℝ) := by
    have h := (Rat.cast_lt (K := ℝ)).mpr (lt_roundDown_add q D hD)
    simpa only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] using h
  constructor <;> linarith

/-- Coordinatewise grid rounding has a dimension-controlled squared error. -/
theorem roundDown_vector_error (n : ℕ) (x : Fin n → ℚ) (D : ℕ) (hD : 0 < D) :
    (∑ i, ((x i : ℝ) - (roundDown (x i) D : ℝ)) ^ 2) ≤
      (n : ℝ) * (1 / (D : ℝ)) ^ 2 := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  calc
    _ ≤ ∑ _i : Fin n, (1 / (D : ℝ)) ^ 2 := by
      apply Finset.sum_le_sum
      intro i _
      obtain ⟨h₁, h₂⟩ := roundDown_error (x i) D hD
      nlinarith [show (0 : ℝ) < 1 / (D : ℝ) by positivity]
    _ = _ := by simp

/-- The computed square-root approximation has additive error less than `2 / D`. -/
theorem sqrtUpper_bounds (q : ℚ) (hq : 0 ≤ q) (D : ℕ) (hD : 0 < D) :
    Real.sqrt (q : ℝ) ≤ (sqrtUpper q D : ℝ) ∧
      (sqrtUpper q D : ℝ) < Real.sqrt (q : ℝ) + 2 / (D : ℝ) := by
  let c := Nat.ceil (q * (D : ℚ) ^ 2)
  let s := Nat.sqrt c
  have hqR : (0 : ℝ) ≤ q := by exact_mod_cast hq
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hcl : (q : ℝ) * (D : ℝ) ^ 2 ≤ c := by
    have h : q * (D : ℚ) ^ 2 ≤ (c : ℚ) := Nat.le_ceil _
    have h' := (Rat.cast_le (K := ℝ)).mpr h
    simpa only [Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast] using h'
  have hcu : (c : ℝ) < (q : ℝ) * (D : ℝ) ^ 2 + 1 := by
    have h : (c : ℚ) < q * (D : ℚ) ^ 2 + 1 :=
      Nat.ceil_lt_add_one (show (0 : ℚ) ≤ q * (D : ℚ) ^ 2 by positivity)
    have h' := (Rat.cast_lt (K := ℝ)).mpr h
    simpa only [Rat.cast_add, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
      Rat.cast_one] using h'
  have hsl : (s : ℝ) ^ 2 ≤ c := by
    have h : s ^ 2 ≤ c := Nat.sqrt_le' c
    have h' := (Nat.cast_le (α := ℝ)).mpr h
    simpa only [Nat.cast_pow] using h'
  have hsu : (c : ℝ) < ((s : ℝ) + 1) ^ 2 := by
    have h : c < (s + 1) ^ 2 := Nat.lt_succ_sqrt' c
    have h' := (Nat.cast_lt (α := ℝ)).mpr h
    simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_one] using h'
  have hs : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hroot := Real.sq_sqrt hqR
  have hrootpos := Real.sqrt_nonneg (q : ℝ)
  have hsqr : (Real.sqrt (q : ℝ) * (D : ℝ)) ^ 2 = (q : ℝ) * (D : ℝ) ^ 2 := by
    rw [mul_pow, hroot]
  have hl : Real.sqrt (q : ℝ) * D ≤ (s : ℝ) + 1 := by
    have ht : 0 ≤ Real.sqrt (q : ℝ) * (D : ℝ) := mul_nonneg hrootpos (le_of_lt hDR)
    nlinarith only [hcl, hsu, hsqr, ht, hs]
  have hu : (s : ℝ) + 1 < Real.sqrt (q : ℝ) * D + 2 := by
    have ht : 0 ≤ Real.sqrt (q : ℝ) * (D : ℝ) := mul_nonneg hrootpos (le_of_lt hDR)
    nlinarith only [hsl, hcu, hsqr, ht, hs,
      sq_nonneg ((s : ℝ) - Real.sqrt (q : ℝ) * D)]
  have heq : (sqrtUpper q D : ℝ) = ((s : ℝ) + 1) / D := by
    simp [sqrtUpper, c, s]
  rw [heq]
  constructor
  · exact (le_div_iff₀ hDR).mpr hl
  · calc
      _ < (Real.sqrt (q : ℝ) * D + 2) / D :=
        (div_lt_div_iff_of_pos_right hDR).mpr hu
      _ = _ := by field_simp

end EdgeSublinearMWIS.Main.GLS.RationalRounding
end


-- Solutions.GLSCast
noncomputable section

namespace EdgeSublinearMWIS.Main.GLS.Cast

end EdgeSublinearMWIS.Main.GLS.Cast
end


-- Solutions.GLSDeterminantBounds
noncomputable section
-- Adapted from EdouardBonnet/lax-109476, commit0a042604c7ae1ef4cd9a4c7d82eb902f313d4864.
-- Apache-2.0; original license retained in external-lp/LICENSE.

open scoped BigOperators Matrix

namespace EdgeSublinearMWIS.Main.GLS.DeterminantBounds

/-- Cancellation in an integer quotient never enlarges numerator or denominator. -/
theorem integer_ratio_num_den_bound (a b : ℤ) (hb : b ≠ 0) :
    ((a : ℚ) / b).num.natAbs ≤ a.natAbs ∧
      ((a : ℚ) / b).den ≤ b.natAbs := by
  obtain ⟨c, hn, hd⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a (d := b) hb
  have hc : c ≠ 0 := by
    intro h
    rw [h, zero_mul] at hd
    exact hb hd
  have hcpos := Int.natAbs_pos.mpr hc
  have hna : a.natAbs = c.natAbs * ((a : ℚ) / b).num.natAbs := by
    simpa only [Int.natAbs_mul] using congrArg Int.natAbs hn
  have hda : b.natAbs = c.natAbs * ((a : ℚ) / b).den := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using congrArg Int.natAbs hd
  constructor
  · rw [hna]
    exact Nat.le_mul_of_pos_left _ hcpos
  · rw [hda]
    exact Nat.le_mul_of_pos_left _ hcpos

/-- The permutation formula bounds an integer determinant by `k! H^k`. -/
theorem determinant_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (H : ℕ) (hA : ∀ i j, (A i j).natAbs ≤ H) :
    A.det.natAbs ≤ (Fintype.card ι).factorial * H ^ Fintype.card ι := by
  have hentry : ∀ i j, |A i j| ≤ (H : ℤ) := by
    intro i j
    simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr (hA i j))
  have hd : |A.det| ≤ ((Fintype.card ι).factorial : ℤ) * (H : ℤ) ^ Fintype.card ι := by
    rw [Matrix.det_apply']
    calc
      _ ≤ ∑ σ : Equiv.Perm ι, |(Equiv.Perm.sign σ : ℤ) * ∏ i, A (σ i) i| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ σ : Equiv.Perm ι, ∏ i, |A (σ i) i| := by
        congr 1
        funext σ
        have hs : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
          exact Int.isUnit_iff_abs_eq.mp (Equiv.Perm.sign σ).isUnit
        rw [abs_mul, hs, one_mul, Finset.abs_prod]
      _ ≤ ∑ _σ : Equiv.Perm ι, ∏ _i : ι, (H : ℤ) := by
        apply Finset.sum_le_sum
        intro σ _
        exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun i _ => hentry _ i)
      _ = _ := by simp [Fintype.card_perm]
  have hd' : (A.det.natAbs : ℤ) ≤
      ((Fintype.card ι).factorial * H ^ Fintype.card ι : ℕ) := by
    simpa only [Int.natCast_natAbs, Nat.cast_mul, Nat.cast_pow] using hd
  exact Int.ofNat_le.mp hd'

end EdgeSublinearMWIS.Main.GLS.DeterminantBounds
end


-- Solutions.GLSEllipsoidStep
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidStep.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Internal lemmas for the ellipsoid algorithm. These establish the normalized
central-cut matrix update, containment, and determinant shrink factor. They do not yet
establish a rounded rational algorithm or a RAM runtime bound.
-/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidStep



/-- The updated ellipsoid contains the cut half of the original unit ball. -/
theorem centralCutForm_le_one (n r t : ℝ) (hn : 2 ≤ n)
    (hr : r ≤ 1) (ht₁ : -1 ≤ t) (ht₂ : t ≤ 0) :
    centralCutForm n r t ≤ 1 := by
  have hnpos : 0 < n := by linarith
  have hnzero : n ≠ 0 := ne_of_gt hnpos
  have hnplus : n + 1 ≠ 0 := by linarith
  have hid : centralCutForm n r t =
      ((n ^ 2 - 1) * r + 2 * (n + 1) * t * (t + 1) + 1) / n ^ 2 := by
    unfold centralCutForm
    field_simp
    ring
  rw [hid]
  apply (div_le_one (sq_pos_of_pos hnpos)).mpr
  have hcoeff : 0 ≤ n ^ 2 - 1 := by nlinarith
  have hrad := mul_le_mul_of_nonneg_left hr hcoeff
  have htprod : t * (t + 1) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg ht₂ (by linarith)
  have hterm : 2 * (n + 1) * (t * (t + 1)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) htprod
  nlinarith

/-- Coordinate-free containment, using the Cauchy–Schwarz inequality. -/
theorem centralCut_contains_half_ball {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (n : ℝ) (hn : 2 ≤ n) (u x : E)
    (hu : inner ℝ u u = 1) (hx : inner ℝ x x ≤ 1)
    (hcut : inner ℝ u x ≤ 0) :
    centralCutForm n (inner ℝ x x) (inner ℝ u x) ≤ 1 := by
  have hcs := real_inner_mul_inner_self_le u x
  rw [hu, one_mul] at hcs
  have ht : -1 ≤ inner ℝ u x := by nlinarith
  exact centralCutForm_le_one n _ _ hn hx ht hcut



/-- A positive determinant shrink factor in dimension at least two. -/
theorem determinantFactor_pos (n : ℕ) (hn : 2 ≤ n) : 0 < determinantFactor n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  unfold determinantFactor
  apply mul_pos
  · apply pow_pos
    apply div_pos <;> nlinarith
  · apply sq_pos_of_pos
    apply div_pos <;> linarith

/-- One central cut decreases log determinant by at least `1 / (n + 1)`. -/
theorem log_determinantFactor_le (n : ℕ) (hn : 2 ≤ n) :
    Real.log (determinantFactor n) ≤ -1 / ((n : ℝ) + 1) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by linarith
  have hplus : 0 < (n : ℝ) + 1 := by linarith
  have hdiff : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  let a := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)
  let b := (n : ℝ) / ((n : ℝ) + 1)
  have ha : 0 < a := div_pos (sq_pos_of_pos hnp) hdiff
  have hb : 0 < b := div_pos hnp hplus
  have hlogA := Real.log_le_sub_one_of_pos ha
  have hlogB := Real.log_le_sub_one_of_pos hb
  have hk : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have heqA : ((n - 1 : ℕ) : ℝ) * (a - 1) = 1 / ((n : ℝ) + 1) := by
    rw [hk]
    dsimp [a]
    field_simp
    ring
  have heqB : 2 * (b - 1) = -2 / ((n : ℝ) + 1) := by
    dsimp [b]
    field_simp
    ring
  have hA := mul_le_mul_of_nonneg_left hlogA (Nat.cast_nonneg (n - 1))
  have hB := mul_le_mul_of_nonneg_left hlogB (show (0 : ℝ) ≤ 2 by norm_num)
  rw [heqA] at hA
  rw [heqB] at hB
  change Real.log (a ^ (n - 1) * b ^ 2) ≤ _
  rw [Real.log_mul (ne_of_gt (pow_pos ha _)) (ne_of_gt (sq_pos_of_pos hb)),
    Real.log_pow, Real.log_pow]
  norm_num only [Nat.cast_ofNat]
  calc
    _ ≤ 1 / ((n : ℝ) + 1) + -2 / ((n : ℝ) + 1) := add_le_add hA hB
    _ = -1 / ((n : ℝ) + 1) := by ring

/-- The square root of the determinant factor has an exponential upper bound. -/
theorem sqrt_determinantFactor_le (n : ℕ) (hn : 2 ≤ n) :
    Real.sqrt (determinantFactor n) ≤ Real.exp (-1 / (2 * ((n : ℝ) + 1))) := by
  have hp := determinantFactor_pos n hn
  have hlog := log_determinantFactor_le n hn
  have hsqrt := Real.sqrt_pos.mpr hp
  have hbound : Real.log (Real.sqrt (determinantFactor n)) ≤
      -1 / (2 * ((n : ℝ) + 1)) := by
    rw [Real.log_sqrt (le_of_lt hp)]
    calc
      _ ≤ (-1 / ((n : ℝ) + 1)) / 2 :=
        div_le_div_of_nonneg_right hlog (by norm_num)
      _ = -1 / (2 * ((n : ℝ) + 1)) := by
        field_simp
  simpa only [Real.exp_log hsqrt] using Real.exp_le_exp.mpr hbound

open Matrix

/-- A rank-one contraction of the identity stays positive definite below unit weight. -/
theorem rankOneCut_posDef {ι : Type} [Fintype ι] [DecidableEq ι]
    (u : ι → ℝ) (hu : u ⬝ᵥ u = 1) (β : ℝ) (hβ : 0 ≤ β) (hβ₁ : β < 1) :
    (1 - β • Matrix.vecMulVec u u).PosDef := by
  have hsym : (1 - β • Matrix.vecMulVec u u).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    simp [Matrix.vecMulVec, Matrix.one_apply, eq_comm, mul_comm]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hsym
  intro x hx
  have hxx : 0 < x ⬝ᵥ x := by
    simpa using (dotProduct_star_self_pos_iff (v := x)).mpr hx
  have hcs : (u ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u x
    have h' : (u ⬝ᵥ x) ^ 2 ≤ (u ⬝ᵥ u) * (x ⬝ᵥ x) := by
      simpa only [dotProduct, pow_two] using h
    simpa only [hu, one_mul] using h'
  have heq : star x ⬝ᵥ ((1 - β • Matrix.vecMulVec u u) *ᵥ x) =
      x ⬝ᵥ x - β * (u ⬝ᵥ x) ^ 2 := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.vecMulVec_mulVec,
      dotProduct_sub, dotProduct_smul, dotProduct_comm, pow_two]
  rw [heq]
  have hle := mul_le_mul_of_nonneg_left hcs hβ
  have hstrict := mul_lt_mul_of_pos_right hβ₁ hxx
  nlinarith



/-- The normalized central-cut update is a valid positive definite shape matrix. -/
theorem centralCutShape_posDef (n : ℕ) (hn : 2 ≤ n) (u : Fin n → ℝ)
    (hu : u ⬝ᵥ u = 1) : (centralCutShape n u).PosDef := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hplus : 0 < (n : ℝ) + 1 := by linarith
  have hβ : 0 ≤ 2 / ((n : ℝ) + 1) := by positivity
  have hβ₁ : 2 / ((n : ℝ) + 1) < 1 := (div_lt_one hplus).mpr (by linarith)
  apply (rankOneCut_posDef u hu _ hβ hβ₁).smul
  apply div_pos <;> nlinarith

/-- Explicit inverse of the normalized central-cut shape matrix. -/
theorem centralCutShape_inv (n : ℕ) (hn : 2 ≤ n) (u : Fin n → ℝ)
    (hu : u ⬝ᵥ u = 1) :
    (centralCutShape n u)⁻¹ =
      (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) •
        (1 + (2 / ((n : ℝ) - 1)) • Matrix.vecMulVec u u) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnzero : (n : ℝ) ≠ 0 := by linarith
  have hminus : (n : ℝ) - 1 ≠ 0 := by linarith
  have hplus : (n : ℝ) + 1 ≠ 0 := by linarith
  have hdiff : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hUU : Matrix.vecMulVec u u * Matrix.vecMulVec u u = Matrix.vecMulVec u u := by
    rw [Matrix.vecMulVec_mul_vecMulVec, hu, one_smul]
  apply Matrix.inv_eq_right_inv
  unfold centralCutShape
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hc : (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) *
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) = 1 := by
    field_simp
  rw [hc, one_smul]
  simp only [mul_add, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, hUU]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The inverse-matrix test agrees with the parallel/perpendicular calculation. -/
theorem centralCutShape_quadratic (n : ℕ) (hn : 2 ≤ n) (u x : Fin n → ℝ)
    (hu : u ⬝ᵥ u = 1) :
    let z := x + (1 / ((n : ℝ) + 1)) • u
    z ⬝ᵥ ((centralCutShape n u)⁻¹ *ᵥ z) =
      centralCutForm n (x ⬝ᵥ x) (u ⬝ᵥ x) := by
  let s := 1 / ((n : ℝ) + 1)
  let z := x + s • u
  have hzz : z ⬝ᵥ z = x ⬝ᵥ x + 2 * s * (u ⬝ᵥ x) + s ^ 2 := by
    dsimp [z]
    simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
      hu, smul_eq_mul, dotProduct_comm x u]
    ring
  have huz : u ⬝ᵥ z = u ⬝ᵥ x + s := by
    simp [z, dotProduct_add, dotProduct_smul, hu]
  change z ⬝ᵥ ((centralCutShape n u)⁻¹ *ᵥ z) = _
  rw [centralCutShape_inv n hn u hu]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_add,
    op_smul_eq_smul, smul_eq_mul, dotProduct_comm z u]
  rw [hzz, huz]
  dsimp [centralCutForm, s]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnzero : (n : ℝ) ≠ 0 := by linarith
  have hminus : (n : ℝ) - 1 ≠ 0 := by linarith
  have hplus : (n : ℝ) + 1 ≠ 0 := by linarith
  field_simp
  ring

/-- Matrix-form containment for every point in the cut half of the unit ball. -/
theorem centralCutShape_contains (n : ℕ) (hn : 2 ≤ n) (u x : Fin n → ℝ)
    (hu : u ⬝ᵥ u = 1) (hx : x ⬝ᵥ x ≤ 1) (hcut : u ⬝ᵥ x ≤ 0) :
    let z := x + (1 / ((n : ℝ) + 1)) • u
    z ⬝ᵥ ((centralCutShape n u)⁻¹ *ᵥ z) ≤ 1 := by
  dsimp only
  rw [centralCutShape_quadratic n hn u x hu]
  have hcs : (u ⬝ᵥ x) ^ 2 ≤ x ⬝ᵥ x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u x
    have h' : (u ⬝ᵥ x) ^ 2 ≤ (u ⬝ᵥ u) * (x ⬝ᵥ x) := by
      simpa only [dotProduct, pow_two] using h
    simpa only [hu, one_mul] using h'
  apply centralCutForm_le_one n _ _ (by exact_mod_cast hn) hx _ hcut
  nlinarith

/-- The determinant lemma identifies the scalar factor with the actual update. -/
theorem det_centralCutShape (n : ℕ) (hn : 2 ≤ n) (u : Fin n → ℝ)
    (hu : u ⬝ᵥ u = 1) : (centralCutShape n u).det = determinantFactor n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let a := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)
  let β := 2 / ((n : ℝ) + 1)
  have hd : (1 - β • Matrix.vecMulVec u u).det = 1 - β := by
    have h := Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) u (-β • u)
    simpa [← Matrix.vecMulVec_eq Unit, dotProduct_smul, hu, sub_eq_add_neg,
      neg_smul] using h
  change (a • (1 - β • Matrix.vecMulVec u u)).det = _
  rw [Matrix.det_smul, Fintype.card_fin, hd]
  have hfactor : a * (1 - β) = ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
    dsimp [a, β]
    have hplus : (n : ℝ) + 1 ≠ 0 := by linarith
    have hdiff : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  unfold determinantFactor
  calc
    _ = a ^ (n - 1) * (a * (1 - β)) := by
      nth_rewrite 1 [show n = (n - 1) + 1 by omega]
      rw [pow_succ]
      ring
    _ = _ := by rw [hfactor]

/-- A small uniform enlargement preserves a quantitative determinant shrink bound.
This is the margin available to a subsequent rational-rounding construction. -/
theorem enlarged_shrink_bound (n : ℕ) (hn : 2 ≤ n) (δ : ℝ) (hδ : 0 ≤ δ)
    (hδsmall : δ ≤ 1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) :
    (1 + δ) ^ n * Real.sqrt (determinantFactor n) ≤
      Real.exp (-1 / (4 * ((n : ℝ) + 1))) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : 0 < (n : ℝ) := by linarith
  have hplus : 0 < (n : ℝ) + 1 := by linarith
  have hbase : 0 < 1 + δ := by linarith
  have hsqrt := Real.sqrt_pos.mpr (determinantFactor_pos n hn)
  have hlogbase : Real.log (1 + δ) ≤ δ := by
    simpa using Real.log_le_sub_one_of_pos hbase
  have hlogshrink : Real.log (Real.sqrt (determinantFactor n)) ≤
      -1 / (2 * ((n : ℝ) + 1)) := by
    rw [Real.log_sqrt (le_of_lt (determinantFactor_pos n hn))]
    calc
      _ ≤ (-1 / ((n : ℝ) + 1)) / 2 :=
        div_le_div_of_nonneg_right (log_determinantFactor_le n hn) (by norm_num)
      _ = _ := by field_simp
  have hδmul : (n : ℝ) * δ ≤ 1 / (4 * ((n : ℝ) + 1)) := by
    calc
      _ ≤ (n : ℝ) * (1 / (4 * (n : ℝ) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hδsmall (le_of_lt hnp)
      _ = _ := by field_simp
  have hlogbound : Real.log ((1 + δ) ^ n * Real.sqrt (determinantFactor n)) ≤
      -1 / (4 * ((n : ℝ) + 1)) := by
    rw [Real.log_mul (ne_of_gt (pow_pos hbase n)) (ne_of_gt hsqrt), Real.log_pow]
    calc
      _ ≤ (n : ℝ) * δ + -1 / (2 * ((n : ℝ) + 1)) :=
        add_le_add (mul_le_mul_of_nonneg_left hlogbase (le_of_lt hnp)) hlogshrink
      _ ≤ 1 / (4 * ((n : ℝ) + 1)) + -1 / (2 * ((n : ℝ) + 1)) :=
        add_le_add hδmul (le_refl _)
      _ = _ := by field_simp; ring
  simpa only [Real.exp_log (mul_pos (pow_pos hbase n) hsqrt)] using
    Real.exp_le_exp.mpr hlogbound

/-- Iterating the determinant bound gives geometric contraction. -/
theorem iterated_shrink_bound (n : ℕ) (v : ℕ → ℝ)
    (hstep : ∀ k, v (k + 1) ≤ Real.exp (-1 / (4 * ((n : ℝ) + 1))) * v k)
    (k : ℕ) :
    v k ≤ Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1))) * v 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      calc
        _ ≤ Real.exp (-1 / (4 * ((n : ℝ) + 1))) * v k := hstep k
        _ ≤ Real.exp (-1 / (4 * ((n : ℝ) + 1))) *
            (Real.exp (-(k : ℝ) / (4 * ((n : ℝ) + 1))) * v 0) :=
          mul_le_mul_of_nonneg_left ih (le_of_lt (Real.exp_pos _))
        _ = _ := by
          rw [← mul_assoc, ← Real.exp_add]
          congr 2
          push_cast
          ring

end EdgeSublinearMWIS.Main.GLS.EllipsoidStep
end


-- Solutions.GLSEllipsoidRounding
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidRounding.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-!
Internal shape-rounding lemmas. Entrywise rounding needs a diagonal enlargement:
entrywise inequalities alone do not imply containment of ellipsoids.
-/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidRounding

open Matrix

/-- Symmetry permits exchanging the arguments of the associated bilinear form. -/
theorem symmetric_form {ι : Type} [Fintype ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (u v : ι → ℝ) :
    u ⬝ᵥ (A *ᵥ v) = v ⬝ᵥ (A *ᵥ u) := by
  have ht : Aᵀ = A := (Matrix.isHermitian_iff_isSymm.mp hA).eq
  rw [dotProduct_mulVec, ← Matrix.mulVec_transpose, ht, dotProduct_comm]

/-- Uniform entrywise error controls the error in every quadratic form. -/
theorem quadratic_error_bound {n : ℕ} (E : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (hE : ∀ i j, |E i j| ≤ ε) (x : Fin n → ℝ) :
    |x ⬝ᵥ (E *ᵥ x)| ≤ (n : ℝ) * ε * (x ⬝ᵥ x) := by
  have hcs : (∑ i, |x i|) ^ 2 ≤ (n : ℝ) * (x ⬝ᵥ x) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun _ : Fin n => (1 : ℝ)) (fun i => |x i|)
    simpa [dotProduct, sq_abs, pow_two] using h
  calc
    _ = |∑ i, ∑ j, x i * E i j * x j| := by
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
    _ ≤ ∑ i, ∑ j, |x i * E i j * x j| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, ε * |x i| * |x j| := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      simp only [abs_mul]
      calc
        _ ≤ |x i| * ε * |x j| :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hE i j) (abs_nonneg _)) (abs_nonneg _)
        _ = _ := by ring
    _ = ε * (∑ i, |x i|) ^ 2 := by
      simp only [Finset.mul_sum, Finset.sum_mul, pow_two]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ ≤ ε * ((n : ℝ) * (x ⬝ᵥ x)) := mul_le_mul_of_nonneg_left hcs hε
    _ = _ := by ring

/-- Quadratic-form domination preserves positive definiteness. -/
theorem posDef_of_quadratic_le {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.IsHermitian)
    (hAB : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ (B *ᵥ x)) : B.PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hB
  intro x hx
  have hpos : 0 < x ⬝ᵥ (A *ᵥ x) := by
    simpa using hA.dotProduct_mulVec_pos hx
  simpa using hpos.trans_le (hAB x)

/-- Completing the square gives a variational upper bound for the inverse form. -/
theorem inverse_variational_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (x y : ι → ℝ) :
    2 * (x ⬝ᵥ y) - y ⬝ᵥ (A *ᵥ y) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hcancel : A *ᵥ (A⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hnonneg : 0 ≤ (y - A⁻¹ *ᵥ x) ⬝ᵥ (A *ᵥ (y - A⁻¹ *ᵥ x)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (y - A⁻¹ *ᵥ x)
  rw [Matrix.mulVec_sub, hcancel, sub_dotProduct, dotProduct_sub,
    dotProduct_sub, symmetric_form hA.1 (A⁻¹ *ᵥ x) y, hcancel,
    dotProduct_comm y x, dotProduct_comm (A⁻¹ *ᵥ x) x] at hnonneg
  linarith

/-- Enlarging a positive definite shape decreases its inverse quadratic form. -/
theorem inverse_quadratic_antitone {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef)
    (hAB : ∀ y, y ⬝ᵥ (A *ᵥ y) ≤ y ⬝ᵥ (B *ᵥ y)) (x : ι → ℝ) :
    x ⬝ᵥ (B⁻¹ *ᵥ x) ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
  have hcancel : B *ᵥ (B⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B
      ((Matrix.isUnit_iff_isUnit_det B).mp hB.isUnit), Matrix.one_mulVec]
  have hvar := inverse_variational_bound hA x (B⁻¹ *ᵥ x)
  have hle := hAB (B⁻¹ *ᵥ x)
  rw [hcancel, dotProduct_comm (B⁻¹ *ᵥ x) x] at hle
  linarith





/-- The diagonal allowance dominates all entrywise rounding errors. -/
theorem enlargement_sandwich {n : ℕ} (A R : Matrix (Fin n) (Fin n) ℝ)
    (ε : ℝ) (hε : 0 ≤ ε) (herr : ∀ i j, |R i j - A i j| ≤ ε)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (A *ᵥ x) ≤ x ⬝ᵥ ((R + ((n : ℝ) * ε) • 1) *ᵥ x) ∧
      x ⬝ᵥ ((R + ((n : ℝ) * ε) • 1) *ᵥ x) ≤
        x ⬝ᵥ (A *ᵥ x) + 2 * (n : ℝ) * ε * (x ⬝ᵥ x) := by
  have h := quadratic_error_bound (R - A) ε hε herr x
  rw [Matrix.sub_mulVec, dotProduct_sub] at h
  have hh := abs_le.mp h
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  constructor <;> linarith [hh.1, hh.2]

/-- Entrywise rational rounding with a diagonal allowance bounds every form. -/
theorem roundedShape_sandwich {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (D : ℕ) (hD : 0 < D) (x : Fin n → ℝ) :
    x ⬝ᵥ (realShape A *ᵥ x) ≤ x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ∧
      x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ≤
        x ⬝ᵥ (realShape A *ᵥ x) + (2 * (n : ℝ) / D) * (x ⬝ᵥ x) := by
  let R : Matrix (Fin n) (Fin n) ℝ :=
    fun i j => (RationalRounding.roundDown (A i j) D : ℝ)
  have herr : ∀ i j, |R i j - realShape A i j| ≤ 1 / (D : ℝ) := by
    intro i j
    have h := RationalRounding.roundDown_error (A i j) D hD
    dsimp [R, realShape]
    rw [abs_of_nonpos (by linarith [h.1])]
    linarith [h.2]
  have hid : realShape (roundedShape A D) = R + ((n : ℝ) * (1 / D)) • 1 := by
    ext i j
    change ((RationalRounding.roundDown (A i j) D +
      ((n : ℚ) / D) * (if i = j then 1 else 0) : ℚ) : ℝ) =
      (RationalRounding.roundDown (A i j) D : ℝ) +
        ((n : ℝ) * (1 / D)) * (if i = j then 1 else 0)
    split_ifs <;> simp [div_eq_mul_inv]
  rw [hid]
  simpa only [mul_one_div] using
    enlargement_sandwich (realShape A) R (1 / D) (by positivity) herr x

/-- Rounding a symmetric rational matrix preserves symmetry. -/
theorem roundedShape_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : A.IsSymm) (D : ℕ) : (realShape (roundedShape A D)).IsHermitian := by
  rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
  intro i j
  simp [realShape, roundedShape, hA.apply i j, Matrix.one_apply, eq_comm]

/-- The enlarged rounded shape remains positive definite. -/
theorem roundedShape_posDef {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : (realShape A).PosDef) (D : ℕ) (hD : 0 < D) :
    (realShape (roundedShape A D)).PosDef := by
  have hsym : A.IsSymm := by
    apply Matrix.IsSymm.ext
    intro i j
    have h := (Matrix.isHermitian_iff_isSymm.mp hA.1).apply i j
    dsimp [realShape] at h
    exact_mod_cast h
  exact posDef_of_quadratic_le hA (roundedShape_isHermitian A hsym D)
    (fun x => (roundedShape_sandwich A D hD x).1)

/-- Every point of the original ellipsoid stays in the enlarged rounded one. -/
theorem roundedShape_contains {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (hA : (realShape A).PosDef) (D : ℕ) (hD : 0 < D) (x : Fin n → ℝ)
    (hx : x ⬝ᵥ ((realShape A)⁻¹ *ᵥ x) ≤ 1) :
    x ⬝ᵥ ((realShape (roundedShape A D))⁻¹ *ᵥ x) ≤ 1 :=
  (inverse_quadratic_antitone hA (roundedShape_posDef A hA D hD)
    (fun y => (roundedShape_sandwich A D hD y).1) x).trans hx

/-- A known lower eigenvalue bound turns the additive error into relative error. -/
theorem roundedShape_relative_bound {n : ℕ} (A : Matrix (Fin n) (Fin n) ℚ)
    (D : ℕ) (hD : 0 < D) (lowerBound η : ℝ) (hη : 0 ≤ η)
    (hlower : ∀ x : Fin n → ℝ, lowerBound * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x))
    (hprecision : 2 * (n : ℝ) / D ≤ η * lowerBound) (x : Fin n → ℝ) :
    x ⬝ᵥ (realShape (roundedShape A D) *ᵥ x) ≤
      (1 + η) * (x ⬝ᵥ (realShape A *ᵥ x)) := by
  have hxx : 0 ≤ x ⬝ᵥ x := by
    simpa using dotProduct_star_self_nonneg x
  have herror := mul_le_mul_of_nonneg_right hprecision hxx
  have hrelative := mul_le_mul_of_nonneg_left (hlower x) hη
  have hround := (roundedShape_sandwich A D hD x).2
  nlinarith only [herror, hrelative, hround]

/-- The inverse of a nonzero scalar enlargement is the reciprocal enlargement. -/
theorem inverse_smul {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (k : ℝ) (hk : k ≠ 0) :
    (k • A)⁻¹ = k⁻¹ • A⁻¹ := by
  apply Matrix.inv_eq_right_inv
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit),
    inv_mul_cancel₀ hk, one_smul]

/-- A lower shape bound supplies an upper bound for its inverse quadratic form. -/
theorem inverse_form_upper_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (lowerBound : ℝ) (hl : 0 < lowerBound)
    (hbound : ∀ x, lowerBound * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x)) (x : ι → ℝ) :
    x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ lowerBound⁻¹ * (x ⬝ᵥ x) := by
  have hI : (1 : Matrix ι ι ℝ).PosDef := Matrix.PosDef.one
  have hlI : (lowerBound • (1 : Matrix ι ι ℝ)).PosDef := hI.smul hl
  have horder : ∀ y, y ⬝ᵥ ((lowerBound • (1 : Matrix ι ι ℝ)) *ᵥ y) ≤
      y ⬝ᵥ (A *ᵥ y) := by
    intro y
    simpa only [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
      smul_eq_mul] using hbound y
  have h := inverse_quadratic_antitone hlI hA horder x
  rw [inverse_smul hI lowerBound (ne_of_gt hl)] at h
  simpa only [inv_one, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_smul, smul_eq_mul] using h

/-- A small center displacement can be absorbed by a scalar shape enlargement. -/
theorem center_displacement_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (η : ℝ) (hη : 0 < η)
    (x e : ι → ℝ) (hx : x ⬝ᵥ (A *ᵥ x) ≤ 1)
    (he : e ⬝ᵥ (A *ᵥ e) ≤ η ^ 2) :
    (x + e) ⬝ᵥ (A *ᵥ (x + e)) ≤ (1 + η) ^ 2 := by
  have hnonneg : 0 ≤ (η • x - e) ⬝ᵥ (A *ᵥ (η • x - e)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (η • x - e)
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
    dotProduct_sub, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    symmetric_form hA.1 e x] at hnonneg
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    symmetric_form hA.1 e x]
  have hb₁ := mul_le_mul_of_nonneg_left hx (show 0 ≤ η ^ 2 + η by positivity)
  have hb₂ := mul_le_mul_of_nonneg_left he (show 0 ≤ 1 + η by positivity)
  nlinarith only [hnonneg, hb₁, hb₂, hη]

/-- A rounded center preserves containment after the quantified enlargement. -/
theorem enlargedShape_contains_displaced {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (η : ℝ) (hη : 0 < η)
    (x e : ι → ℝ) (hx : x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ 1)
    (he : e ⬝ᵥ (A⁻¹ *ᵥ e) ≤ η ^ 2) :
    (x + e) ⬝ᵥ ((((1 + η) ^ 2) • A)⁻¹ *ᵥ (x + e)) ≤ 1 := by
  have hk : 0 < (1 + η) ^ 2 := by positivity
  rw [inverse_smul hA _ (ne_of_gt hk), Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul]
  calc
    _ ≤ ((1 + η) ^ 2)⁻¹ * (1 + η) ^ 2 :=
      mul_le_mul_of_nonneg_left (center_displacement_bound hA.inv η hη x e hx he)
        (inv_nonneg.mpr (le_of_lt hk))
    _ = 1 := inv_mul_cancel₀ (ne_of_gt hk)

/-- Grid rounding of the center is small in the inverse-shape metric. -/
theorem roundedCenter_error {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.PosDef) (lowerBound : ℝ) (hl : 0 < lowerBound)
    (hbound : ∀ x, lowerBound * (x ⬝ᵥ x) ≤ x ⬝ᵥ (A *ᵥ x))
    (c : Fin n → ℚ) (D : ℕ) (hD : 0 < D) :
    let e : Fin n → ℝ := fun i => (c i : ℝ) - RationalRounding.roundDown (c i) D
    e ⬝ᵥ (A⁻¹ *ᵥ e) ≤ lowerBound⁻¹ * ((n : ℝ) * (1 / D) ^ 2) := by
  dsimp only
  apply (inverse_form_upper_bound hA lowerBound hl hbound _).trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (le_of_lt hl))
  simpa only [dotProduct, ← pow_two] using
    RationalRounding.roundDown_vector_error n c D hD

end EdgeSublinearMWIS.Main.GLS.EllipsoidRounding
end


-- Solutions.GLSEllipsoidBounds
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidBounds.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Internal conditioning and precision bounds for general central-cut shapes. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidBounds

open Matrix EllipsoidRounding

/-- Cauchy–Schwarz for the bilinear form of a positive definite real matrix. -/
theorem form_cauchy_schwarz {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosDef) (a x : ι → ℝ) (ha : a ≠ 0) :
    (x ⬝ᵥ (A *ᵥ a)) ^ 2 ≤ (a ⬝ᵥ (A *ᵥ a)) * (x ⬝ᵥ (A *ᵥ x)) := by
  let q := a ⬝ᵥ (A *ᵥ a)
  let t := x ⬝ᵥ (A *ᵥ a)
  have hq : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
  have hnonneg : 0 ≤ (q • x - t • a) ⬝ᵥ (A *ᵥ (q • x - t • a)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (q • x - t • a)
  have hid : (q • x - t • a) ⬝ᵥ (A *ᵥ (q • x - t • a)) =
      q * (q * (x ⬝ᵥ (A *ᵥ x)) - t ^ 2) := by
    simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, sub_dotProduct,
      dotProduct_sub, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      symmetric_form hA.1 a x]
    dsimp [q, t]
    ring
  rw [hid] at hnonneg
  have h := nonneg_of_mul_nonneg_right hnonneg hq
  change t ^ 2 ≤ q * (x ⬝ᵥ (A *ᵥ x))
  linarith





/-- Casting commutes with the rational shape update. -/
theorem realShape_cutShape (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    (a : Fin n → ℚ) :
    realShape (cutShape n A a) = realCutShape n (realShape A) (fun i => (a i : ℝ)) := by
  ext i j
  simp [realShape, cutShape, realCutShape, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.vecMulVec, Matrix.mulVec, dotProduct, Rat.cast_sum, smul_eq_mul]

/-- A central cut changes every shape eigenvalue by controlled multiplicative factors. -/
theorem realCutShape_sandwich (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a x : Fin n → ℝ)
    (ha : a ≠ 0) :
    ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 * (x ⬝ᵥ (A *ᵥ x)) ≤
      x ⬝ᵥ (realCutShape n A a *ᵥ x) ∧
    x ⬝ᵥ (realCutShape n A a *ᵥ x) ≤
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) * (x ⬝ᵥ (A *ᵥ x)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let q := a ⬝ᵥ (A *ᵥ a)
  let t := x ⬝ᵥ (A *ᵥ a)
  let α := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)
  let β := 2 / ((n : ℝ) + 1)
  have hq : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
  have hα : 0 < α := by dsimp [α]; apply div_pos <;> nlinarith
  have hβ : 0 ≤ β := by dsimp [β]; positivity
  have hcs : t ^ 2 ≤ q * (x ⬝ᵥ (A *ᵥ x)) := form_cauchy_schwarz hA a x ha
  have hcs' : t ^ 2 / q ≤ x ⬝ᵥ (A *ᵥ x) := (div_le_iff₀ hq).mpr (by nlinarith)
  have hterm : 0 ≤ β * (t ^ 2 / q) := by positivity
  have htermUpper := mul_le_mul_of_nonneg_left hcs' hβ
  have hid : x ⬝ᵥ (realCutShape n A a *ᵥ x) =
      α * ((x ⬝ᵥ (A *ᵥ x)) - β * (t ^ 2 / q)) := by
    simp only [realCutShape, Matrix.smul_mulVec, Matrix.sub_mulVec,
      Matrix.vecMulVec_mulVec, dotProduct_smul, dotProduct_sub,
      smul_eq_mul]
    dsimp [α, β, q, t]
    simp only [dotProduct_comm (A *ᵥ a) x, div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  have hfactor : α * (1 - β) = ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
    dsimp [α, β]
    have hp : (n : ℝ) + 1 ≠ 0 := by linarith
    have hd : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  rw [hid, ← hfactor]
  constructor
  · have h := mul_le_mul_of_nonneg_left htermUpper (le_of_lt hα)
    nlinarith only [h]
  · have h := mul_nonneg (le_of_lt hα) hterm
    nlinarith only [h]

/-- Every general central-cut shape remains positive definite. -/
theorem realCutShape_posDef (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a : Fin n → ℝ)
    (ha : a ≠ 0) : (realCutShape n A a).PosDef := by
  have hsym : (realCutShape n A a).IsHermitian := by
    rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm.ext_iff]
    intro i j
    have h := (Matrix.isHermitian_iff_isSymm.mp hA.1).apply i j
    simp [realCutShape, Matrix.smul_apply, Matrix.sub_apply, Matrix.vecMulVec,
      smul_eq_mul, h, mul_comm]
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hsym
  intro x hx
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by positivity
  have hxx : 0 < x ⬝ᵥ (A *ᵥ x) := by simpa using hA.dotProduct_mulVec_pos hx
  simpa using (mul_pos hp hxx).trans_le (realCutShape_sandwich n hn A hA a x ha).1

/-- The general shape update has an explicit inverse, without a matrix square root. -/
theorem realCutShape_inverse (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a : Fin n → ℝ)
    (ha : a ≠ 0) :
    (realCutShape n A a)⁻¹ =
      (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) •
        (A⁻¹ + (2 / (((n : ℝ) - 1) * (a ⬝ᵥ (A *ᵥ a)))) •
          Matrix.vecMulVec a a) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnzero : (n : ℝ) ≠ 0 := by linarith
  have hminus : (n : ℝ) - 1 ≠ 0 := by linarith
  have hplus : (n : ℝ) + 1 ≠ 0 := by linarith
  have hdiff : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
  have hq : a ⬝ᵥ (A *ᵥ a) ≠ 0 := by
    have hp : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
    exact ne_of_gt hp
  have hAA : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A
    ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit)
  have hrow : (A *ᵥ a) ᵥ* A⁻¹ = a := by
    rw [Matrix.vecMul_mulVec, (Matrix.isHermitian_iff_isSymm.mp hA.1).eq,
      hAA, Matrix.vecMul_one]
  have hcross : Matrix.vecMulVec (A *ᵥ a) (A *ᵥ a) * Matrix.vecMulVec a a =
      (a ⬝ᵥ (A *ᵥ a)) • Matrix.vecMulVec (A *ᵥ a) a := by
    rw [Matrix.vecMulVec_mul_vecMulVec, dotProduct_comm]
    ext i j
    simp [Matrix.vecMulVec, smul_eq_mul, mul_assoc, mul_comm, mul_left_comm]
  apply Matrix.inv_eq_right_inv
  unfold realCutShape
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hc : (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) *
      ((n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)) = 1 := by field_simp
  rw [hc, one_smul]
  simp only [mul_add, sub_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hAA, hcross, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hrow]
  simp only [smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

/-- The general update has the same determinant factor as the normalized update. -/
theorem det_realCutShape (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a : Fin n → ℝ)
    (ha : a ≠ 0) :
    (realCutShape n A a).det = A.det * EllipsoidStep.determinantFactor n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  let q := a ⬝ᵥ (A *ᵥ a)
  let α := (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1)
  let β := 2 / ((n : ℝ) + 1)
  have hq : q ≠ 0 := by
    have hp : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
    exact ne_of_gt hp
  have hfactor : A - (β / q) • Matrix.vecMulVec (A *ᵥ a) (A *ᵥ a) =
      A * (1 - (β / q) • Matrix.vecMulVec a (A *ᵥ a)) := by
    rw [mul_sub, Matrix.mul_one, Matrix.mul_smul, Matrix.mul_vecMulVec]
  have hdet : (1 - (β / q) • Matrix.vecMulVec a (A *ᵥ a)).det = 1 - β := by
    have h := Matrix.det_one_add_replicateCol_mul_replicateRow
      (ι := Unit) a (-(β / q) • (A *ᵥ a))
    have hd : a ⬝ᵥ (-(β / q) • (A *ᵥ a)) = -β := by
      rw [dotProduct_smul]
      change -(β / q) * q = -β
      field_simp
    have hd' : (-(β / q) • (A *ᵥ a)) ⬝ᵥ a = -β := by
      rw [dotProduct_comm]
      exact hd
    rw [hd'] at h
    simpa [← Matrix.vecMulVec_eq Unit, sub_eq_add_neg, neg_smul] using h
  have hform : realCutShape n A a =
      α • (A - (β / q) • Matrix.vecMulVec (A *ᵥ a) (A *ᵥ a)) := by
    dsimp [realCutShape, α, β, q]
    congr 2
    congr 1
    simp only [div_eq_mul_inv, _root_.mul_inv_rev]
    ring
  rw [hform, Matrix.det_smul, Fintype.card_fin, hfactor, Matrix.det_mul, hdet]
  have hαβ : α * (1 - β) = ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
    dsimp [α, β]
    have hp : (n : ℝ) + 1 ≠ 0 := by linarith
    have hd : (n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    field_simp
    ring
  unfold EllipsoidStep.determinantFactor
  calc
    _ = A.det * (α ^ (n - 1) * (α * (1 - β))) := by
      nth_rewrite 1 [show n = (n - 1) + 1 by omega]
      rw [pow_succ]
      ring
    _ = _ := by rw [hαβ]

/-- The exact center displacement puts the inverse form in normalized coordinates. -/
theorem realCutShape_quadratic (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a x : Fin n → ℝ)
    (ha : a ≠ 0) :
    let q := a ⬝ᵥ (A *ᵥ a)
    let z := x + (1 / (((n : ℝ) + 1) * Real.sqrt q)) • (A *ᵥ a)
    z ⬝ᵥ ((realCutShape n A a)⁻¹ *ᵥ z) =
      EllipsoidStep.centralCutForm n (x ⬝ᵥ (A⁻¹ *ᵥ x))
        ((a ⬝ᵥ x) / Real.sqrt q) := by
  let q := a ⬝ᵥ (A *ᵥ a)
  let s := 1 / (((n : ℝ) + 1) * Real.sqrt q)
  let z := x + s • (A *ᵥ a)
  have hq : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
  have hc : A⁻¹ *ᵥ (A *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hzz : z ⬝ᵥ (A⁻¹ *ᵥ z) =
      x ⬝ᵥ (A⁻¹ *ᵥ x) + 2 * s * (a ⬝ᵥ x) + s ^ 2 * q := by
    dsimp [z]
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, hc, add_dotProduct,
      dotProduct_add, dotProduct_smul, smul_dotProduct, smul_eq_mul,
      symmetric_form hA.inv.1 (A *ᵥ a) x, dotProduct_comm x a,
      dotProduct_comm (A *ᵥ a) a]
    dsimp [q]
    ring
  have haz : a ⬝ᵥ z = a ⬝ᵥ x + s * q := by
    simp [z, q, dotProduct_add, dotProduct_smul]
  change z ⬝ᵥ ((realCutShape n A a)⁻¹ *ᵥ z) = _
  rw [realCutShape_inverse n hn A hA a ha]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
    dotProduct_smul, dotProduct_add, smul_eq_mul, dotProduct_comm z a]
  rw [hzz, haz]
  simp only [op_smul_eq_smul, smul_eq_mul]
  change (((n : ℝ) ^ 2 - 1) / (n : ℝ) ^ 2) *
    ((x ⬝ᵥ (A⁻¹ *ᵥ x) + 2 * s * (a ⬝ᵥ x) + s ^ 2 * q) +
      (2 / (((n : ℝ) - 1) * q)) * (((a ⬝ᵥ x) + s * q) * ((a ⬝ᵥ x) + s * q))) = _
  dsimp [s, EllipsoidStep.centralCutForm]
  generalize ht : Real.sqrt q = t
  have htpos : 0 < t := ht ▸ Real.sqrt_pos.mpr hq
  have htsq : t ^ 2 = q := by rw [← ht, Real.sq_sqrt (le_of_lt hq)]
  rw [← htsq]
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (n : ℝ) ≠ 0 := by linarith
  have hnp : (n : ℝ) + 1 ≠ 0 := by linarith
  have hnm : (n : ℝ) - 1 ≠ 0 := by linarith
  have htz : t ≠ 0 := ne_of_gt htpos
  field_simp
  ring

/-- Containment for a central cut of an arbitrary positive definite ellipsoid. -/
theorem realCutShape_contains (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a x : Fin n → ℝ)
    (ha : a ≠ 0) (hx : x ⬝ᵥ (A⁻¹ *ᵥ x) ≤ 1) (hcut : a ⬝ᵥ x ≤ 0) :
    let q := a ⬝ᵥ (A *ᵥ a)
    let z := x + (1 / (((n : ℝ) + 1) * Real.sqrt q)) • (A *ᵥ a)
    z ⬝ᵥ ((realCutShape n A a)⁻¹ *ᵥ z) ≤ 1 := by
  dsimp only
  rw [realCutShape_quadratic n hn A hA a x ha]
  let q := a ⬝ᵥ (A *ᵥ a)
  have hq : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hc : A⁻¹ *ᵥ (A *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  have hav : A *ᵥ a ≠ 0 := by
    intro h
    have h' := hc
    rw [h, Matrix.mulVec_zero] at h'
    exact ha h'.symm
  have hcs := form_cauchy_schwarz hA.inv (A *ᵥ a) x hav
  rw [hc, dotProduct_comm x a, dotProduct_comm (A *ᵥ a) a] at hcs
  have hcs' : ((a ⬝ᵥ x) / Real.sqrt q) ^ 2 ≤ x ⬝ᵥ (A⁻¹ *ᵥ x) := by
    rw [div_pow, Real.sq_sqrt (le_of_lt hq)]
    apply (div_le_iff₀ hq).mpr
    simpa [q, mul_comm] using hcs
  have ht : -1 ≤ (a ⬝ᵥ x) / Real.sqrt q := by nlinarith
  exact EllipsoidStep.centralCutForm_le_one n _ _ (by exact_mod_cast hn)
    hx ht (div_nonpos_of_nonpos_of_nonneg hcut (le_of_lt hs))

/-- The computable rational shape update followed by grid rounding is positive definite. -/
theorem roundedCutShape_posDef (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a : Fin n → ℚ) (ha : (fun i => (a i : ℝ)) ≠ 0) (D : ℕ) (hD : 0 < D) :
    (realShape (roundedShape (cutShape n A a) D)).PosDef := by
  apply roundedShape_posDef _ _ D hD
  rw [realShape_cutShape]
  exact realCutShape_posDef n hn (realShape A) hA _ ha

/-- Shape rounding after a central cut preserves containment, at the exact new center.
Approximating that center requires the separate displacement bound. -/
theorem roundedCutShape_contains (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a : Fin n → ℚ) (ha : (fun i => (a i : ℝ)) ≠ 0) (D : ℕ) (hD : 0 < D)
    (x : Fin n → ℝ) (hx : x ⬝ᵥ ((realShape A)⁻¹ *ᵥ x) ≤ 1)
    (hcut : (fun i => (a i : ℝ)) ⬝ᵥ x ≤ 0) :
    let ar : Fin n → ℝ := fun i => (a i : ℝ)
    let q := ar ⬝ᵥ (realShape A *ᵥ ar)
    let z := x + (1 / (((n : ℝ) + 1) * Real.sqrt q)) • (realShape A *ᵥ ar)
    z ⬝ᵥ ((realShape (roundedShape (cutShape n A a) D))⁻¹ *ᵥ z) ≤ 1 := by
  have hQ : (realShape (cutShape n A a)).PosDef := by
    rw [realShape_cutShape]
    exact realCutShape_posDef n hn (realShape A) hA _ ha
  apply roundedShape_contains _ hQ D hD
  rw [realShape_cutShape]
  exact realCutShape_contains n hn (realShape A) hA _ x ha hx hcut

/-- Coarse conditioning bounds, convenient for a uniform precision schedule. -/
theorem realCutShape_coarse_bounds (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a x : Fin n → ℝ)
    (ha : a ≠ 0) :
    (1 / 4 : ℝ) * (x ⬝ᵥ (A *ᵥ x)) ≤ x ⬝ᵥ (realCutShape n A a *ᵥ x) ∧
      x ⬝ᵥ (realCutShape n A a *ᵥ x) ≤ 2 * (x ⬝ᵥ (A *ᵥ x)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hxx : 0 ≤ x ⬝ᵥ (A *ᵥ x) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg x
  have hp : 0 < (n : ℝ) + 1 := by linarith
  have hd : 0 < (n : ℝ) ^ 2 - 1 := by nlinarith
  have hratio : (1 / 2 : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) :=
    (le_div_iff₀ hp).mpr (by linarith)
  have hlo : (1 / 4 : ℝ) ≤ ((n : ℝ) / ((n : ℝ) + 1)) ^ 2 := by
    nlinarith
  have hhi : (n : ℝ) ^ 2 / ((n : ℝ) ^ 2 - 1) ≤ 2 :=
    (div_le_iff₀ hd).mpr (by nlinarith)
  have h := realCutShape_sandwich n hn A hA a x ha
  exact ⟨(mul_le_mul_of_nonneg_right hlo hxx).trans h.1,
    h.2.trans (mul_le_mul_of_nonneg_right hhi hxx)⟩

/-- Lower and upper shape bounds propagate through any sequence of rounded updates.
The hypotheses describe the actual form bounds that each update must establish. -/
theorem iterated_conditioning {ι : Type} [Fintype ι]
    (Q : ℕ → Matrix ι ι ℝ) (r R : ℝ)
    (hinit : ∀ x, r * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q 0 *ᵥ x) ∧
      x ⬝ᵥ (Q 0 *ᵥ x) ≤ R * (x ⬝ᵥ x))
    (hstep : ∀ k x, (1 / 4 : ℝ) * (x ⬝ᵥ (Q k *ᵥ x)) ≤
      x ⬝ᵥ (Q (k + 1) *ᵥ x) ∧
      x ⬝ᵥ (Q (k + 1) *ᵥ x) ≤ 4 * (x ⬝ᵥ (Q k *ᵥ x)))
    (k : ℕ) (x : ι → ℝ) :
    (r * (1 / 4 : ℝ) ^ k) * (x ⬝ᵥ x) ≤ x ⬝ᵥ (Q k *ᵥ x) ∧
      x ⬝ᵥ (Q k *ᵥ x) ≤ (R * 4 ^ k) * (x ⬝ᵥ x) := by
  induction k with
  | zero => simpa using hinit x
  | succ k ih =>
      have hs := hstep k x
      constructor
      · calc
          _ = (1 / 4 : ℝ) * ((r * (1 / 4 : ℝ) ^ k) * (x ⬝ᵥ x)) := by
            rw [pow_succ]; ring
          _ ≤ (1 / 4 : ℝ) * (x ⬝ᵥ (Q k *ᵥ x)) :=
            mul_le_mul_of_nonneg_left ih.1 (by norm_num)
          _ ≤ _ := hs.1
      · calc
          _ ≤ 4 * (x ⬝ᵥ (Q k *ᵥ x)) := hs.2
          _ ≤ 4 * ((R * 4 ^ k) * (x ⬝ᵥ x)) :=
            mul_le_mul_of_nonneg_left ih.2 (by norm_num)
          _ = _ := by rw [pow_succ]; ring

/-- An exponentially fine dyadic grid has a linearly sized denominator. -/
theorem dyadic_precision_size (lowerExponent errorExponent n : ℕ) :
    Nat.size (2 ^ (lowerExponent + errorExponent + n + 1)) =
      lowerExponent + errorExponent + n + 2 := by
  rw [Nat.size_pow]

/-- A concrete dyadic denominator suffices for relative shape error.
The required bit precision is linear in the conditioning exponent and dimension. -/
theorem dyadic_shape_precision (l s n : ℕ) :
    2 * (n : ℝ) / (2 : ℝ) ^ (l + s + n + 1) ≤
      ((2 : ℝ) ^ s)⁻¹ * ((2 : ℝ) ^ l)⁻¹ := by
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hpow : (0 : ℝ) < 2 ^ (l + s + n + 1) := by positivity
  apply (div_le_iff₀ hpow).mpr
  simp only [pow_add, pow_one]
  have hl : (2 : ℝ) ^ l ≠ 0 := by positivity
  have hs : (2 : ℝ) ^ s ≠ 0 := by positivity
  field_simp
  nlinarith

end EdgeSublinearMWIS.Main.GLS.EllipsoidBounds
end


-- Solutions.GLSEllipsoidCenter
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidCenter.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Computable center updates and their error in the new ellipsoid's metric. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidCenter

open Matrix EllipsoidRounding EllipsoidBounds
open EdgeSublinearMWIS.Main.GLS.Cast

/-- The inverse-form length of the direction in which the center is moved. -/
theorem cut_direction_form (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a : Fin n → ℝ)
    (ha : a ≠ 0) :
    (A *ᵥ a) ⬝ᵥ ((realCutShape n A a)⁻¹ *ᵥ (A *ᵥ a)) =
      (((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * (a ⬝ᵥ (A *ᵥ a)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (n : ℝ) ≠ 0 := by linarith
  have hnm : (n : ℝ) - 1 ≠ 0 := by linarith
  have hq : a ⬝ᵥ (A *ᵥ a) ≠ 0 := by
    have hp : 0 < a ⬝ᵥ (A *ᵥ a) := by simpa using hA.dotProduct_mulVec_pos ha
    exact ne_of_gt hp
  have hc : A⁻¹ *ᵥ (A *ᵥ a) = a := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A
      ((Matrix.isUnit_iff_isUnit_det A).mp hA.isUnit), Matrix.one_mulVec]
  rw [realCutShape_inverse n hn A hA a ha]
  simp only [Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.vecMulVec_mulVec,
    hc, dotProduct_smul, dotProduct_add, smul_eq_mul,
    op_smul_eq_smul, dotProduct_comm (A *ᵥ a) a]
  field_simp
  ring

/-- The exact error caused by replacing the square root in the center update. -/
theorem center_approximation_form (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a : Fin n → ℝ)
    (ha : a ≠ 0) (r : ℝ) (hr : 0 < r) :
    let q := a ⬝ᵥ (A *ᵥ a)
    let e := (1 / (((n : ℝ) + 1) * r) -
      1 / (((n : ℝ) + 1) * Real.sqrt q)) • (A *ᵥ a)
    e ⬝ᵥ ((realCutShape n A a)⁻¹ *ᵥ e) =
      ((r - Real.sqrt q) / ((n : ℝ) * r)) ^ 2 := by
  let q := a ⬝ᵥ (A *ᵥ a)
  have hq : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hnz : (n : ℝ) ≠ 0 := by linarith
  have hnp : (n : ℝ) + 1 ≠ 0 := by linarith
  have hrz : r ≠ 0 := ne_of_gt hr
  dsimp only
  simp only [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [cut_direction_form n hn A hA a ha]
  change _ = ((r - Real.sqrt q) / ((n : ℝ) * r)) ^ 2
  generalize ht : Real.sqrt q = t
  have htpos : 0 < t := ht ▸ Real.sqrt_pos.mpr hq
  have htsq : t ^ 2 = q := by rw [← ht, Real.sq_sqrt (le_of_lt hq)]
  change (1 / (((n : ℝ) + 1) * r) - 1 / (((n : ℝ) + 1) * t)) *
    ((1 / (((n : ℝ) + 1) * r) - 1 / (((n : ℝ) + 1) * t)) *
      ((((n : ℝ) + 1) ^ 2 / (n : ℝ) ^ 2) * q)) = _
  rw [← htsq]
  have htz : t ≠ 0 := ne_of_gt htpos
  field_simp
  ring





/-- The scalar square-root approximation bounds the inverse-form center error. -/
theorem center_approximation_error (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef) (a : Fin n → ℝ)
    (ha : a ≠ 0) (r ε : ℝ)
    (hr : Real.sqrt (a ⬝ᵥ (A *ᵥ a)) ≤ r)
    (herr : r - Real.sqrt (a ⬝ᵥ (A *ᵥ a)) ≤ ε) :
    let q := a ⬝ᵥ (A *ᵥ a)
    let e := (1 / (((n : ℝ) + 1) * r) -
      1 / (((n : ℝ) + 1) * Real.sqrt q)) • (A *ᵥ a)
    e ⬝ᵥ ((realCutShape n A a)⁻¹ *ᵥ e) ≤ ε ^ 2 / ((n : ℝ) ^ 2 * q) := by
  let q := a ⬝ᵥ (A *ᵥ a)
  have hq : 0 < q := by simpa [q] using hA.dotProduct_mulVec_pos ha
  have hs : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq
  have hrp : 0 < r := hs.trans_le hr
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have ht : 0 ≤ r - Real.sqrt q := by linarith
  have hε : 0 ≤ ε := ht.trans herr
  have hsquare : q ≤ r ^ 2 := by nlinarith [Real.sq_sqrt (le_of_lt hq)]
  dsimp only
  rw [center_approximation_form n hn A hA a ha r hrp, div_pow, mul_pow]
  change (r - Real.sqrt q) ^ 2 / ((n : ℝ) ^ 2 * r ^ 2) ≤ _
  calc
    _ ≤ ε ^ 2 / ((n : ℝ) ^ 2 * r ^ 2) :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    _ ≤ ε ^ 2 / ((n : ℝ) ^ 2 * q) :=
      div_le_div_of_nonneg_left (sq_nonneg ε) (by positivity)
        (mul_le_mul_of_nonneg_left hsquare (sq_nonneg _))

/-- Two center errors can be combined without assuming their signs or directions. -/
theorem form_add_le_two {ι : Type} [Fintype ι] [DecidableEq ι]
    {B : Matrix ι ι ℝ} (hB : B.PosDef) (u v : ι → ℝ) :
    (u + v) ⬝ᵥ (B *ᵥ (u + v)) ≤
      2 * (u ⬝ᵥ (B *ᵥ u)) + 2 * (v ⬝ᵥ (B *ᵥ v)) := by
  have h : 0 ≤ (u - v) ⬝ᵥ (B *ᵥ (u - v)) := by
    simpa using hB.posSemidef.dotProduct_mulVec_nonneg (u - v)
  simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub,
    symmetric_form hB.1 v u] at h
  simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add,
    symmetric_form hB.1 v u]
  linarith



/-- Casting the quadratic form commutes with exact rational arithmetic. -/
theorem cast_direction_form (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    (a : Fin n → ℚ) :
    ((a ⬝ᵥ (A *ᵥ a) : ℚ) : ℝ) = realVector a ⬝ᵥ (realShape A *ᵥ realVector a) := by
  simp [dotProduct, Matrix.mulVec, realShape, realVector, Rat.cast_sum]

/-- The rational center update has exactly the square-root approximation error. -/
theorem approximateCenter_difference (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    (a c : Fin n → ℚ) (D : ℕ) :
    exactCenter n A a c - realVector (approximateCenter n A a c D) =
      (1 / (((n : ℝ) + 1) * (RationalRounding.sqrtUpper (a ⬝ᵥ (A *ᵥ a)) D : ℝ)) -
        1 / (((n : ℝ) + 1) *
          Real.sqrt (realVector a ⬝ᵥ (realShape A *ᵥ realVector a)))) •
        (realShape A *ᵥ realVector a) := by
  ext i
  simp [exactCenter, approximateCenter, realVector, realShape, Matrix.mulVec,
    dotProduct, Rat.cast_sum, smul_eq_mul]
  ring

/-- Both sources of center error are bounded in the rounded shape's inverse metric.
The two explicit precision inequalities each allocate a quarter of the squared budget. -/
theorem roundedCenter_total_error (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a c : Fin n → ℚ) (ha : realVector a ≠ 0) (D : ℕ) (hD : 0 < D)
    (lowerBound η : ℝ) (hl : 0 < lowerBound)
    (hlower : ∀ x : Fin n → ℝ, lowerBound * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (realShape (roundedShape (cutShape n A a) D) *ᵥ x))
    (hsqrt : 4 / ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 *
      (realVector a ⬝ᵥ (realShape A *ᵥ realVector a))) ≤ η ^ 2 / 4)
    (hgrid : lowerBound⁻¹ * ((n : ℝ) * (1 / D) ^ 2) ≤ η ^ 2 / 4) :
    let e := exactCenter n A a c - realVector (roundedCenter n A a c D)
    e ⬝ᵥ ((realShape (roundedShape (cutShape n A a) D))⁻¹ *ᵥ e) ≤ η ^ 2 := by
  let ar := realVector a
  let q := ar ⬝ᵥ (realShape A *ᵥ ar)
  let Q := realShape (roundedShape (cutShape n A a) D)
  let e₁ := exactCenter n A a c - realVector (approximateCenter n A a c D)
  let e₂ := realVector (approximateCenter n A a c D) - realVector (roundedCenter n A a c D)
  have hq : 0 < q := by simpa [q, ar] using hA.dotProduct_mulVec_pos ha
  have hqrat : 0 ≤ a ⬝ᵥ (A *ᵥ a) := by
    have hp : (0 : ℝ) ≤ ((a ⬝ᵥ (A *ᵥ a) : ℚ) : ℝ) := by
      rw [cast_direction_form]
      exact le_of_lt hq
    exact_mod_cast hp
  have hQ : Q.PosDef := roundedCutShape_posDef n hn A hA a ha D hD
  have hC : (realShape (cutShape n A a)).PosDef := by
    rw [realShape_cutShape]
    exact realCutShape_posDef n hn (realShape A) hA ar ha
  have horder : ∀ y, y ⬝ᵥ (realShape (cutShape n A a) *ᵥ y) ≤ y ⬝ᵥ (Q *ᵥ y) :=
    fun y => (roundedShape_sandwich (cutShape n A a) D hD y).1
  have h₁ : e₁ ⬝ᵥ (Q⁻¹ *ᵥ e₁) ≤ η ^ 2 / 4 := by
    apply (inverse_quadratic_antitone hC hQ horder e₁).trans
    rw [realShape_cutShape]
    obtain ⟨hr, herr⟩ := RationalRounding.sqrtUpper_bounds (a ⬝ᵥ (A *ᵥ a)) hqrat D hD
    rw [cast_direction_form] at hr herr
    have hb := center_approximation_error n hn (realShape A) hA ar ha
      (RationalRounding.sqrtUpper (a ⬝ᵥ (A *ᵥ a)) D : ℝ) (2 / D) hr (by linarith)
    change e₁ ⬝ᵥ ((realCutShape n (realShape A) ar)⁻¹ *ᵥ e₁) ≤ _
    have hid : (2 / (D : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * q) =
        4 / ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 * q) := by ring
    have hb' : e₁ ⬝ᵥ ((realCutShape n (realShape A) ar)⁻¹ *ᵥ e₁) ≤
        (2 / (D : ℝ)) ^ 2 / ((n : ℝ) ^ 2 * q) := by
      dsimp [e₁]
      rw [approximateCenter_difference]
      exact hb
    exact hb'.trans (hid ▸ hsqrt)
  have h₂ : e₂ ⬝ᵥ (Q⁻¹ *ᵥ e₂) ≤ η ^ 2 / 4 := by
    have h := roundedCenter_error hQ lowerBound hl hlower (approximateCenter n A a c D) D hD
    exact h.trans hgrid
  have he : exactCenter n A a c - realVector (roundedCenter n A a c D) = e₁ + e₂ := by
    dsimp [e₁, e₂]
    abel
  dsimp only
  rw [he]
  have h := form_add_le_two hQ.inv e₁ e₂
  linarith



/-- Entrywise casting preserves scalar enlargement of the rounded shape. -/
theorem realShape_roundedStepShape (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    (a : Fin n → ℚ) (D : ℕ) (η : ℚ) :
    realShape (roundedStepShape n A a D η) =
      ((1 + (η : ℝ)) ^ 2) • realShape (roundedShape (cutShape n A a) D) := by
  ext i j
  simp [realShape, roundedStepShape, Matrix.smul_apply, smul_eq_mul]

/-- The stored rounded shape is positive definite. -/
theorem roundedStepShape_posDef (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a : Fin n → ℚ) (ha : realVector a ≠ 0) (D : ℕ) (hD : 0 < D)
    (η : ℚ) (hη : 0 < η) : (realShape (roundedStepShape n A a D η)).PosDef := by
  rw [realShape_roundedStepShape]
  apply (roundedCutShape_posDef n hn A hA a ha D hD).smul
  have hp : (0 : ℝ) < η := by exact_mod_cast hη
  positivity

/-- One completely rational stored update contains the cut portion of its predecessor. -/
theorem roundedStep_contains (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a c : Fin n → ℚ) (ha : realVector a ≠ 0) (D : ℕ) (hD : 0 < D)
    (lowerBound : ℝ) (hl : 0 < lowerBound) (η : ℚ) (hη : 0 < η)
    (hlower : ∀ x : Fin n → ℝ, lowerBound * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (realShape (roundedShape (cutShape n A a) D) *ᵥ x))
    (hsqrt : 4 / ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 *
      (realVector a ⬝ᵥ (realShape A *ᵥ realVector a))) ≤ (η : ℝ) ^ 2 / 4)
    (hgrid : lowerBound⁻¹ * ((n : ℝ) * (1 / D) ^ 2) ≤ (η : ℝ) ^ 2 / 4)
    (x : Fin n → ℝ)
    (hx : (x - realVector c) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (x - realVector c)) ≤ 1)
    (hcut : realVector a ⬝ᵥ (x - realVector c) ≤ 0) :
    (x - realVector (roundedCenter n A a c D)) ⬝ᵥ
      ((realShape (roundedStepShape n A a D η))⁻¹ *ᵥ
        (x - realVector (roundedCenter n A a c D))) ≤ 1 := by
  have hQ := roundedCutShape_posDef n hn A hA a ha D hD
  have he := roundedCenter_total_error n hn A hA a c ha D hD lowerBound η hl hlower hsqrt hgrid
  have hxe : (x - exactCenter n A a c) ⬝ᵥ
      ((realShape (roundedShape (cutShape n A a) D))⁻¹ *ᵥ
        (x - exactCenter n A a c)) ≤ 1 := by
    have h := roundedCutShape_contains n hn A hA a ha D hD (x - realVector c) hx hcut
    have hid : x - exactCenter n A a c = x - realVector c +
        (1 / (((n : ℝ) + 1) *
          Real.sqrt (realVector a ⬝ᵥ (realShape A *ᵥ realVector a)))) •
            (realShape A *ᵥ realVector a) := by
      unfold exactCenter
      abel
    rw [hid]
    exact h
  have hp : (0 : ℝ) < η := by exact_mod_cast hη
  have h := enlargedShape_contains_displaced hQ η hp
    (x - exactCenter n A a c)
    (exactCenter n A a c - realVector (roundedCenter n A a c D)) hxe he
  rw [realShape_roundedStepShape]
  simpa only [sub_add_sub_cancel] using h

end EdgeSublinearMWIS.Main.GLS.EllipsoidCenter
end


-- Solutions.GLSEllipsoidPrecision
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidPrecision.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! A uniform dyadic grid for both parts of the rational center update. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision

open Matrix EllipsoidRounding EllipsoidBounds EllipsoidCenter
open EdgeSublinearMWIS.Main.GLS.Cast



theorem gridDenominator_pos (l s n : ℕ) : 0 < gridDenominator l s n := by
  unfold gridDenominator
  positivity

theorem gridDenominator_size (l s n : ℕ) :
    Nat.size (gridDenominator l s n) = l + s + n + 4 := by
  unfold gridDenominator
  rw [Nat.size_pow]

/-- The chosen center grid also meets the relative shape-rounding condition. -/
theorem grid_shape_precision (l s n : ℕ) :
    2 * (n : ℝ) / (gridDenominator l s n : ℝ) ≤
      ((2 : ℝ) ^ s)⁻¹ * ((2 : ℝ) ^ l)⁻¹ := by
  have hp : (2 : ℝ) ^ (l + s + n + 1) ≤ (gridDenominator l s n : ℝ) := by
    unfold gridDenominator
    exact_mod_cast Nat.pow_le_pow_right (show 0 < 2 by decide)
      (show l + s + n + 1 ≤ l + s + n + 3 by omega)
  exact (div_le_div_of_nonneg_left (by positivity) (by positivity) hp).trans
    (dyadic_shape_precision l s n)

/-- The same dyadic denominator bounds both independent center errors. -/
theorem dyadic_center_precision (l s n : ℕ) :
    4 / (((gridDenominator l s n : ℕ) : ℝ) ^ 2 * ((2 : ℝ) ^ l)⁻¹) ≤
        (((2 : ℝ) ^ s)⁻¹) ^ 2 / 4 ∧
    (((2 : ℝ) ^ l)⁻¹)⁻¹ * ((n : ℝ) * (1 / (gridDenominator l s n : ℝ)) ^ 2) ≤
        (((2 : ℝ) ^ s)⁻¹) ^ 2 / 4 := by
  let L := (2 : ℝ) ^ l
  let S := (2 : ℝ) ^ s
  let N := (2 : ℝ) ^ (n + 3)
  have hL : 1 ≤ L := one_le_pow₀ (by norm_num)
  have hS : 0 < S := by dsimp [S]; positivity
  have hN : 8 ≤ N := by
    dsimp [N]
    rw [pow_add]
    norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
    have h := one_le_pow₀ (show (1 : ℝ) ≤ 2 by norm_num) (n := n)
    linarith
  have hn : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have hnN : 8 * (n : ℝ) ≤ N := by
    dsimp [N]
    rw [pow_add]
    norm_num only [show (2 : ℝ) ^ 3 = 8 by norm_num]
    nlinarith
  have hLN : N ^ 2 ≤ L * N ^ 2 := by
    simpa using mul_le_mul_of_nonneg_right hL (sq_nonneg N)
  have hid : (gridDenominator l s n : ℝ) = L * S * N := by
    simp only [gridDenominator, Nat.cast_pow, Nat.cast_ofNat]
    dsimp [L, S, N]
    rw [show l + s + n + 3 = l + s + (n + 3) by omega, pow_add, pow_add]
  have hLz : L ≠ 0 := by linarith
  have hSz : S ≠ 0 := ne_of_gt hS
  have hNz : N ≠ 0 := by linarith
  change 4 / ((gridDenominator l s n : ℝ) ^ 2 * L⁻¹) ≤ (S⁻¹) ^ 2 / 4 ∧
    (L⁻¹)⁻¹ * ((n : ℝ) * (1 / (gridDenominator l s n : ℝ)) ^ 2) ≤ (S⁻¹) ^ 2 / 4
  rw [hid, inv_inv]
  constructor
  · field_simp
    nlinarith only [hN, hLN]
  · field_simp
    nlinarith only [hN, hnN, hLN]

/-- A lower bound on the old shape yields one for the exact rational central-cut shape. -/
theorem exactCut_lower_bound (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a : Fin n → ℚ) (ha : realVector a ≠ 0)
    (l : ℕ) (hbound : ∀ x : Fin n → ℝ,
      ((2 : ℝ) ^ l)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x))
    (x : Fin n → ℝ) :
    ((2 : ℝ) ^ (l + 2))⁻¹ * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x) := by
  have he : ((2 : ℝ) ^ (l + 2))⁻¹ = (1 / 4 : ℝ) * ((2 : ℝ) ^ l)⁻¹ := by
    rw [pow_add]
    norm_num
  rw [he]
  calc
    _ = (1 / 4 : ℝ) * (((2 : ℝ) ^ l)⁻¹ * (x ⬝ᵥ x)) := by ring
    _ ≤ (1 / 4 : ℝ) * (x ⬝ᵥ (realShape A *ᵥ x)) :=
      mul_le_mul_of_nonneg_left (hbound x) (by norm_num)
    _ ≤ x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x) := by
      rw [realShape_cutShape]
      exact (realCutShape_coarse_bounds n hn (realShape A) hA (realVector a) x ha).1

/-- The diagonal rounding allowance preserves the new lower shape bound. -/
theorem cut_lower_bound (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a : Fin n → ℚ) (ha : realVector a ≠ 0) (D : ℕ) (hD : 0 < D)
    (l : ℕ) (hbound : ∀ x : Fin n → ℝ,
      ((2 : ℝ) ^ l)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x))
    (x : Fin n → ℝ) :
    ((2 : ℝ) ^ (l + 2))⁻¹ * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (realShape (roundedShape (cutShape n A a) D) *ᵥ x) :=
  (exactCut_lower_bound n hn A hA a ha l hbound x).trans
    (roundedShape_sandwich (cutShape n A a) D hD x).1

/-- A fixed dyadic grid automatically meets both center precision conditions.
An integer nonzero cut normal satisfies the assumed unit lower bound on its squared length. -/
theorem uniform_roundedStep_contains (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a c : Fin n → ℚ) (hanorm : 1 ≤ realVector a ⬝ᵥ realVector a)
    (l s : ℕ) (hbound : ∀ x : Fin n → ℝ,
      ((2 : ℝ) ^ l)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x))
    (x : Fin n → ℝ)
    (hx : (x - realVector c) ⬝ᵥ ((realShape A)⁻¹ *ᵥ (x - realVector c)) ≤ 1)
    (hcut : realVector a ⬝ᵥ (x - realVector c) ≤ 0) :
    let D := gridDenominator (l + 2) s n
    let η : ℚ := 1 / (2 : ℚ) ^ s
    (x - realVector (roundedCenter n A a c D)) ⬝ᵥ
      ((realShape (roundedStepShape n A a D η))⁻¹ *ᵥ
        (x - realVector (roundedCenter n A a c D))) ≤ 1 := by
  let D := gridDenominator (l + 2) s n
  let η : ℚ := 1 / (2 : ℚ) ^ s
  let lowerBound := ((2 : ℝ) ^ (l + 2))⁻¹
  have hD : 0 < D := gridDenominator_pos _ _ _
  have hη : 0 < η := by dsimp [η]; positivity
  have hl : 0 < lowerBound := by dsimp [lowerBound]; positivity
  have hcast : (η : ℝ) = ((2 : ℝ) ^ s)⁻¹ := by simp [η]
  have ha : realVector a ≠ 0 := by
    intro h
    rw [h, dotProduct_zero] at hanorm
    norm_num at hanorm
  have hlower := cut_lower_bound n hn A hA a ha D hD l hbound
  have hq : lowerBound ≤ realVector a ⬝ᵥ (realShape A *ᵥ realVector a) := by
    have he : lowerBound = (1 / 4 : ℝ) * ((2 : ℝ) ^ l)⁻¹ := by
      dsimp [lowerBound]
      rw [pow_add]
      norm_num
    have hp : 0 ≤ ((2 : ℝ) ^ l)⁻¹ := by positivity
    have h := hbound (realVector a)
    have h' := mul_le_mul_of_nonneg_left hanorm hp
    rw [he]
    nlinarith only [h, h', hp]
  have hprec := dyadic_center_precision (l + 2) s n
  have hsqrt : 4 / ((n : ℝ) ^ 2 * (D : ℝ) ^ 2 *
      (realVector a ⬝ᵥ (realShape A *ᵥ realVector a))) ≤ (η : ℝ) ^ 2 / 4 := by
    rw [hcast]
    apply le_trans _ hprec.1
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hn₂ : 1 ≤ (n : ℝ) ^ 2 := by nlinarith
    have hprod := mul_le_mul_of_nonneg_left hq (sq_nonneg (D : ℝ))
    have hqp : 0 ≤ realVector a ⬝ᵥ (realShape A *ᵥ realVector a) := by linarith
    have h := mul_le_mul_of_nonneg_right hn₂
      (mul_nonneg (sq_nonneg (D : ℝ)) hqp)
    nlinarith only [hprod, h]
  apply roundedStep_contains n hn A hA a c ha D hD lowerBound hl η hη hlower hsqrt
  · simpa only [hcast] using hprec.2
  · exact hx
  · exact hcut

end EdgeSublinearMWIS.Main.GLS.EllipsoidPrecision
end


-- Solutions.GLSEllipsoidDeterminant
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidDeterminant.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Determinant bounds from quadratic-form comparison, used for rounded updates. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidDeterminant

open Matrix EllipsoidRounding

/-- A uniform form upper bound bounds each eigenvalue, without choosing coordinates. -/
theorem eigenvalue_le_of_form_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) (k : ℝ)
    (hbound : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ k * (x ⬝ᵥ x)) (i : ι) :
    hA.eigenvalues i ≤ k := by
  let v : ι → ℝ := (hA.eigenvectorBasis i).ofLp
  have hv : v ≠ 0 := by
    intro h
    apply hA.eigenvectorBasis.toBasis.ne_zero i
    ext j
    exact congrFun h j
  have hxx : 0 < v ⬝ᵥ v := by
    simpa using (dotProduct_star_self_pos_iff (v := v)).mpr hv
  have he : A *ᵥ v = hA.eigenvalues i • v := hA.mulVec_eigenvectorBasis i
  have h := hbound v
  rw [he, dotProduct_smul, smul_eq_mul] at h
  exact (mul_le_mul_iff_of_pos_right hxx).mp h

/-- A positive semidefinite shape bounded by `k I` has determinant at most `kⁿ`. -/
theorem det_le_pow_of_form_bound {ι : Type} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.PosSemidef) (k : ℝ)
    (hbound : ∀ x, x ⬝ᵥ (A *ᵥ x) ≤ k * (x ⬝ᵥ x)) :
    A.det ≤ k ^ Fintype.card ι := by
  rw [hA.1.det_eq_prod_eigenvalues]
  simpa [RCLike.ofReal_real_eq_id] using Finset.prod_le_prod
    (s := Finset.univ (α := ι)) (g := fun _ => k)
    (fun i _ => hA.eigenvalues_nonneg i)
    (fun i _ => eigenvalue_le_of_form_bound hA.1 k hbound i)

/-- Relative quadratic-form error bounds relative determinant error.
The real square root is a proof device, not part of the rational algorithm. -/
theorem det_le_relative_pow {ι : Type} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosDef) (hB : B.PosDef) (k : ℝ)
    (hbound : ∀ x, x ⬝ᵥ (B *ᵥ x) ≤ k * (x ⬝ᵥ (A *ᵥ x))) :
    B.det ≤ k ^ Fintype.card ι * A.det := by
  open scoped MatrixOrder in
  have hsqrt : ∃ R : Matrix ι ι ℝ, R.IsHermitian ∧ IsUnit R ∧ R * R = A := by
    let R := CFC.sqrt A
    have hRR : R * R = A := by
      simpa only [pow_two] using CFC.sq_sqrt A hA.posSemidef.nonneg
    have hu : IsUnit (R * R) := hRR.symm ▸ hA.isUnit
    exact ⟨R, (CFC.sqrt_nonneg A).posSemidef.1,
      isUnit_of_mul_isUnit_left hu, hRR⟩
  obtain ⟨R, hR, hu, hRR⟩ := hsqrt
  have hRinv : R⁻¹.IsHermitian := hR.inv
  have hRi : IsUnit R⁻¹ := Matrix.isUnit_nonsing_inv_iff.mpr hu
  have hRRi : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R
    ((Matrix.isUnit_iff_isUnit_det R).mp hu)
  have hRiR : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R
    ((Matrix.isUnit_iff_isUnit_det R).mp hu)
  let C := R⁻¹ * B * R⁻¹
  have hC : C.PosDef := by
    simpa only [hRinv.eq] using hB.conjTranspose_mul_mul_same
      (Matrix.mulVec_injective_of_isUnit hRi)
  have hid : R⁻¹ * A * R⁻¹ = 1 := by
    rw [← hRR, ← Matrix.mul_assoc, hRiR, Matrix.one_mul, hRRi]
  have hform (M : Matrix ι ι ℝ) (x : ι → ℝ) :
      x ⬝ᵥ ((R⁻¹ * M * R⁻¹) *ᵥ x) =
        (R⁻¹ *ᵥ x) ⬝ᵥ (M *ᵥ (R⁻¹ *ᵥ x)) := by
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    exact (symmetric_form hRinv x (M *ᵥ (R⁻¹ *ᵥ x))).trans (dotProduct_comm _ _)
  have hb : ∀ x, x ⬝ᵥ (C *ᵥ x) ≤ k * (x ⬝ᵥ x) := by
    intro x
    have h := hbound (R⁻¹ *ᵥ x)
    rw [← hform B x, ← hform A x, hid, Matrix.one_mulVec] at h
    exact h
  have hc := det_le_pow_of_form_bound hC.posSemidef k hb
  have hdet : B.det = C.det * A.det := by
    dsimp [C]
    rw [Matrix.det_mul, Matrix.det_mul, ← hRR, Matrix.det_mul]
    have hd : R.det * (R⁻¹).det = 1 := by
      rw [← Matrix.det_mul, hRRi, Matrix.det_one]
    calc
      _ = B.det * (R.det * (R⁻¹).det) ^ 2 := by rw [hd]; ring
      _ = _ := by ring
  rw [hdet]
  exact mul_le_mul_of_nonneg_right hc (le_of_lt hA.det_pos)

end EdgeSublinearMWIS.Main.GLS.EllipsoidDeterminant
end


-- Solutions.GLSEllipsoidIteration
noncomputable section
-- Adapted from https://github.com/EdouardBonnet/lax-109476/blob/0a042604c7ae1ef4cd9a4c7d82eb902f313d4864/proofs/Lax109476Proofs/EllipsoidIteration.lean
-- Original work licensed under Apache-2.0; license retained at external-lp/LICENSE.

/-! Conditioning and determinant shrinkage of the same rational stored update. -/

namespace EdgeSublinearMWIS.Main.GLS.EllipsoidIteration

open Matrix EllipsoidRounding EllipsoidBounds EllipsoidCenter EllipsoidPrecision
open EllipsoidDeterminant EdgeSublinearMWIS.Main.GLS.Cast



theorem stepAccuracy_pos (n : ℕ) : 0 < stepAccuracy n := by
  unfold stepAccuracy
  positivity

/-- The chosen accuracy leaves enough determinant contraction for rounding. -/
theorem stepAccuracy_small (n : ℕ) (hn : 2 ≤ n) :
    (stepAccuracy n : ℝ) ≤ 1 / (8 * (n : ℝ) * ((n : ℝ) + 1)) := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < 8 * (n : ℝ) * ((n : ℝ) + 1) := by positivity
  have h₁ : (n : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
  have h₂ : (n : ℝ) + 1 ≤ (2 : ℝ) ^ (n + 1) := by
    exact_mod_cast (Nat.lt_two_pow_self (n := n + 1)).le
  have hprod := mul_le_mul h₁ h₂ (by positivity) (by positivity)
  have he : (2 : ℝ) ^ (2 * n + 4) = 8 * ((2 : ℝ) ^ n * (2 : ℝ) ^ (n + 1)) := by
    rw [← pow_add, show 2 * n + 4 = (n + (n + 1)) + 3 by omega, pow_add]
    norm_num
    ring
  have hb : 8 * (n : ℝ) * ((n : ℝ) + 1) ≤ (2 : ℝ) ^ (2 * n + 4) := by
    rw [he]
    nlinarith only [hprod]
  simp only [stepAccuracy, Rat.cast_div, Rat.cast_one, Rat.cast_pow, Rat.cast_ofNat]
  exact div_le_div_of_nonneg_left (by norm_num) hp hb

/-- Containment's enlargement also has a relative quadratic-form bound. -/
theorem storedShape_relative_bound (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ)
    (a : Fin n → ℚ) (D : ℕ) (hD : 0 < D) (η : ℚ) (hη : 0 ≤ η)
    (lowerBound : ℝ)
    (hlower : ∀ x : Fin n → ℝ, lowerBound * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x))
    (hprecision : 2 * (n : ℝ) / D ≤ (η : ℝ) * lowerBound)
    (x : Fin n → ℝ) :
    x ⬝ᵥ (realShape (roundedStepShape n A a D η) *ᵥ x) ≤
      (1 + (η : ℝ)) ^ 3 * (x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x)) := by
  have hp : (0 : ℝ) ≤ η := by exact_mod_cast hη
  have h := roundedShape_relative_bound (cutShape n A a) D hD lowerBound η hp hlower hprecision x
  rw [realShape_roundedStepShape]
  simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  calc
    _ ≤ (1 + (η : ℝ)) ^ 2 *
        ((1 + (η : ℝ)) * (x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x))) :=
      mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- The stored update contracts the square-root determinant despite both roundings. -/
theorem storedStep_shrink (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a : Fin n → ℚ) (ha : realVector a ≠ 0) (D : ℕ) (hD : 0 < D)
    (η : ℚ) (hη : 0 < η)
    (hsmall : (η : ℝ) ≤ 1 / (8 * (n : ℝ) * ((n : ℝ) + 1)))
    (lowerBound : ℝ)
    (hlower : ∀ x : Fin n → ℝ, lowerBound * (x ⬝ᵥ x) ≤
      x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x))
    (hprecision : 2 * (n : ℝ) / D ≤ (η : ℝ) * lowerBound) :
    Real.sqrt (realShape (roundedStepShape n A a D η)).det ≤
      Real.exp (-1 / (4 * ((n : ℝ) + 1))) * Real.sqrt (realShape A).det := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (0 : ℝ) < η := by exact_mod_cast hη
  have hη₁ : (η : ℝ) ≤ 1 := by
    have hh : 1 / (8 * (n : ℝ) * ((n : ℝ) + 1)) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by nlinarith)
    exact hsmall.trans hh
  have hscalar : (1 + (η : ℝ)) ^ 3 ≤ (1 + 2 * (η : ℝ)) ^ 2 := by
    have hsq : (η : ℝ) ^ 2 ≤ η := by nlinarith
    have hcube := mul_le_mul_of_nonneg_left hsq (le_of_lt hp)
    nlinarith only [hcube, hp, sq_nonneg (η : ℝ)]
  have hC : (realShape (cutShape n A a)).PosDef := by
    rw [realShape_cutShape]
    exact realCutShape_posDef n hn (realShape A) hA (realVector a) ha
  have hP := roundedStepShape_posDef n hn A hA a ha D hD η hη
  have hrelative : ∀ x, x ⬝ᵥ (realShape (roundedStepShape n A a D η) *ᵥ x) ≤
      (1 + 2 * (η : ℝ)) ^ 2 * (x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x)) := by
    intro x
    have hnonneg : 0 ≤ x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x) := by
      simpa using hC.posSemidef.dotProduct_mulVec_nonneg x
    exact (storedShape_relative_bound n A a D hD η (le_of_lt hη) lowerBound hlower hprecision x).trans
      (mul_le_mul_of_nonneg_right hscalar hnonneg)
  have hdet := det_le_relative_pow hC hP ((1 + 2 * (η : ℝ)) ^ 2) hrelative
  rw [Fintype.card_fin] at hdet
  have hpow : ((1 + 2 * (η : ℝ)) ^ 2) ^ n = ((1 + 2 * (η : ℝ)) ^ n) ^ 2 := by
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]
  have hsqrt : Real.sqrt (realShape (roundedStepShape n A a D η)).det ≤
      (1 + 2 * (η : ℝ)) ^ n * Real.sqrt (realShape (cutShape n A a)).det := by
    have h := Real.sqrt_le_sqrt hdet
    rw [hpow, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
      abs_of_nonneg (by positivity)] at h
    exact h
  have hδ : 2 * (η : ℝ) ≤ 1 / (4 * (n : ℝ) * ((n : ℝ) + 1)) := by
    calc
      _ ≤ 2 * (1 / (8 * (n : ℝ) * ((n : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left hsmall (by norm_num)
      _ = _ := by
        simp only [div_eq_mul_inv, _root_.mul_inv_rev]
        norm_num
        ring
  have hshrink := EllipsoidStep.enlarged_shrink_bound n hn (2 * (η : ℝ))
    (by positivity) hδ
  rw [realShape_cutShape] at hsqrt
  change Real.sqrt (realShape (roundedStepShape n A a D η)).det ≤
    (1 + 2 * (η : ℝ)) ^ n * Real.sqrt (realCutShape n (realShape A) (realVector a)).det at hsqrt
  rw [det_realCutShape n hn (realShape A) hA (realVector a) ha] at hsqrt
  rw [Real.sqrt_mul (le_of_lt hA.det_pos)] at hsqrt
  calc
    _ ≤ ((1 + 2 * (η : ℝ)) ^ n * Real.sqrt (EllipsoidStep.determinantFactor n)) *
        Real.sqrt (realShape A).det := by nlinarith only [hsqrt]
    _ ≤ _ := mul_le_mul_of_nonneg_right hshrink (Real.sqrt_nonneg _)

/-- The uniform schedule gives contraction without additional precision hypotheses. -/
theorem uniform_storedStep_shrink (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a : Fin n → ℚ) (hanorm : 1 ≤ realVector a ⬝ᵥ realVector a)
    (l : ℕ) (hbound : ∀ x : Fin n → ℝ,
      ((2 : ℝ) ^ l)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x)) :
    Real.sqrt (realShape (roundedStepShape n A a
      (gridDenominator (l + 2) (2 * n + 4) n) (stepAccuracy n))).det ≤
      Real.exp (-1 / (4 * ((n : ℝ) + 1))) * Real.sqrt (realShape A).det := by
  have ha : realVector a ≠ 0 := by
    intro h
    rw [h, dotProduct_zero] at hanorm
    norm_num at hanorm
  have hprec := grid_shape_precision (l + 2) (2 * n + 4) n
  have hcast : (stepAccuracy n : ℝ) = ((2 : ℝ) ^ (2 * n + 4))⁻¹ := by
    simp [stepAccuracy]
  apply storedStep_shrink n hn A hA a ha _ (gridDenominator_pos _ _ _)
    (stepAccuracy n) (stepAccuracy_pos n) (stepAccuracy_small n hn)
    (((2 : ℝ) ^ (l + 2))⁻¹) (exactCut_lower_bound n hn A hA a ha l hbound)
  simpa only [hcast] using hprec

/-- The uniform stored update satisfies the conditioning bounds needed by the next step. -/
theorem uniform_storedStep_bounds (n : ℕ) (hn : 2 ≤ n)
    (A : Matrix (Fin n) (Fin n) ℚ) (hA : (realShape A).PosDef)
    (a : Fin n → ℚ) (hanorm : 1 ≤ realVector a ⬝ᵥ realVector a)
    (l : ℕ) (hbound : ∀ x : Fin n → ℝ,
      ((2 : ℝ) ^ l)⁻¹ * (x ⬝ᵥ x) ≤ x ⬝ᵥ (realShape A *ᵥ x)) (x : Fin n → ℝ) :
    let P := realShape (roundedStepShape n A a
      (gridDenominator (l + 2) (2 * n + 4) n) (stepAccuracy n))
    (1 / 4 : ℝ) * (x ⬝ᵥ (realShape A *ᵥ x)) ≤ x ⬝ᵥ (P *ᵥ x) ∧
      x ⬝ᵥ (P *ᵥ x) ≤ 4 * (x ⬝ᵥ (realShape A *ᵥ x)) := by
  let D := gridDenominator (l + 2) (2 * n + 4) n
  let η := stepAccuracy n
  have hD : 0 < D := gridDenominator_pos _ _ _
  have hp : (0 : ℝ) < η := by exact_mod_cast stepAccuracy_pos n
  have ha : realVector a ≠ 0 := by
    intro h
    rw [h, dotProduct_zero] at hanorm
    norm_num at hanorm
  have hη : (η : ℝ) ≤ 1 / 8 := by
    have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
    apply (stepAccuracy_small n hn).trans
    apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    nlinarith
  have hC : (realShape (cutShape n A a)).PosDef := by
    rw [realShape_cutShape]
    exact realCutShape_posDef n hn (realShape A) hA (realVector a) ha
  have hR := roundedCutShape_posDef n hn A hA a ha D hD
  have hnonneg : 0 ≤ x ⬝ᵥ (realShape (roundedShape (cutShape n A a) D) *ᵥ x) := by
    simpa using hR.posSemidef.dotProduct_mulVec_nonneg x
  have hcutnonneg : 0 ≤ x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x) := by
    simpa using hC.posSemidef.dotProduct_mulVec_nonneg x
  have hfactor : 1 ≤ (1 + (η : ℝ)) ^ 2 := by nlinarith
  have hfactorUpper : (1 + (η : ℝ)) ^ 3 ≤ 2 := by
    calc
      _ ≤ (9 / 8 : ℝ) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ ≤ _ := by norm_num
  have hprec : 2 * (n : ℝ) / D ≤ (η : ℝ) * ((2 : ℝ) ^ (l + 2))⁻¹ := by
    simpa [η, stepAccuracy] using grid_shape_precision (l + 2) (2 * n + 4) n
  have hrelative := storedShape_relative_bound n A a D hD η (le_of_lt (stepAccuracy_pos n))
    _ (exactCut_lower_bound n hn A hA a ha l hbound) hprec x
  have hcoarse := realCutShape_coarse_bounds n hn (realShape A) hA (realVector a) x ha
  have hcoarse' : (1 / 4 : ℝ) * (x ⬝ᵥ (realShape A *ᵥ x)) ≤
      x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x) ∧
      x ⬝ᵥ (realShape (cutShape n A a) *ᵥ x) ≤ 2 * (x ⬝ᵥ (realShape A *ᵥ x)) := by
    rw [realShape_cutShape]
    exact hcoarse
  dsimp only
  constructor
  · apply hcoarse'.1.trans
    apply (roundedShape_sandwich (cutShape n A a) D hD x).1.trans
    rw [realShape_roundedStepShape]
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact le_mul_of_one_le_left hnonneg hfactor
  · apply hrelative.trans
    have h := mul_le_mul_of_nonneg_right hfactorUpper hcutnonneg
    nlinarith only [h, hcoarse'.2]

end EdgeSublinearMWIS.Main.GLS.EllipsoidIteration
end
end

section
open Finset Matrix
open EdgeSublinearMWIS.Main.GLS.EllipsoidRounding
noncomputable section
namespace PackingRationalMetric
abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℚ
def energy {n : ℕ} (A : Mat n) (x : Fin n→ℝ) : ℝ := x ⬝ᵥ (realShape A *ᵥ x)
def remainder {n : ℕ} (A : Mat (n+1)) : Mat n :=
  fun i j => A i.succ j.succ - A i.succ 0 * A 0 j.succ / A 0 0
def pivotRow {n : ℕ} (A : Mat (n+1)) (x : Fin n→ℝ) : ℝ :=
  ∑ j,(A 0 j.succ:ℝ)*x j
def tailEnergy {n : ℕ} (A : Mat (n+1)) (x : Fin n→ℝ) :=
  ∑ i,x i*(∑ j,(A i.succ j.succ:ℝ)*x j)
theorem splitEnergy {n : ℕ} (A : Mat (n+1)) (hs : A.IsSymm) (t : ℝ) (x : Fin n→ℝ) :
    energy A (Fin.cons t x)=(A 0 0:ℝ)*t^2+2*t*pivotRow A x+tailEnergy A x :=by
  have row (i : Fin (n+1)) : (realShape A *ᵥ Fin.cons t x) i=(A i 0:ℝ)*t+∑ j,(A i j.succ:ℝ)*x j :=by
    simp only [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,realShape]
  have cross : (∑ i,x i*((A i.succ 0:ℝ)*t))=t*pivotRow A x :=by
    simp only [pivotRow,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [hs.apply i.succ 0];ring
  unfold energy
  rw [dotProduct, Fin.sum_univ_succ]
  simp only [Fin.cons_zero,Fin.cons_succ,row,mul_add,Finset.sum_add_distrib,cross]
  unfold pivotRow tailEnergy
  ring
theorem remainderEnergy {n : ℕ} (A : Mat (n+1)) (hs : A.IsSymm) (x : Fin n→ℝ) :
    energy (remainder A) x=tailEnergy A x-pivotRow A x^2/(A 0 0:ℝ) :=by
  have row (i : Fin n) : (realShape (remainder A) *ᵥ x) i=
      (∑ j,(A i.succ j.succ:ℝ)*x j)-(A i.succ 0:ℝ)/(A 0 0:ℝ)*pivotRow A x :=by
    simp only [Matrix.mulVec,dotProduct,realShape,remainder,Rat.cast_sub,Rat.cast_mul,Rat.cast_div,sub_mul,Finset.sum_sub_distrib,pivotRow,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl;intro j _;ring
  have cross : (∑ i,x i*((A i.succ 0:ℝ)/(A 0 0:ℝ)*pivotRow A x))=pivotRow A x^2/(A 0 0:ℝ) :=by
    calc
      _ = (∑ i,(A 0 i.succ:ℝ)*x i)*(pivotRow A x/(A 0 0:ℝ)) :=by
        rw [Finset.sum_mul];apply Finset.sum_congr rfl;intro i _;rw [hs.apply i.succ 0];ring
      _ = _ :=by change pivotRow A x*(pivotRow A x/(A 0 0:ℝ))=_;ring
  unfold energy;rw [dotProduct];simp only [row,mul_sub,Finset.sum_sub_distrib,cross,tailEnergy]
theorem completeSquare {n : ℕ} (A : Mat (n+1)) (hs : A.IsSymm) (h : 0 < A 0 0) (t : ℝ) (x : Fin n→ℝ) :
    energy A (Fin.cons t x)=(A 0 0:ℝ)*(t+pivotRow A x/(A 0 0:ℝ))^2+energy (remainder A) x :=by
  rw [splitEnergy A hs,remainderEnergy A hs]
  have ne : (A 0 0:ℝ)≠0 :=by exact_mod_cast h.ne'
  field_simp;ring
def positive {n : ℕ} (A : Mat n) := ∀ x : Fin n→ℝ,x ≠ 0 → 0 < energy A x
theorem pivotPositive {n : ℕ} (A : Mat (n+1)) (pos : positive A) : 0 < A 0 0 :=by
  let x : Fin (n+1)→ℝ :=Fin.cons (1:ℝ) (0 : Fin n→ℝ)
  have nz : x ≠ 0 :=by intro h;have hh:=congrFun h 0;norm_num [x] at hh
  have hh:=pos x nz
  change 0 < Fin.cons (1:ℝ) (0 : Fin n→ℝ) ⬝ᵥ (realShape A *ᵥ Fin.cons (1:ℝ) (0 : Fin n→ℝ)) at hh
  simpa [Matrix.mulVec,dotProduct,Fin.sum_univ_succ,realShape] using hh
theorem remainderPositive {n : ℕ} (A : Mat (n+1)) (hs : A.IsSymm) (pos : positive A) :
    (remainder A).IsSymm ∧ positive (remainder A) :=by
  refine ⟨Matrix.IsSymm.ext (fun i j=>?_),?_⟩
  · change A j.succ i.succ-A j.succ 0*A 0 i.succ/A 0 0=A i.succ j.succ-A i.succ 0*A 0 j.succ/A 0 0
    rw [hs.apply j.succ i.succ,hs.apply j.succ 0,hs.apply i.succ 0];ring
  · intro x hx
    let t:=-(pivotRow A x/(A 0 0:ℝ))
    have nz : (Fin.cons t x : Fin (n+1)→ℝ) ≠ 0 :=by
      intro h;apply hx;funext i;have hh:=congrFun h i.succ;simpa using hh
    have hh:=pos _ nz
    rw [completeSquare A hs (pivotPositive A pos)] at hh
    simpa [t] using hh
end PackingRationalMetric
end
end

section
open Finset Matrix
open EdgeSublinearMWIS.Main.GLS EllipsoidRounding RationalRounding
noncomputable section
namespace PackingRationalMetric
def root (q : ℚ) : ℚ := sqrtUpper q (2*q.den)
theorem rootBounds (q : ℚ) (h : 0 < q) : (q:ℝ) ≤ (root q:ℝ)^2 ∧ (root q:ℝ)^2 ≤ 4*(q:ℝ) :=by
  have qR : (0:ℝ) < q :=by exact_mod_cast h
  have d : (0:ℝ) < q.den :=by exact_mod_cast q.den_pos
  have d1 : 1 ≤ (q.den:ℝ) :=by exact_mod_cast q.den_pos
  have a : (1:ℤ) ≤ q.num :=Rat.num_pos.mpr h
  have aR : (1:ℝ) ≤ q.num :=by exact_mod_cast a
  have rep : (q.num:ℝ)/(q.den:ℝ)=(q:ℝ) :=by exact_mod_cast q.num_div_den
  have qd : 1 ≤ (q:ℝ)*(q.den:ℝ) :=by rw [←(div_eq_iff d.ne').mp rep];exact aR
  have qd2 : 1 ≤ (q:ℝ)*(q.den:ℝ)^2 :=by
    calc
      _ ≤ (q:ℝ)*(q.den:ℝ)*(q.den:ℝ) :=one_le_mul_of_one_le_of_one_le qd d1
      _ = _ :=by ring
  have base : 1/(q.den:ℝ) ≤ Real.sqrt (q:ℝ) :=by
    apply (div_le_iff₀ d).2
    have sqr:=Real.sq_sqrt qR.le
    have t : 1 ≤ (Real.sqrt (q:ℝ)*(q.den:ℝ))^2 :=by rwa [mul_pow,sqr]
    have t0 : 0 ≤ Real.sqrt (q:ℝ)*(q.den:ℝ) :=by positivity
    nlinarith only [t,t0]
  have est:=sqrtUpper_bounds q h.le (2*q.den) (Nat.mul_pos (by decide) q.den_pos)
  have err : 2/((2*q.den:ℕ):ℝ)=1/(q.den:ℝ) :=by push_cast;ring
  rw [err] at est
  have r0:=Real.sqrt_nonneg (q:ℝ)
  have r1 : Real.sqrt (q:ℝ) ≤ (root q:ℝ) :=est.1
  have r2 : (root q:ℝ) ≤ 2*Real.sqrt (q:ℝ) :=by change (sqrtUpper q (2*q.den):ℝ) ≤ _;linarith only [est.2,base]
  have s:=Real.sq_sqrt qR.le
  constructor
  · calc _ = Real.sqrt (q:ℝ)^2 :=s.symm
         _ ≤ _ :=pow_le_pow_left₀ r0 r1 _
  · calc _ ≤ (2*Real.sqrt (q:ℝ))^2 :=pow_le_pow_left₀ (r0.trans r1) r2 _
         _ = _ :=by rw [mul_pow,s];ring

def firstLine {n : ℕ} (A : Mat (n+1)) : Fin (n+1)→ℚ :=
  Fin.cons (root (A 0 0)) (fun j=>root (A 0 0)*A 0 j.succ/A 0 0)
def approximate : (n : ℕ)→ Mat n→ Mat n
  | 0,_=>0
  | n+1,A=>Fin.cons (firstLine A) (fun i=>Fin.cons 0 (approximate n (remainder A) i))
theorem firstEvaluation {n : ℕ} (A : Mat (n+1)) (t : ℝ) (x : Fin n→ℝ) :
    (∑ j,(firstLine A j:ℝ)*(Fin.cons t x : Fin (n+1)→ℝ) j)=(root (A 0 0):ℝ)*(t+pivotRow A x/(A 0 0:ℝ)) :=by
  rw [Fin.sum_univ_succ]
  simp only [firstLine,Fin.cons_zero,Fin.cons_succ,Rat.cast_mul,Rat.cast_div,pivotRow,mul_add]
  congr 1
  rw [Finset.sum_div,Finset.mul_sum]
  apply Finset.sum_congr rfl;intro j _;ring
theorem rowNorm {n : ℕ} (A : Mat (n+1)) (t : ℝ) (x : Fin n→ℝ) :
    ∑ i,((realShape (approximate (n+1) A) *ᵥ Fin.cons t x) i)^2=
    ((root (A 0 0):ℝ)*(t+pivotRow A x/(A 0 0:ℝ)))^2+
      ∑ i,((realShape (approximate n (remainder A)) *ᵥ x) i)^2 :=by
  rw [Fin.sum_univ_succ]
  have zero : ((realShape (approximate (n+1) A)) *ᵥ Fin.cons t x) 0= (root (A 0 0):ℝ)*(t+pivotRow A x/(A 0 0:ℝ)) :=by
    simpa only [Matrix.mulVec,dotProduct,approximate,realShape,Fin.cons_zero] using firstEvaluation A t x
  rw [zero]
  congr 1;apply Finset.sum_congr rfl;intro i _
  simp [Matrix.mulVec,dotProduct,realShape,approximate,Fin.sum_univ_succ]
theorem comparison (n : ℕ) (A : Mat n) (hs : A.IsSymm) (pos : positive A) (x : Fin n→ℝ) :
    energy A x ≤ ∑ i,((realShape (approximate n A) *ᵥ x) i)^2 ∧
      (∑ i,((realShape (approximate n A) *ᵥ x) i)^2) ≤ 4*energy A x :=by
  induction n with
  | zero=>simp [energy,dotProduct]
  | succ n ih=>
    have eq : x=Fin.cons (x 0) (fun j=>x j.succ) :=by ext i;refine Fin.cases ?_ (fun j=>?_) i <;> simp
    let v:=fun j : Fin n=>x j.succ
    have h:=remainderPositive A hs pos
    obtain ⟨lo,hi⟩:=ih (remainder A) h.1 h.2 v
    have pivot:=pivotPositive A pos
    obtain ⟨sl,su⟩:=rootBounds (A 0 0) pivot
    have l:=mul_le_mul_of_nonneg_right sl (sq_nonneg (x 0+pivotRow A v/(A 0 0:ℝ)))
    have u:=mul_le_mul_of_nonneg_right su (sq_nonneg (x 0+pivotRow A v/(A 0 0:ℝ)))
    change x=Fin.cons (x 0) v at eq
    constructor
    · rw [eq,rowNorm,completeSquare A hs pivot,mul_pow]
      exact add_le_add l lo
    · rw [eq,rowNorm,completeSquare A hs pivot,mul_pow]
      linarith only [u,hi]
end PackingRationalMetric
end
end

section
noncomputable section
open EdgeSublinearMWIS.Main.GLS.RationalRounding
namespace PackingRationalMetric
def Fits (s : ℕ) (q : ℚ) : Prop := q.num.natAbs ≤ 2^s ∧ q.den ≤ 2^s
theorem widen {s t : ℕ} {q : ℚ} (h : Fits s q) (st : s ≤ t) : Fits t q :=
  ⟨h.1.trans (Nat.pow_le_pow_right (by decide) st),h.2.trans (Nat.pow_le_pow_right (by decide) st)⟩
theorem quotientFits (s : ℕ) (z : ℤ) (d : ℕ) (hd : 0 < d) (hn : z.natAbs ≤ 2^s) (hb : d ≤ 2^s) :
    Fits s ((z:ℚ)/(d:ℚ)) :=by
  have h:=grid_num_den_bound z d hd
  exact ⟨h.1.trans hn,h.2.trans hb⟩
theorem productFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) : Fits (s+t) (q*r) :=by
  let D:=q.den*r.den
  have e : (q.num*r.num:ℤ)/((D:ℕ):ℚ)=q*r :=by
    push_cast;dsimp [D];push_cast;rw [←div_mul_div_comm,q.num_div_den,r.num_div_den]
  rw [←e]
  apply quotientFits _ _ _ (Nat.mul_pos q.den_pos r.den_pos)
  · rw [Int.natAbs_mul,pow_add];exact Nat.mul_le_mul hq.1 hr.1
  · rw [pow_add];exact Nat.mul_le_mul hq.2 hr.2
theorem minusFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) : Fits (s+t+1) (q-r) :=by
  let z:=q.num*(r.den:ℤ)-r.num*(q.den:ℤ)
  let d:=q.den*r.den
  have dQ : 0 < (q.den:ℚ) :=by exact_mod_cast q.den_pos
  have dR : 0 < (r.den:ℚ) :=by exact_mod_cast r.den_pos
  have e : (z:ℚ)/(d:ℚ)=q-r :=by
    calc
      _ = (q.num:ℚ)/q.den-(r.num:ℚ)/r.den :=by dsimp [z,d];push_cast;field_simp
      _ = _ :=by rw [q.num_div_den,r.num_div_den]
  rw [←e]
  apply quotientFits _ _ _ (Nat.mul_pos q.den_pos r.den_pos)
  · have triangle:=Int.natAbs_sub_le (q.num*r.den) (r.num*q.den)
    simp only [Int.natAbs_mul,Int.natAbs_natCast] at triangle
    have u:=Nat.mul_le_mul hq.1 hr.2
    have v:=Nat.mul_le_mul hr.1 hq.2
    change (q.num*(r.den:ℤ)-r.num*(q.den:ℤ)).natAbs ≤ _
    rw [pow_succ,pow_add,Nat.mul_comm (2^t) (2^s)] at *
    omega
  · change q.den*r.den ≤ _;rw [pow_succ,pow_add]
    have b:=Nat.mul_le_mul hq.2 hr.2;omega
theorem divideFits {s t : ℕ} {q r : ℚ} (hq : Fits s q) (hr : Fits t r) (h : 0 < r) : Fits (s+t) (q/r) :=by
  have n:=Rat.num_pos.mpr h
  have hh : Fits t r⁻¹ :=by
    simp only [Fits,Rat.num_inv,Rat.den_inv,Int.sign_eq_one_of_pos n,one_mul,Int.natAbs_natCast,n.ne',if_false]
    exact ⟨hr.2,hr.1⟩
  simpa [div_eq_mul_inv] using productFits hq hh
theorem rootFits {s : ℕ} {q : ℚ} (hq : Fits s q) (h : 0 < q) : Fits (3*s+4) (root q) :=by
  let D:=2*q.den
  have Dpos : 0 < D :=Nat.mul_pos (by decide) q.den_pos
  have Dbound : D ≤ 2^(s+1) :=by dsimp [D];rw [pow_succ,Nat.mul_comm];exact Nat.mul_le_mul_right _ hq.2
  have qpos : 0 < (q.den:ℚ) :=by exact_mod_cast q.den_pos
  have num : q.num ≤ ((2^s:ℕ):ℤ) :=Int.le_natAbs.trans (by exact_mod_cast hq.1)
  have qbound : q ≤ (2:ℚ)^s :=by
    rw [←q.num_div_den];apply (div_le_iff₀ qpos).2
    exact (show (q.num:ℚ) ≤ (2:ℚ)^s by exact_mod_cast num).trans (le_mul_of_one_le_right (by positivity) (by exact_mod_cast q.den_pos))
  have bound : q*(D:ℚ)^2 ≤ ((2^(3*s+2):ℕ):ℚ) :=by
    have db : (D:ℚ) ≤ (2:ℚ)^(s+1) :=by exact_mod_cast Dbound
    calc
      _ ≤ (2:ℚ)^s*((2:ℚ)^(s+1))^2 :=by gcongr
      _ = _ :=by push_cast;rw [←pow_mul,←pow_add];congr 1;omega
  have ceil : ⌈q*(D:ℚ)^2⌉₊ ≤ 2^(3*s+2) :=Nat.ceil_le.mpr bound
  change Fits (3*s+4) (((Nat.sqrt ⌈q*(D:ℚ)^2⌉₊+1:ℕ):ℚ)/(D:ℚ))
  apply quotientFits (3*s+4) (Int.ofNat _) D Dpos
  · change Nat.sqrt ⌈q*(D:ℚ)^2⌉₊+1 ≤ 2^(3*s+4)
    have b:=(Nat.sqrt_le_self _).trans ceil
    have pos : 0 < 2^(3*s+2) :=by positivity
    rw [show 3*s+4=(3*s+2)+2 by omega,pow_add];omega
  · exact Dbound.trans (Nat.pow_le_pow_right (by decide) (by omega))
theorem transformFits (n s : ℕ) (A : Mat n) (hs : A.IsSymm) (pos : positive A) (h : ∀ i j,Fits s (A i j)) :
    ∀ i j,Fits (8^(n+1)*(s+1)) (approximate n A i j) :=by
  induction n generalizing s with
  | zero=>intro i;exact Fin.elim0 i
  | succ n ih=>
    let a:=A 0 0
    have ha:=pivotPositive A pos
    have hs' :=remainderPositive A hs pos
    have rem (i j : Fin n) : Fits (4*s+1) (remainder A i j) :=by
      have h0:=minusFits (h i.succ j.succ) (divideFits (productFits (h i.succ 0) (h 0 j.succ)) (h 0 0) ha)
      rw [show 4*s+1=s+((s+s)+s)+1 by omega];exact h0
    have tail:=ih (4*s+1) (remainder A) hs'.1 hs'.2 rem
    have trans : 8^(n+1)*(4*s+1+1) ≤ 8^(n+1+1)*(s+1) :=by
      rw [pow_succ (a:=8) (n:=n+1)];nlinarith only [Nat.zero_le (8^(n+1))]
    have short : 5*s+4 ≤ 8^(n+1+1)*(s+1) :=by
      have one : 1 ≤ 8^(n+1) :=Nat.one_le_pow _ _ (by decide)
      rw [pow_succ (a:=8) (n:=n+1)]
      nlinarith only [one,Nat.mul_le_mul_right (s+1) one]
    intro i j;refine Fin.cases ?_ (fun i=>?_) i
    · refine Fin.cases ?_ (fun j=>?_) j
      · exact widen (rootFits (h 0 0) ha) (by omega)
      · exact widen (divideFits (productFits (rootFits (h 0 0) ha) (h 0 j.succ)) (h 0 0) ha) (by omega)
    · refine Fin.cases ?_ (fun j=>?_) j
      · change Fits _ 0;simp [Fits,Nat.one_le_two_pow]
      · exact widen (tail i j) trans
end PackingRationalMetric
end
end

section
noncomputable section
open Matrix Finset EdgeSublinearMWIS.Main.GLS
open EllipsoidRounding EllipsoidDeterminant
namespace PackingRationalMetric
theorem energyDet {n : ℕ} (A X : Matrix (Fin n) (Fin n) ℝ) (hA : A.PosDef)
    (h : ∀ v : Fin n→ℝ,v ⬝ᵥ (A *ᵥ v) ≤ ∑ i,(X.mulVec v i)^2) :
    A.det ≤ X.det^2 :=by
  have inj : Function.Injective X.mulVec :=by
    intro v w vw
    by_contra nv
    have nz:=sub_ne_zero.mpr nv
    have p : 0 < (v-w) ⬝ᵥ (A *ᵥ (v-w)) :=by simpa using hA.dotProduct_mulVec_pos nz
    have e : X *ᵥ (v-w)=0 :=by rw [Matrix.mulVec_sub,vw,sub_self]
    have hh:=h (v-w);rw [e] at hh;simp only [Pi.zero_apply,zero_pow (by decide : 2≠0),Finset.sum_const_zero] at hh;exact (not_lt_of_ge hh) p
  have pd : (Xᴴ * X).PosDef :=Matrix.PosDef.conjTranspose_mul_self X inj
  have gram (v : Fin n→ℝ) : v ⬝ᵥ ((Xᴴ*X) *ᵥ v)=∑ i,(X.mulVec v i)^2 :=by
    rw [←Matrix.mulVec_mulVec,dotProduct_mulVec]
    simp [Matrix.vecMul,Matrix.mulVec,dotProduct,conjTranspose,pow_two,mul_comm]
  have le:=det_le_relative_pow pd hA 1 (fun v=>by rw [one_mul,gram];exact h v)
  simpa [Matrix.det_mul,pow_two] using le
theorem existence (n s : ℕ) (A : Mat n) (pd : (realShape A).PosDef) (size : ∀ i j,(A i j).num.natAbs ≤ 2^s ∧ (A i j).den ≤ 2^s) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ,
      (∀ i j,(X i j).num.natAbs ≤ 2^(8^(n+1)*(s+1)) ∧ (X i j).den ≤ 2^(8^(n+1)*(s+1))) ∧
      (∀ z : Fin n→ℝ,z ⬝ᵥ (realShape A *ᵥ z) ≤ ∑ i,((realShape X) *ᵥ z) i ^ 2 ∧
        (∑ i,((realShape X) *ᵥ z) i ^ 2) ≤ 4*(z ⬝ᵥ (realShape A *ᵥ z))) ∧
      (realShape A).det ≤ (realShape X).det^2 :=by
  have symm : A.IsSymm :=by
    apply Matrix.IsSymm.ext
    intro i j;have hh:=(Matrix.isHermitian_iff_isSymm.mp pd.1).apply i j
    change (A j i:ℝ)=(A i j:ℝ) at hh;exact_mod_cast hh
  have pos : positive A :=by intro z hz;simpa [energy] using pd.dotProduct_mulVec_pos hz
  let X:=approximate n A
  have h:=comparison n A symm pos
  exact ⟨X,transformFits n s A symm pos size,h,energyDet _ _ pd fun z=>(h z).1⟩
end PackingRationalMetric
end
end

open Matrix EdgeSublinearMWIS.Main.GLS.EllipsoidRounding
theorem solution (n s : ℕ) (A : Matrix (Fin n) (Fin n) ℚ) (pd : (realShape A).PosDef) (size : ∀ i j,(A i j).num.natAbs ≤ 2^s ∧ (A i j).den ≤ 2^s) :
    ∃ X : Matrix (Fin n) (Fin n) ℚ,
      (∀ i j,(X i j).num.natAbs ≤ 2^(8^(n+1)*(s+1)) ∧ (X i j).den ≤ 2^(8^(n+1)*(s+1))) ∧
      (∀ z : Fin n→ℝ,z ⬝ᵥ (realShape A *ᵥ z) ≤ ∑ i,((realShape X) *ᵥ z) i ^ 2 ∧
        (∑ i,((realShape X) *ᵥ z) i ^ 2) ≤ 4*(z ⬝ᵥ (realShape A *ᵥ z))) ∧
      (realShape A).det ≤ (realShape X).det^2 := PackingRationalMetric.existence n s A pd size
