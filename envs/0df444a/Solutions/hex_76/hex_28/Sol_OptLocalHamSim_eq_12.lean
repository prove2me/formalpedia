-- Prove2me | solution 1 for OptLocalHamSim.eq_12
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-11-29T07:19:18.942154+00:00
-- url     : https://prove2.me/submissions/0f5c4d66-5c65-4748-b0cf-61387ea54115

import Mathlib
import Definitions.hex_85.hex_3d.Def_OptLocalHamSim_Dph

open scoped Matrix

open OptLocalHamSim

namespace P2MHole01_030af16a
theorem solution (z : ℂ) (b : Bool) : ‖Dph z b b‖ = (1 : ℝ) := by
  simp [Dph]
  split_ifs
  · simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
  · simp [Complex.norm_exp, Complex.mul_re, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im]
end P2MHole01_030af16a

/-- Each diagonal entry of `Dph z` is a pure phase `exp (I * t)` with `t : ℝ`
    (`t = arg z ± arccos ‖z‖`), hence has modulus 1. -/
theorem entry_unit_modulus (z : ℂ) (b : Bool) : ‖(Dph z) b b‖ = 1 := by
  (first | exact P2MHole01_030af16a.solution z b | (apply P2MHole01_030af16a.solution <;> assumption))

namespace P2MHole02_a4eca31a
theorem solution (d : Bool → ℂ) (hd : ∀ (i : Bool), ‖d i‖ = (1 : ℝ)) :
  Matrix.diagonal d ∈ Matrix.unitaryGroup Bool ℂ := by
  have hnorm : ∀ (i : Bool), (Complex.normSq (d i) : ℂ) = 1 := fun i => by
    rw [Complex.ofReal_eq_one, ← Complex.sq_norm (d i), hd i]
    <;> norm_num
  simp only [Matrix.unitaryGroup]
  constructor
  · funext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
    cases i <;> cases j <;> simp
    <;> (rw [← Complex.normSq_eq_conj_mul_self]
      <;> exact hnorm ?_)
  · funext i j
    simp [Matrix.diagonal_apply, Matrix.one_apply]
    cases i <;> cases j <;> simp
    <;> (rw [mul_comm, ← Complex.normSq_eq_conj_mul_self]
      <;> exact hnorm ?_)
end P2MHole02_a4eca31a

/-- A diagonal matrix all of whose diagonal entries have modulus 1 is unitary
    (plain-variable version of the first conjunct). -/
theorem diagonal_unitary (d : Bool → ℂ) (hd : ∀ i, ‖d i‖ = 1) :
    Matrix.diagonal d ∈ Matrix.unitaryGroup Bool ℂ := by
  (first | exact P2MHole02_a4eca31a.solution d hd | (apply P2MHole02_a4eca31a.solution <;> assumption))

namespace P2MHole03_214a2e3e
-- Sum over Bool is the sum over its two values (Fintype.univ Bool = {true, false}).
lemma sumBool (f : Bool → ℂ) : (∑ i : Bool, f i) = f true + f false := by
  simp

theorem solution (z : ℂ) :
  star plusVec ⬝ᵥ Dph z *ᵥ plusVec = (Dph z false false + Dph z true true) / (2 : ℂ) := by
  set c : ℂ := (1 / Real.sqrt 2 : ℂ) with hc_def
  -- (i) plusVec is the constant vector c
  have hPlusVec (b : Bool) : plusVec b = c := by
    simp [plusVec, hc_def]
  -- (ii) c is real, so its star is itself
  have hStarC : star c = c := by
    simp [hc_def, Complex.conj_ofReal]
  -- (iii) c * c = 1/2, from the real fact (sqrt 2)^2 = 2
  have hCC : c * c = (1 / 2 : ℂ) := by
    have h : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = (2 : ℂ) := by
      rw [← Complex.ofReal_mul]
      rw [show (Real.sqrt 2 : ℝ) * (Real.sqrt 2 : ℝ) = 2 from
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      rfl
    rw [hc_def]
    have : (1 / (Real.sqrt 2 : ℂ)) * (1 / (Real.sqrt 2 : ℂ)) =
        1 / ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by
      rw [div_mul_div_comm, mul_one]
    rw [this, h]
    <;> norm_num
  -- (i') expand the bilinear form: LHS = ∑_i ∑_j conj(plusVec i) · Dph_ij · plusVec_j
  have h1 : star plusVec ⬝ᵥ Dph z *ᵥ plusVec =
      c * (Dph z true true * c) + c * (Dph z false false * c) := by
    simp [sumBool, dotProduct, Matrix.mulVec, hPlusVec, hStarC, Dph, Matrix.diagonal]
  -- (ii') collect the two c's
  have h2 : c * (Dph z true true * c) + c * (Dph z false false * c) =
      (c * c) * (Dph z true true + Dph z false false) := by
    ring
  -- (iii') use c * c = 1/2
  have h3 : (c * c) * (Dph z true true + Dph z false false) =
      (1 / 2 : ℂ) * (Dph z true true + Dph z false false) := by
    rw [hCC]
  -- (iv') rewrite 1/2 * (a + b) as (a + b) / 2
  have h4 : (1 / 2 : ℂ) * (Dph z true true + Dph z false false) =
      (Dph z false false + Dph z true true) / (2 : ℂ) := by
    ring
  exact Eq.trans (Eq.trans (Eq.trans h1 h2) h3) h4
end P2MHole03_214a2e3e

/-- ⟨+|Dph z|+⟩ is the average of the two diagonal entries: `plusVec` is the
    constant vector `(1/√2, 1/√2)` and `Dph z` is diagonal. -/
theorem dot_eq_avg (z : ℂ) :
    star plusVec ⬝ᵥ (Dph z *ᵥ plusVec) = ((Dph z) false false + (Dph z) true true) / 2 := by
  (first | exact P2MHole03_214a2e3e.solution z | (apply P2MHole03_214a2e3e.solution <;> assumption))

namespace P2MHole04_bc4a1335
theorem solution (z : ℂ) :
  (Dph z false false + Dph z true true) / (2 : ℂ) =
    Complex.exp (Complex.I * ↑z.arg) * ↑(Real.cos (Real.arccos ‖z‖)) := by
  simp [Dph]
  push_cast
  ring_nf
  rw [Complex.exp_add]
  rw [show Complex.I * ↑(z.arg : ℝ) - Complex.I * ↑(Real.arccos ‖z‖ : ℝ) =
          Complex.I * ↑(z.arg : ℝ) + -(Complex.I * ↑(Real.arccos ‖z‖ : ℝ)) by ring]
  rw [Complex.exp_add]
  simp only [Complex.cos]
  have h1 : Complex.exp (↑(Real.arccos ‖z‖ : ℝ) * Complex.I) =
          Complex.exp (Complex.I * ↑(Real.arccos ‖z‖ : ℝ)) := by
    rw [mul_comm]
  have h2 : Complex.exp (-↑(Real.arccos ‖z‖ : ℝ) * Complex.I) =
          Complex.exp (-(Complex.I * ↑(Real.arccos ‖z‖ : ℝ))) := by
    rw [neg_mul, mul_comm]
  rw [h1, h2]
  ring
end P2MHole04_bc4a1335

/-- The two-phase average identity with ϕ = arg z, θ = arccos ‖z‖:
    `(e^{i(ϕ+θ)} + e^{i(ϕ−θ)}) / 2 = e^{iϕ} · cos θ`. -/
-- riskiest
theorem avg_eq_cos (z : ℂ) :
    ((Dph z) false false + (Dph z) true true) / 2 =
      Complex.exp (Complex.I * (Complex.arg z : ℂ)) * (Real.cos (Real.arccos ‖z‖) : ℂ) := by
  (first | exact P2MHole04_bc4a1335.solution z | (apply P2MHole04_bc4a1335.solution <;> assumption))

namespace P2MHole05_78916dd0
theorem solution (z : ℂ) (hz : ‖z‖ ≤ (1 : ℝ)) : Real.cos (Real.arccos ‖z‖) = ‖z‖ := by
  grind only [Real.arccos_eq_arcsin, Real.cos_arccos, norm_nonneg]
end P2MHole05_78916dd0

/-- `cos (arccos ‖z‖) = ‖z‖` on the domain `[−1, 1]`, which holds here since
    `0 ≤ ‖z‖ ≤ 1`. -/
theorem cos_arccos_norm (z : ℂ) (hz : ‖z‖ ≤ 1) : Real.cos (Real.arccos ‖z‖) = ‖z‖ := by
  (first | exact P2MHole05_78916dd0.solution z hz | (apply P2MHole05_78916dd0.solution <;> assumption))

namespace P2MHole06_768ff5c1
theorem solution (z : ℂ) : z = ↑‖z‖ * Complex.exp (Complex.I * ↑z.arg) := by
  grind only [Complex.norm_mul_exp_arg_mul_I]
end P2MHole06_768ff5c1

/-- Polar form of a complex number: `z = ‖z‖ · e^{i arg z}`. -/
theorem z_polar (z : ℂ) : z = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
  (first | exact P2MHole06_768ff5c1.solution z | (apply P2MHole06_768ff5c1.solution <;> assumption))

/-- **Eq. (12)**, Shen, Wu, Yao, Yuan, Zhang, *Toward an Optimal Quantum Algorithm for Geometrically Local Hamiltonian
Simulation*, STOC 2027 submission (held version, sha256 44a9768a…), p.12. For z_c ∈ ℂ with |z_c| ≤ 1, ϕ := arg z_c ∈ (−π, π] (ϕ := 0 at zero) and
θ := arccos |z_c| define a diagonal unitary with the required matrix element:
D_ph(z_c) := diag(e^{i(ϕ+θ)}, e^{i(ϕ−θ)}), ⟨+|D_ph(z_c)|+⟩ = z_c.

**Formalization Note** `⟨+|M|+⟩` is `star plusVec ⬝ᵥ (M *ᵥ plusVec)` with `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
theorem solution (z : ℂ) (hz : ‖z‖ ≤ 1) :
    Dph z ∈ Matrix.unitaryGroup Bool ℂ ∧ star plusVec ⬝ᵥ (Dph z *ᵥ plusVec) = z := by
  constructor
  · let d (i : Bool) : ℂ := (Dph z) i i
    have hd (i : Bool) : ‖d i‖ = 1 := entry_unit_modulus z i
    have hA : Dph z = Matrix.diagonal d := by ext i j; simp [Dph, d]
    simpa [hA] using diagonal_unitary d hd
  · calc
      star plusVec ⬝ᵥ (Dph z *ᵥ plusVec)
        = ((Dph z) false false + (Dph z) true true) / 2 := dot_eq_avg z
      _ = Complex.exp (Complex.I * (Complex.arg z : ℂ)) * (Real.cos (Real.arccos ‖z‖) : ℂ) :=
          avg_eq_cos z
      _ = (‖z‖ : ℂ) * Complex.exp (Complex.I * (Complex.arg z : ℂ)) := by
          rw [cos_arccos_norm z hz]
          ring
      _ = z := (z_polar z).symm
