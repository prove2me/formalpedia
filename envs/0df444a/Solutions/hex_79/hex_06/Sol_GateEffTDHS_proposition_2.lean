-- Prove2me | solution 1 for GateEffTDHS.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:02:07.697329+00:00
-- url     : https://prove2.me/submissions/25f41bfd-1e98-4350-b372-b85855947a9e

import Definitions.hex_8b.hex_27.Def_GateEffTDHS_OracleAlgorithm

open scoped Matrix.Norms.L2Operator

open GateEffTDHS
open TDHamSim.QueryOptimal

namespace Prop2Aux

open Set Filter Topology

variable {n : ℕ}

/-- Uniqueness of the propagator of a bounded Hamiltonian (Grönwall). -/
lemma propagator_unique (H : ℝ → Mat (Bits n)) (T α : ℝ)
    (hH : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ α) (U V : ℝ → Mat (Bits n))
    (hU : IsPropagator H U T) (hV : IsPropagator H V T) :
    ∀ t ∈ Icc 0 T, U t = V t := by
  have key := eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (E := Mat (Bits n))
    (f := fun t => U t - V t) (f' := fun t => (-Complex.I) • (H t * (U t - V t))) (K := α)
    (a := 0) (b := T) (hU.2.1.sub hV.2.1) ?_ (by simp [hU.1, hV.1]) ?_
  · intro t ht
    exact sub_eq_zero.mp (key t ht)
  · intro x hx
    have h1 := (hU.2.2 x (Ico_subset_Icc_self hx)).sub (hV.2.2 x (Ico_subset_Icc_self hx))
    have h2 : (-Complex.I) • (H x * U x) - (-Complex.I) • (H x * V x) =
        (-Complex.I) • (H x * (U x - V x)) := by
      rw [mul_sub, smul_sub]
    rw [h2] at h1
    exact h1.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hx)
  · intro x hx
    rw [norm_smul, norm_neg, Complex.norm_I, one_mul]
    calc ‖H x * (U x - V x)‖ ≤ ‖H x‖ * ‖U x - V x‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ α * ‖U x - V x‖ :=
          mul_le_mul_of_nonneg_right (hH x (Ico_subset_Icc_self hx)) (norm_nonneg _)

lemma propagator_eq (H : ℝ → Mat (Bits n)) (T α : ℝ) (hT : 0 < T)
    (hH : ∀ t ∈ Icc 0 T, ‖H t‖ ≤ α) (U : ℝ → Mat (Bits n)) (hU : IsPropagator H U T) :
    propagator H T T = U T := by
  unfold propagator
  rw [if_neg hT.ne']
  have hex : ∃ U, IsPropagator H U T := ⟨U, hU⟩
  have hspec := Classical.epsilon_spec hex
  exact propagator_unique H T α hH _ U hspec hU T ⟨hT.le, le_rfl⟩

/-- The propagator of a scalar Hamiltonian `h(t) · 1` is `exp(−i F(t)) · 1`, `F' = h`. -/
lemma scalar_prop (h F : ℝ → ℝ) (hF : ∀ t, HasDerivAt F (h t) t) (hF0 : F 0 = 0) (T : ℝ) :
    IsPropagator (fun t => ((h t : ℝ) : ℂ) • (1 : Mat (Bits n)))
      (fun t => Complex.exp (-Complex.I * (F t : ℂ)) • (1 : Mat (Bits n))) T := by
  have hc : ∀ t, HasDerivAt (fun t : ℝ => Complex.exp (-Complex.I * (F t : ℂ)))
      (Complex.exp (-Complex.I * (F t : ℂ)) * (-Complex.I * (h t : ℂ))) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => ((F t : ℝ) : ℂ)) ((h t : ℝ) : ℂ) t := (hF t).ofReal_comp
    exact (h1.const_mul (-Complex.I)).cexp
  have hU : ∀ t, HasDerivAt (fun t => Complex.exp (-Complex.I * (F t : ℂ)) • (1 : Mat (Bits n)))
      ((Complex.exp (-Complex.I * (F t : ℂ)) * (-Complex.I * (h t : ℂ))) • (1 : Mat (Bits n))) t :=
    fun t => (hc t).smul_const (1 : Mat (Bits n))
  refine ⟨?_, ?_, ?_⟩
  · simp [hF0]
  · exact fun t _ => (hU t).continuousAt.continuousWithinAt
  · intro t _
    have heq : (-Complex.I) • ((((h t : ℝ) : ℂ) • (1 : Mat (Bits n))) *
        (Complex.exp (-Complex.I * (F t : ℂ)) • (1 : Mat (Bits n)))) =
        (Complex.exp (-Complex.I * (F t : ℂ)) * (-Complex.I * (h t : ℂ))) • (1 : Mat (Bits n)) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, smul_smul]
      congr 1
      ring
    show HasDerivWithinAt _ ((-Complex.I) • ((((h t : ℝ) : ℂ) • (1 : Mat (Bits n))) *
        (Complex.exp (-Complex.I * (F t : ℂ)) • (1 : Mat (Bits n))))) _ _
    rw [heq]
    exact (hU t).hasDerivWithinAt

/-- Flip the first qubit of the `a`-qubit register. -/
def flipA {a : ℕ} (ha : 1 ≤ a) (p : Bits a) : Bits a :=
  Function.update p ⟨0, ha⟩ (!(p ⟨0, ha⟩))

lemma flipA_flipA {a : ℕ} (ha : 1 ≤ a) (p : Bits a) : flipA ha (flipA ha p) = p := by
  funext i
  unfold flipA
  by_cases hi : i = ⟨0, ha⟩
  · subst hi; simp
  · simp [Function.update_of_ne hi]

lemma flipA_ne {a : ℕ} (ha : 1 ≤ a) (p : Bits a) : flipA ha p ≠ p := by
  intro h
  have := congrFun h ⟨0, ha⟩
  unfold flipA at this
  simp at this

/-- The oracle block `X ⊗ 1` (first qubit of `A` flipped): Hermitian, unitary, zero `0`-block. -/
def Oflip {a : ℕ} (ha : 1 ≤ a) : Mat (Bits a × Bits n) :=
  fun u w => if w.1 = flipA ha u.1 ∧ w.2 = u.2 then 1 else 0

lemma Oflip_herm {a : ℕ} (ha : 1 ≤ a) : (Oflip (n := n) ha).IsHermitian := by
  ext ⟨p, x⟩ ⟨q, y⟩
  simp only [Matrix.conjTranspose_apply, Oflip]
  have : (p = flipA ha q ∧ x = y) ↔ (q = flipA ha p ∧ y = x) := by
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, flipA_flipA], h2.symm⟩
    · rintro ⟨h1, h2⟩; exact ⟨by rw [h1, flipA_flipA], h2.symm⟩
  by_cases h : q = flipA ha p ∧ y = x
  · rw [if_pos (this.mpr h), if_pos h]; simp
  · rw [if_neg (fun h' => h (this.mp h')), if_neg h]; simp

lemma Oflip_sq {a : ℕ} (ha : 1 ≤ a) : Oflip (n := n) ha * Oflip ha = 1 := by
  ext ⟨p, x⟩ ⟨q, y⟩
  simp only [Matrix.mul_apply, Oflip, Matrix.one_apply]
  rw [Finset.sum_eq_single (flipA ha p, x)]
  · simp only [and_self, if_true, one_mul, flipA_flipA, Prod.mk.injEq]
    by_cases h : q = p ∧ y = x
    · rw [if_pos h, if_pos ⟨h.1.symm, h.2.symm⟩]
    · rw [if_neg h, if_neg (fun h' => h ⟨h'.1.symm, h'.2.symm⟩)]
  · rintro ⟨r, w⟩ _ hrw
    rw [if_neg, zero_mul]
    rintro ⟨h1, h2⟩
    exact hrw (Prod.ext h1 h2)
  · simp

lemma Oflip_unitary {a : ℕ} (ha : 1 ≤ a) : IsUnitary (Oflip (n := n) ha) := by
  have h := Oflip_herm (n := n) ha
  unfold IsUnitary
  rw [h.eq]
  exact ⟨Oflip_sq ha, Oflip_sq ha⟩

lemma Oflip_block {a : ℕ} (ha : 1 ≤ a) (x y : Bits n) :
    Oflip (n := n) ha ((fun _ => false), x) ((fun _ => false), y) = 0 := by
  simp only [Oflip]
  rw [if_neg]
  rintro ⟨h1, _⟩
  exact flipA_ne ha _ h1.symm

/-- A scalar Hamiltonian `h(t) · 1` vanishing on the grid has `Oflip` as HAM-T oracle. -/
lemma isHAMT_scalar {a : ℕ} (ha : 1 ≤ a) (J : ℕ) (h : ℝ → ℝ) (α T : ℝ)
    (hgrid : ∀ j : Fin J, h (grid J T j) = 0) :
    IsHAMT (fun t => ((h t : ℝ) : ℂ) • (1 : Mat (Bits n))) α T (fun _ : Fin J => Oflip ha) := by
  intro j
  refine ⟨Oflip_herm ha, Oflip_unitary ha, fun x y => ?_⟩
  show Oflip ha ((fun _ => false), x) ((fun _ => false), y) =
    (α : ℂ)⁻¹ * ((((h (grid J T j)) : ℝ) : ℂ) • (1 : Mat (Bits n))) x y
  rw [Oflip_block, hgrid j]
  simp

lemma norm_scalar (c : ℂ) : ‖c • (1 : Mat (Bits n))‖ = ‖c‖ := by
  rw [norm_smul, norm_one, mul_one]

/-- A real scalar Hamiltonian is a Hamiltonian in the sense of (2). -/
lemma isHam_scalar (h : ℝ → ℝ) (α β T : ℝ) (hb : ∀ t ∈ Icc 0 T, |h t| ≤ α)
    (hl : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, |h t - h s| ≤ β * |t - s|) :
    IsHamiltonian (fun t => ((h t : ℝ) : ℂ) • (1 : Mat (Bits n))) α β T := by
  refine ⟨fun t ht => ⟨?_, ?_⟩, fun s hs t ht => ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]
  · unfold opNorm
    rw [norm_scalar, Complex.norm_real, Real.norm_eq_abs]
    exact hb t ht
  · unfold opNorm
    rw [← sub_smul, ← Complex.ofReal_sub, norm_scalar, Complex.norm_real, Real.norm_eq_abs]
    exact hl s hs t ht

lemma sin_bound (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1 / 2) : ε < Real.sin (4 * ε / Real.pi) := by
  have hpi1 := Real.pi_gt_d2
  have hpi2 := Real.pi_lt_d2
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hx : 0 < 4 * ε / Real.pi := by positivity
  have h1 := Real.sin_gt_sub_cube hx
  have h2 : ε ≤ 4 * ε / Real.pi - (4 * ε / Real.pi) ^ 3 / 6 := by
    have hp2 : Real.pi ^ 2 > 9.8 := by nlinarith
    have h4 : 6 * Real.pi ^ 2 * (4 - Real.pi) > 49 := by nlinarith
    have h5 : 64 * ε ^ 2 ≤ 16 := by nlinarith
    rw [div_pow, show (4 * ε) ^ 3 = 64 * ε ^ 3 by ring]
    rw [show 4 * ε / Real.pi - 64 * ε ^ 3 / Real.pi ^ 3 / 6 =
      (24 * ε * Real.pi ^ 2 - 64 * ε ^ 3) / (6 * Real.pi ^ 3) by field_simp; ring]
    rw [le_div_iff₀ (by positivity)]
    nlinarith [mul_pos hε (show (0:ℝ) < 6 * Real.pi ^ 2 * (4 - Real.pi) - 64 * ε ^ 2 by linarith)]
  linarith

lemma coord_zeroIn {κ : Type} [Fintype κ] [DecidableEq κ] (z : κ) (v : Ket (Bits n)) (x : Bits n) :
    (zeroIn z v).ofLp (z, x) = v.ofLp x := by
  simp [zeroIn]

lemma coord_act_scalar (c : ℂ) (x : Bits n) :
    (act (c • (1 : Mat (Bits n))) (EuclideanSpace.single x (1 : ℂ))).ofLp x = c := by
  simp [act, Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply,
    EuclideanSpace.single_apply]

lemma part1 (a m : ℕ) (α β T ε : ℝ) (κ : Type) [Fintype κ] [DecidableEq κ] (z : κ)
    (Alg : OracleAlgorithm n a m κ) (ha : 1 ≤ a) (hα : 0 < α) (hβ : 0 ≤ β) (hε : 0 < ε)
    (hε1 : ε ≤ 1 / 2) (hεT : ε ≤ α * T / 8) (hAlg : ApproximatesEvolution z Alg α β T ε) :
    β * T ^ 2 / (16 * ε) ≤ (2 ^ m : ℝ) := by
  by_contra hcon
  push Not at hcon
  have hT : 0 < T := by
    by_contra hT
    push Not at hT
    nlinarith
  have hpi0 : 0 < Real.pi := Real.pi_pos
  have hpi1 := Real.pi_gt_d2
  set J : ℕ := 2 ^ m with hJdef
  have hJpos : (0 : ℝ) < (J : ℝ) := by positivity
  have hJc : ((J : ℕ) : ℝ) = (2 : ℝ) ^ m := by rw [hJdef]; push_cast; ring
  set ω : ℝ := 2 * Real.pi * (J : ℝ) / T with hωdef
  have hω : 0 < ω := by positivity
  set lam : ℝ := 8 * ε / (Real.pi * T) with hlamdef
  have hlam : 0 < lam := by positivity
  set h2 : ℝ → ℝ := fun t => lam * (1 - Real.cos (ω * t)) with hh2
  set F2 : ℝ → ℝ := fun t => lam * (t - Real.sin (ω * t) / ω) with hF2def
  have hF2 : ∀ t, HasDerivAt F2 (h2 t) t := by
    intro t
    have h1 : HasDerivAt (fun t => Real.sin (ω * t)) (Real.cos (ω * t) * ω) t := by
      have := ((hasDerivAt_id t).const_mul ω).sin
      simpa using this
    have h2' : HasDerivAt (fun y => lam * (y - Real.sin (ω * y) / ω))
        (lam * (1 - Real.cos (ω * t) * ω / ω)) t :=
      ((hasDerivAt_id' t).sub (h1.div_const ω)).const_mul lam
    have hfun : F2 = fun y => lam * (y - Real.sin (ω * y) / ω) := hF2def
    have hval : h2 t = lam * (1 - Real.cos (ω * t) * ω / ω) := by
      simp only [hh2]
      field_simp
    rw [hfun, hval]
    exact h2'
  have hF20 : F2 0 = 0 := by simp [hF2def]
  have hF2T : F2 T = 8 * ε / Real.pi := by
    have h1 : ω * T = ((2 * J : ℕ) : ℝ) * Real.pi := by
      rw [hωdef]; push_cast; field_simp
    simp only [hF2def]
    rw [h1, Real.sin_nat_mul_pi, zero_div, sub_zero, hlamdef]
    field_simp
  have hgrid2 : ∀ j : Fin J, h2 (grid J T j) = 0 := by
    intro j
    have h1 : ω * grid J T j = (j : ℕ) * (2 * Real.pi) := by
      simp only [hωdef, grid]
      field_simp
    simp only [hh2]
    rw [h1, Real.cos_nat_mul_two_pi, sub_self, mul_zero]
  -- the two Hamiltonians
  have hHam1 : IsHamiltonian (fun t => (((fun _ : ℝ => (0 : ℝ)) t : ℝ) : ℂ) • (1 : Mat (Bits n)))
      α β T :=
    isHam_scalar _ α β T (fun t _ => by simp [hα.le])
      (fun s _ t _ => by simp; positivity)
  have hHam2 : IsHamiltonian (fun t => ((h2 t : ℝ) : ℂ) • (1 : Mat (Bits n))) α β T := by
    refine isHam_scalar h2 α β T (fun t _ => ?_) (fun s _ t _ => ?_)
    · have hc1 := Real.cos_le_one (ω * t)
      have hc2 := Real.neg_one_le_cos (ω * t)
      have h0 : 0 ≤ h2 t := mul_nonneg hlam.le (by linarith)
      rw [abs_of_nonneg h0]
      have : h2 t ≤ 2 * lam := by simp only [hh2]; nlinarith
      have h2lam : 2 * lam ≤ α := by
        rw [hlamdef, show 2 * (8 * ε / (Real.pi * T)) = 16 * ε / (Real.pi * T) by ring,
          div_le_iff₀ (by positivity)]
        nlinarith
      linarith
    · have := Real.abs_cos_sub_cos_le (ω * s) (ω * t)
      have e1 : h2 t - h2 s = lam * (Real.cos (ω * s) - Real.cos (ω * t)) := by
        simp only [hh2]; ring
      rw [e1, abs_mul, abs_of_pos hlam]
      have e2 : |ω * s - ω * t| = ω * |t - s| := by
        rw [← mul_sub, abs_mul, abs_of_pos hω, abs_sub_comm]
      rw [e2] at this
      have hlw : lam * ω ≤ β := by
        have : lam * ω = 16 * ε * (J : ℝ) / T ^ 2 := by
          rw [hlamdef, hωdef]; field_simp; ring
        rw [this, div_le_iff₀ (by positivity)]
        rw [hJc]
        rw [lt_div_iff₀ (by positivity)] at hcon
        nlinarith
      calc lam * |Real.cos (ω * s) - Real.cos (ω * t)| ≤ lam * (ω * |t - s|) :=
            mul_le_mul_of_nonneg_left this hlam.le
        _ = (lam * ω) * |t - s| := by ring
        _ ≤ β * |t - s| := mul_le_mul_of_nonneg_right hlw (abs_nonneg _)
  -- the oracle
  have hO1 := isHAMT_scalar (n := n) ha J (fun _ : ℝ => (0 : ℝ)) α T (fun j => rfl)
  have hO2 := isHAMT_scalar (n := n) ha J h2 α T hgrid2
  -- the propagators
  have hbound : ∀ (h : ℝ → ℝ), (∀ t ∈ Icc 0 T, |h t| ≤ α) →
      ∀ t ∈ Icc 0 T, ‖(((h t : ℝ) : ℂ) • (1 : Mat (Bits n)))‖ ≤ α := by
    intro h hh t ht
    rw [norm_scalar, Complex.norm_real, Real.norm_eq_abs]
    exact hh t ht
  have hP1 : propagator (fun t => (((fun _ : ℝ => (0 : ℝ)) t : ℝ) : ℂ) • (1 : Mat (Bits n))) T T =
      Complex.exp (-Complex.I * (((fun _ : ℝ => (0 : ℝ)) T : ℝ) : ℂ)) • (1 : Mat (Bits n)) :=
    propagator_eq _ T α hT (fun t ht => hHam1.1 t ht |>.2) _
      (scalar_prop (fun _ => (0 : ℝ)) (fun _ => (0 : ℝ)) (fun t => hasDerivAt_const t 0) rfl T)
  have hP2 : propagator (fun t => ((h2 t : ℝ) : ℂ) • (1 : Mat (Bits n))) T T =
      Complex.exp (-Complex.I * ((F2 T : ℝ) : ℂ)) • (1 : Mat (Bits n)) :=
    propagator_eq _ T α hT (fun t ht => hHam2.1 t ht |>.2) _ (scalar_prop h2 F2 hF2 hF20 T)
  -- the test state
  set x0 : Bits n := fun _ => false
  set ψ : Ket (Bits n) := EuclideanSpace.single x0 (1 : ℂ) with hψdef
  have hψ : ‖ψ‖ = 1 := by rw [hψdef, EuclideanSpace.norm_single]; simp
  have hA1 := hAlg _ hHam1 _ hO1 ψ hψ
  have hA2 := hAlg _ hHam2 _ hO2 ψ hψ
  rw [hP1] at hA1
  rw [hP2] at hA2
  set w1 := zeroIn z (act (Complex.exp (-Complex.I * (((fun _ : ℝ => (0 : ℝ)) T : ℝ) : ℂ)) •
    (1 : Mat (Bits n))) ψ)
  set w2 := zeroIn z (act (Complex.exp (-Complex.I * ((F2 T : ℝ) : ℂ)) • (1 : Mat (Bits n))) ψ)
  have htri : ‖w1 - w2‖ ≤ 2 * ε := by
    calc ‖w1 - w2‖ = ‖(Alg (fun _ => Oflip ha) ψ - w2) - (Alg (fun _ => Oflip ha) ψ - w1)‖ := by
          congr 1; abel
      _ ≤ ‖Alg (fun _ => Oflip ha) ψ - w2‖ + ‖Alg (fun _ => Oflip ha) ψ - w1‖ := norm_sub_le _ _
      _ ≤ ε + ε := add_le_add hA2 hA1
      _ = 2 * ε := by ring
  have hcoord : ‖(w1 - w2).ofLp (z, x0)‖ ≤ ‖w1 - w2‖ := PiLp.norm_apply_le _ _
  have hval : (w1 - w2).ofLp (z, x0) =
      1 - Complex.exp (-Complex.I * ((F2 T : ℝ) : ℂ)) := by
    simp only [WithLp.ofLp_sub, Pi.sub_apply, w1, w2, coord_zeroIn, hψdef, coord_act_scalar]
    simp
  rw [hval, hF2T] at hcoord
  have hnorm : ‖(1 : ℂ) - Complex.exp (-Complex.I * ((8 * ε / Real.pi : ℝ) : ℂ))‖ =
      2 * |Real.sin (4 * ε / Real.pi)| := by
    rw [norm_sub_rev]
    have : -Complex.I * ((8 * ε / Real.pi : ℝ) : ℂ) = Complex.I * ((-(8 * ε / Real.pi) : ℝ) : ℂ) := by
      push_cast; ring
    rw [this, Complex.norm_exp_I_mul_ofReal_sub_one, norm_mul, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have : -(8 * ε / Real.pi) / 2 = -(4 * ε / Real.pi) := by ring
    rw [this, Real.sin_neg, abs_neg]
    norm_num
  rw [hnorm] at hcoord
  have hs := sin_bound ε hε hε1
  have : Real.sin (4 * ε / Real.pi) ≤ |Real.sin (4 * ε / Real.pi)| := le_abs_self _
  linarith

end Prop2Aux

open Prop2Aux

/-- Proposition 2, p. 5 (auxiliary-space lower bound), both clauses.
(a) For `a ≥ 1` and `0 < ε ≤ min{1/2, αT/8}`, every algorithm whose output depends only on the
HAM-T_J oracle (`J = 2^m`, sample times `t_j = jT/J`) and that approximates `U_H(T)` to error `ε`
for every `H` satisfying (2) has `J ≥ βT²/(16ε)`.
(b) Hence, with one absolute constant `c > 0` chosen before every parameter, the number
`a + log₂ J = a + m` of auxiliary qubits beyond `S` (the oracle's registers `A` and `T`) is at
least `c · (a + log(1 + βT²/ε))`. -/
theorem solution :
    (∀ (n a m : ℕ) (α β T ε : ℝ) (κ : Type) [Fintype κ] [DecidableEq κ] (z : κ)
        (Alg : OracleAlgorithm n a m κ),
        1 ≤ a → 0 < α → 0 ≤ β → 0 < ε → ε ≤ 1 / 2 → ε ≤ α * T / 8 →
        ApproximatesEvolution z Alg α β T ε →
        β * T ^ 2 / (16 * ε) ≤ (2 ^ m : ℝ)) ∧
    (∃ c : ℝ, 0 < c ∧
      ∀ (n a m : ℕ) (α β T ε : ℝ) (κ : Type) [Fintype κ] [DecidableEq κ] (z : κ)
        (Alg : OracleAlgorithm n a m κ),
        1 ≤ a → 0 < α → 0 ≤ β → 0 < ε → ε ≤ 1 / 2 → ε ≤ α * T / 8 →
        ApproximatesEvolution z Alg α β T ε →
        c * ((a : ℝ) + Real.log (1 + β * T ^ 2 / ε)) ≤ (a : ℝ) + m) := by
  refine ⟨fun n a m α β T ε κ _ _ z Alg ha hα hβ hε hε1 hεT hAlg =>
    part1 a m α β T ε κ z Alg ha hα hβ hε hε1 hεT hAlg, ⟨1 / 6, by norm_num, ?_⟩⟩
  intro n a m α β T ε κ _ _ z Alg ha hα hβ hε hε1 hεT hAlg
  have h1 := part1 a m α β T ε κ z Alg ha hα hβ hε hε1 hεT hAlg
  have hx0 : 0 ≤ β * T ^ 2 / ε := by positivity
  have hx : β * T ^ 2 / ε ≤ 16 * 2 ^ m := by
    have : β * T ^ 2 / ε = 16 * (β * T ^ 2 / (16 * ε)) := by field_simp
    rw [this]
    linarith
  have h2m : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
  have hlog : Real.log (1 + β * T ^ 2 / ε) ≤ ((m : ℝ) + 5) * Real.log 2 := by
    have hle : 1 + β * T ^ 2 / ε ≤ (2 : ℝ) ^ (m + 5) := by
      rw [pow_add]
      norm_num
      linarith
    calc Real.log (1 + β * T ^ 2 / ε) ≤ Real.log ((2 : ℝ) ^ (m + 5)) :=
          Real.log_le_log (by linarith) hle
      _ = ((m : ℝ) + 5) * Real.log 2 := by
          rw [Real.log_pow]; push_cast; ring
  have hl2 : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  have hl2' : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have : ((m : ℝ) + 5) * Real.log 2 ≤ (m : ℝ) + 5 := by nlinarith
  nlinarith
