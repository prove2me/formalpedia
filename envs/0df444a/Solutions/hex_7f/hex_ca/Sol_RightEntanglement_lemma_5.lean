-- Prove2me | solution 1 for RightEntanglement.lemma_5
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:03:40.886564+00:00
-- url     : https://prove2.me/submissions/26221809-48be-44cd-b5e8-5b0faed2f0bc

import Mathlib
import Definitions.hex_cd.hex_74.Def_RightEntanglement_ZeroError

open scoped ComplexOrder
open RightEntanglement
open Matrix

namespace RE5

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open scoped MatrixOrder in
/-- `Bᴴ A B = 0` with `A ⪰ 0` forces `A B = 0`. -/
lemma mul_eq_zero_of_conj {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (h : Bᴴ * A * B = 0) :
    A * B = 0 := by
  set s := CFC.sqrt A with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hss : s * s = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  have h1 : (s * B)ᴴ * (s * B) = 0 := by
    rw [conjTranspose_mul, hs.1.eq, Matrix.mul_assoc, ← Matrix.mul_assoc s s B, hss,
      ← Matrix.mul_assoc]
    exact h
  have h2 : s * B = 0 := conjTranspose_mul_self_eq_zero.mp h1
  rw [← hss, Matrix.mul_assoc, h2, Matrix.mul_zero]

open scoped MatrixOrder in
/-- For `A, B ⪰ 0`, `tr (A B) = 0` forces `A B = 0`. -/
lemma mul_eq_zero_of_trace {A B : Matrix ι ι ℂ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (h : (A * B).trace = 0) : A * B = 0 := by
  set s := CFC.sqrt A with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)
  have hss : s * s = A := CFC.sqrt_mul_sqrt_self A hA.nonneg
  -- `tr (A B) = tr (sᴴ B s)`
  have htr : (sᴴ * B * s).trace = 0 := by
    rw [hs.1.eq, Matrix.trace_mul_comm, ← Matrix.mul_assoc, hss]
    exact h
  have hpsd : (sᴴ * B * s).PosSemidef := hB.conjTranspose_mul_mul_same s
  have h0 : sᴴ * B * s = 0 := hpsd.trace_eq_zero_iff.mp htr
  have h1 : B * s = 0 := mul_eq_zero_of_conj hB h0
  -- `A B = s s B = s (B s)ᴴ = 0`
  have h2 : s * B = 0 := by
    have := congrArg conjTranspose h1
    rwa [conjTranspose_mul, hs.1.eq, hB.1.eq, conjTranspose_zero] at this
  rw [← hss, Matrix.mul_assoc, h2, Matrix.mul_zero]

open scoped MatrixOrder in
lemma trace_mul_psd_nonneg {E ρ : Matrix ι ι ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (E * ρ).trace.re := by
  set s := CFC.sqrt ρ with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have htr : (E * ρ).trace = (s * E * sᴴ).trace := by
    rw [← hss, hs.1.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  have h2 := (hE.mul_mul_conjTranspose_same s).trace_nonneg
  rw [htr]
  exact (Complex.nonneg_iff.mp h2).1


/-- Existence of the support projection of a positive semidefinite matrix. -/
lemma exists_suppProj {σ : Matrix ι ι ℂ} (hσ : σ.PosSemidef) : ∃ P, IsSuppProj σ P := by
  set U : Matrix ι ι ℂ := (hσ.1.eigenvectorUnitary : Matrix ι ι ℂ) with hU
  set d : ι → ℝ := hσ.1.eigenvalues with hd
  have hspec : σ = U * diagonal (fun k => (d k : ℂ)) * Uᴴ := by
    conv_lhs => rw [hσ.1.spectral_theorem]
    rfl
  have hUU : Uᴴ * U = 1 := by
    rw [hU, ← Matrix.star_eq_conjTranspose]
    exact Unitary.coe_star_mul_self _
  set e : ι → ℂ := fun k => if d k = 0 then 0 else 1 with he
  refine ⟨U * diagonal e * Uᴴ, ?_, ?_, ?_, ?_⟩
  · -- Hermitian
    unfold Matrix.IsHermitian
    have hse : star e = e := by
      funext k
      simp only [he, Pi.star_apply]
      split_ifs <;> simp
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, diagonal_conjTranspose,
      hse, Matrix.mul_assoc]
  · -- idempotent
    have : U * diagonal e * Uᴴ * (U * diagonal e * Uᴴ) =
        U * (diagonal e * (Uᴴ * U) * diagonal e) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    have hee : (fun i => e i * e i) = e := by
      funext k
      simp only [he]
      split_ifs <;> simp
    rw [this, hUU, Matrix.mul_one, diagonal_mul_diagonal, hee]
  · -- `P σ = σ`
    rw [hspec]
    have : U * diagonal e * Uᴴ * (U * diagonal (fun k => (d k : ℂ)) * Uᴴ) =
        U * (diagonal e * (Uᴴ * U) * diagonal (fun k => (d k : ℂ))) * Uᴴ := by
      simp only [Matrix.mul_assoc]
    have hed : (fun i => e i * (d i : ℂ)) = (fun i => (d i : ℂ)) := by
      funext k
      simp only [he]
      split_ifs with h
      · simp [h]
      · simp
    rw [this, hUU, Matrix.mul_one, diagonal_mul_diagonal, hed]
  · -- kernel
    intro v hv
    rw [hspec] at hv
    have h1 : diagonal (fun k => (d k : ℂ)) *ᵥ (Uᴴ *ᵥ v) = 0 := by
      have := congrArg (fun w => Uᴴ *ᵥ w) hv
      simp only [Matrix.mulVec_mulVec, Matrix.mulVec_zero] at this
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hUU, Matrix.one_mul] at this
      rw [Matrix.mulVec_mulVec]
      exact this
    have h2 : diagonal e *ᵥ (Uᴴ *ᵥ v) = 0 := by
      funext k
      have := congrFun h1 k
      simp only [Matrix.mulVec_diagonal, Pi.zero_apply] at this ⊢
      simp only [he]
      split_ifs with h
      · simp
      · have hk : (d k : ℂ) ≠ 0 := by exact_mod_cast h
        rcases mul_eq_zero.mp this with h' | h'
        · exact absurd h' hk
        · rw [h', mul_zero]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h2, Matrix.mulVec_zero]


lemma eq_zero_of_mulVec {A : Matrix ι ι ℂ} (h : ∀ v, A *ᵥ v = 0) : A = 0 := by
  ext i j
  have := congrFun (h (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using this

lemma IsSuppProj.mul_self_right {σ P : Matrix ι ι ℂ} (hσ : σ.IsHermitian) (h : IsSuppProj σ P) :
    σ * P = σ := by
  have := congrArg conjTranspose h.2.2.1
  rwa [conjTranspose_mul, h.1.eq, hσ.eq] at this

/-- Orthogonal ranges: `σᵢ σⱼ = 0` forces `Pᵢ Pⱼ = 0` for the support projections. -/
lemma proj_orth {σi σj Pi Pj : Matrix ι ι ℂ} (hi : σi.IsHermitian) (hj : σj.IsHermitian)
    (hPi : IsSuppProj σi Pi) (hPj : IsSuppProj σj Pj) (h : σi * σj = 0) : Pi * Pj = 0 := by
  have h1 : σj * σi = 0 := by
    have := congrArg conjTranspose h
    rwa [conjTranspose_mul, hi.eq, hj.eq, conjTranspose_zero] at this
  have h2 : Pj * σi = 0 := by
    apply eq_zero_of_mulVec
    intro u
    rw [← Matrix.mulVec_mulVec]
    apply hPj.2.2.2
    rw [Matrix.mulVec_mulVec, h1, Matrix.zero_mulVec]
  have h3 : σi * Pj = 0 := by
    have := congrArg conjTranspose h2
    rwa [conjTranspose_mul, hi.eq, hPj.1.eq, conjTranspose_zero] at this
  apply eq_zero_of_mulVec
  intro v
  rw [← Matrix.mulVec_mulVec]
  apply hPi.2.2.2
  rw [Matrix.mulVec_mulVec, h3, Matrix.zero_mulVec]

/-- `tr σ ≤ tr (ρ P)` when `σ ≤ ρ` and `P` is the support projection of `σ`; with equality only
if `ρ P = σ`. -/
lemma trace_le {σ ρ P : Matrix ι ι ℂ} (hσ : σ.PosSemidef) (hP : IsSuppProj σ P)
    (hle : (ρ - σ).PosSemidef) :
    σ.trace.re ≤ (ρ * P).trace.re ∧ (σ.trace.re = (ρ * P).trace.re → ρ * P = σ) := by
  have hσP := IsSuppProj.mul_self_right hσ.1 hP
  have e1 : P * (ρ - σ) * P = P * ρ * P - σ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc P σ P, hσP, hP.2.2.1]
  have e2 : (P * ρ * P).trace = (ρ * P).trace := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc, hP.2.1]
  have hkey : (ρ * P).trace - σ.trace = (Pᴴ * (ρ - σ) * P).trace := by
    rw [hP.1.eq, e1, Matrix.trace_sub, e2]
  have hpsd : (Pᴴ * (ρ - σ) * P).PosSemidef := hle.conjTranspose_mul_mul_same P
  have hnn := (Complex.nonneg_iff.mp hpsd.trace_nonneg).1
  refine ⟨?_, fun heq => ?_⟩
  · have := congrArg Complex.re hkey
    rw [Complex.sub_re] at this
    linarith
  · have h0 : (Pᴴ * (ρ - σ) * P).trace = 0 := by
      have him := (Complex.nonneg_iff.mp hpsd.trace_nonneg).2
      have hre : (Pᴴ * (ρ - σ) * P).trace.re = 0 := by
        rw [← hkey, Complex.sub_re, heq, sub_self]
      exact Complex.ext hre him.symm
    have h1 : Pᴴ * (ρ - σ) * P = 0 := hpsd.trace_eq_zero_iff.mp h0
    have h2 : (ρ - σ) * P = 0 := mul_eq_zero_of_conj hle h1
    rw [Matrix.sub_mul, hσP, sub_eq_zero] at h2
    exact h2


lemma sum_proj_idem {M : ℕ} (P : Fin M → Matrix ι ι ℂ) (hP : ∀ i, P i * P i = P i)
    (horth : ∀ i j, i ≠ j → P i * P j = 0) : (∑ i, P i) * (∑ i, P i) = ∑ i, P i := by
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => horth i j (Ne.symm hji))
    (fun h => absurd (Finset.mem_univ i) h), hP i]

lemma one_sub_psd {Q : Matrix ι ι ℂ} (hQh : Q.IsHermitian) (hQ : Q * Q = Q) :
    (1 - Q).PosSemidef := by
  have e : (1 - Q) = (1 - Q)ᴴ * (1 - Q) := by
    rw [conjTranspose_sub, conjTranspose_one, hQh.eq, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, hQ]
    abel
  rw [e]
  exact posSemidef_conjTranspose_mul_self _

lemma isHermitian_sum {M : ℕ} (P : Fin M → Matrix ι ι ℂ) (h : ∀ i, (P i).IsHermitian) :
    (∑ i, P i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [conjTranspose_sum]
  exact Finset.sum_congr rfl (fun i _ => (h i).eq)

/-- The clique bound at a fixed clique: `Σᵢ tr σᵢ ≤ Σᵢ tr (ρ Pᵢ) ≤ 1`. -/
lemma clique_bound {M : ℕ} {ρ : Matrix ι ι ℂ} (hρ : ρ.PosDef) (htr : ρ.trace = 1)
    (σ P : Fin M → Matrix ι ι ℂ) (hσ : ∀ i, (σ i).PosSemidef) (hle : ∀ i, (ρ - σ i).PosSemidef)
    (hP : ∀ i, IsSuppProj (σ i) (P i)) (horth : ∀ i j, i ≠ j → σ i * σ j = 0) :
    ∑ i, (σ i).trace.re ≤ ∑ i, (ρ * P i).trace.re ∧
      ∑ i, (ρ * P i).trace.re = 1 - ((1 - ∑ i, P i) * ρ).trace.re ∧
      0 ≤ ((1 - ∑ i, P i) * ρ).trace.re := by
  have hPorth : ∀ i j, i ≠ j → P i * P j = 0 := fun i j hij =>
    proj_orth (hσ i).1 (hσ j).1 (hP i) (hP j) (horth i j hij)
  have hQ := sum_proj_idem P (fun i => (hP i).2.1) hPorth
  have hQh := isHermitian_sum P (fun i => (hP i).1)
  refine ⟨Finset.sum_le_sum (fun i _ => (trace_le (hσ i) (hP i) (hle i)).1), ?_,
    trace_mul_psd_nonneg (one_sub_psd hQh hQ) hρ.posSemidef⟩
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re, htr, Complex.one_re,
    sub_sub_cancel, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Matrix.trace_mul_comm]


open scoped MatrixOrder in
lemma trace_mul_psd_nonneg' {E ρ : Matrix ι ι ℂ} (hE : E.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (E * ρ).trace := by
  set s := CFC.sqrt ρ with hsdef
  have hs : s.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg ρ)
  have hss : s * s = ρ := CFC.sqrt_mul_sqrt_self ρ hρ.nonneg
  have htr : (E * ρ).trace = (s * E * sᴴ).trace := by
    rw [← hss, hs.1.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr]
  exact (hE.mul_mul_conjTranspose_same s).trace_nonneg

/-- Projections summing to the identity are pairwise orthogonal. -/
lemma orth_of_sum_one {N : ℕ} (P : Fin N → Matrix ι ι ℂ) (hh : ∀ k, (P k).IsHermitian)
    (hid : ∀ k, P k * P k = P k) (hs : ∑ k, P k = 1) (a b : Fin N) (hab : a ≠ b) :
    P b * P a = 0 := by
  have e : ∑ k, P a * P k * P a = P a := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hs, Matrix.mul_one, hid a]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a), hid a, hid a] at e
  have e2 : ∑ k ∈ Finset.univ.erase a, P a * P k * P a = 0 := by
    have := congrArg (fun X => X - P a) e
    simpa using this
  have hT : ∀ k, P a * P k * P a = (P k * P a)ᴴ * (P k * P a) := by
    intro k
    rw [conjTranspose_mul, (hh a).eq, (hh k).eq, ← Matrix.mul_assoc (P a * P k) (P k) (P a),
      Matrix.mul_assoc (P a) (P k) (P k), hid k]
  have hpsd : ∀ k, (P a * P k * P a).PosSemidef := fun k => by
    rw [hT k]; exact posSemidef_conjTranspose_mul_self _
  -- traces vanish termwise
  have htr : ∑ k ∈ Finset.univ.erase a, (P a * P k * P a).trace.re = 0 := by
    rw [← Complex.re_sum, ← Matrix.trace_sum, e2, Matrix.trace_zero, Complex.zero_re]
  have hnn : ∀ k ∈ Finset.univ.erase a, 0 ≤ (P a * P k * P a).trace.re :=
    fun k _ => (Complex.nonneg_iff.mp (hpsd k).trace_nonneg).1
  have hb := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp htr b (Finset.mem_erase.mpr ⟨Ne.symm hab,
    Finset.mem_univ b⟩)
  have hb' : (P a * P b * P a).trace = 0 :=
    Complex.ext hb (Complex.nonneg_iff.mp (hpsd b).trace_nonneg).2.symm
  have h0 := (hpsd b).trace_eq_zero_iff.mp hb'
  rw [hT b] at h0
  exact conjTranspose_mul_self_eq_zero.mp h0

end RE5

open RE5 in
/-- Lemma 5 (saturation of the clique-partition bound), arXiv:2610.06512v1, p. 14. Suppose the
vertex set of `H` is partitioned into `q` cliques `C_z = {v | part v = z}`. Every code satisfying
(8) has `M ≤ q`. If `M = q`, let `σ_{i,z} = ∑_{v ∈ C_z} β^i_v` and `P_{i,z}` its support projection.
Then `σ_{i,z} = ρ P_{i,z} = P_{i,z} ρ`, `∑_i P_{i,z} = I`, `∑_z P_{i,z} = I` (28), and the projections
in each row and each column of `(P_{i,z})` are pairwise orthogonal. -/
theorem solution {V : Type} [Fintype V] (H : SimpleGraph V) (q : ℕ) (part : V → Fin q)
    (hclique : ∀ v w, part v = part w → v ≠ w → H.Adj v w)
    {M : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] (ρ : Matrix ι ι ℂ)
    (β : Fin M → V → Matrix ι ι ℂ) (hcode : IsCode H ρ β) :
    M ≤ q ∧
      (M = q → ∀ P : Fin M → Fin q → Matrix ι ι ℂ,
        (∀ i z, IsSuppProj (∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v) (P i z)) →
        (∀ i z, (∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v) = ρ * P i z ∧
          (∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v) = P i z * ρ) ∧
        (∀ z, ∑ i, P i z = 1) ∧ (∀ i, ∑ z, P i z = 1) ∧
        (∀ z i j, i ≠ j → P i z * P j z = 0) ∧ (∀ i z w, z ≠ w → P i z * P i w = 0)) := by
  classical
  obtain ⟨hρ, htr, hβ, hsum, horth⟩ := hcode
  set σ : Fin M → Fin q → Matrix ι ι ℂ :=
    fun i z => ∑ v ∈ Finset.univ.filter (fun v => part v = z), β i v with hσdef
  have hσpsd : ∀ i z, (σ i z).PosSemidef := fun i z =>
    Matrix.posSemidef_sum _ (fun v _ => hβ i v)
  have hσsum : ∀ i, ∑ z, σ i z = ρ := by
    intro i
    rw [← hsum i]
    exact Finset.sum_fiberwise _ _ _
  have hσle : ∀ i z, (ρ - σ i z).PosSemidef := by
    intro i z
    have : ρ - σ i z = ∑ w ∈ Finset.univ.erase z, σ i w := by
      rw [← hσsum i, ← Finset.add_sum_erase _ _ (Finset.mem_univ z), add_sub_cancel_left]
    rw [this]
    exact Matrix.posSemidef_sum _ (fun w _ => hσpsd i w)
  have hσσ : ∀ z i j, i ≠ j → σ i z * σ j z = 0 := by
    intro z i j hij
    apply mul_eq_zero_of_trace (hσpsd i z) (hσpsd j z)
    simp only [hσdef, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum]
    refine Finset.sum_eq_zero (fun v hv => Finset.sum_eq_zero (fun w hw => ?_))
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv hw
    have hsim : ∀ x y, part x = z → part y = z → Simeq H x y := fun x y hx hy => by
      by_cases hxy : x = y
      · exact Or.inl hxy
      · exact Or.inr (hclique x y (hx.trans hy.symm) hxy)
    first
      | exact horth i j v w hij (hsim v w hv hw)
      | exact horth i j w v hij (hsim w v hw hv)
  have htotal : (M : ℝ) = ∑ z, ∑ i, (σ i z).trace.re := by
    rw [Finset.sum_comm]
    have : ∀ i, ∑ z, (σ i z).trace.re = 1 := by
      intro i
      rw [← Complex.re_sum, ← Matrix.trace_sum, hσsum i, htr, Complex.one_re]
    simp [this]
  have hbound : ∀ P : Fin M → Fin q → Matrix ι ι ℂ, (∀ i z, IsSuppProj (σ i z) (P i z)) →
      ∀ z, ∑ i, (σ i z).trace.re ≤ ∑ i, (ρ * P i z).trace.re ∧
        ∑ i, (ρ * P i z).trace.re = 1 - ((1 - ∑ i, P i z) * ρ).trace.re ∧
        0 ≤ ((1 - ∑ i, P i z) * ρ).trace.re :=
    fun P hP z => clique_bound hρ htr (fun i => σ i z) (fun i => P i z)
      (fun i => hσpsd i z) (fun i => hσle i z) (fun i => hP i z) (hσσ z)
  choose P₀ hP₀ using fun i z => exists_suppProj (hσpsd i z)
  refine ⟨?_, fun hMq P hP => ?_⟩
  · have h1 : (M : ℝ) ≤ q := by
      rw [htotal]
      calc ∑ z, ∑ i, (σ i z).trace.re ≤ ∑ z : Fin q, (1 : ℝ) := by
            refine Finset.sum_le_sum (fun z _ => ?_)
            obtain ⟨a, b, c⟩ := hbound P₀ hP₀ z
            linarith
        _ = q := by simp
    exact_mod_cast h1
  · have hA : ∀ z, ∑ i, (σ i z).trace.re ≤ 1 := fun z => by
      obtain ⟨a, b, c⟩ := hbound P hP z; linarith
    have hAeq : ∀ z, ∑ i, (σ i z).trace.re = 1 := by
      have hs : ∑ z, ∑ i, (σ i z).trace.re = ∑ z : Fin q, (1 : ℝ) := by
        rw [← htotal]; simp [hMq]
      exact fun z => (Finset.sum_eq_sum_iff_of_le (fun z _ => hA z)).mp hs z (Finset.mem_univ z)
    have hterm : ∀ i z, (σ i z).trace.re = (ρ * P i z).trace.re := by
      intro i z
      obtain ⟨a, b, c⟩ := hbound P hP z
      have hle' : ∀ i ∈ Finset.univ, (σ i z).trace.re ≤ (ρ * P i z).trace.re :=
        fun i _ => (trace_le (hσpsd i z) (hP i z) (hσle i z)).1
      have hsumeq : ∑ i, (σ i z).trace.re = ∑ i, (ρ * P i z).trace.re := by
        have := hAeq z; linarith
      exact (Finset.sum_eq_sum_iff_of_le hle').mp hsumeq i (Finset.mem_univ i)
    have hρP : ∀ i z, ρ * P i z = σ i z := fun i z =>
      (trace_le (hσpsd i z) (hP i z) (hσle i z)).2 (hterm i z)
    have hPρ : ∀ i z, P i z * ρ = σ i z := by
      intro i z
      have := congrArg conjTranspose (hρP i z)
      rwa [conjTranspose_mul, (hP i z).1.eq, hρ.1.eq, (hσpsd i z).1.eq] at this
    have hunit := hρ.isUnit
    have hPorth : ∀ z i j, i ≠ j → P i z * P j z = 0 := fun z i j hij =>
      proj_orth (hσpsd i z).1 (hσpsd j z).1 (hP i z) (hP j z) (hσσ z i j hij)
    have hcol : ∀ z, ∑ i, P i z = 1 := by
      intro z
      obtain ⟨a, b, c⟩ := hbound P hP z
      have h0 : ((1 - ∑ i, P i z) * ρ).trace.re = 0 := by
        have := hAeq z; linarith
      have hQh := isHermitian_sum (fun i => P i z) (fun i => (hP i z).1)
      have hQ := sum_proj_idem (fun i => P i z) (fun i => (hP i z).2.1) (hPorth z)
      have hpsd := one_sub_psd hQh hQ
      have htr0 : ((1 - ∑ i, P i z) * ρ).trace = 0 :=
        Complex.ext h0 (Complex.nonneg_iff.mp (trace_mul_psd_nonneg' hpsd hρ.posSemidef)).2.symm
      have h1 := mul_eq_zero_of_trace hpsd hρ.posSemidef htr0
      have h2 : 1 - ∑ i, P i z = 0 := hunit.mul_left_eq_zero.mp h1
      exact (sub_eq_zero.mp h2).symm
    have hrow : ∀ i, ∑ z, P i z = 1 := by
      intro i
      have h1 : ρ * (∑ z, P i z - 1) = 0 := by
        rw [Matrix.mul_sub, Matrix.mul_one, Finset.mul_sum]
        simp_rw [hρP i]
        rw [hσsum i, sub_self]
      exact sub_eq_zero.mp (hunit.mul_right_eq_zero.mp h1)
    refine ⟨fun i z => ⟨(hρP i z).symm, (hPρ i z).symm⟩, hcol, hrow, hPorth, ?_⟩
    intro i z w hzw
    exact orth_of_sum_one (fun z => P i z) (fun z => (hP i z).1) (fun z => (hP i z).2.1)
      (hrow i) w z (Ne.symm hzw)
