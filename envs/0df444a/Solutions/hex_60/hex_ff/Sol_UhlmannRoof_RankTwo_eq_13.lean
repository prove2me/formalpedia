-- Prove2me | solution 1 for UhlmannRoof.RankTwo.eq_13
-- status  : ACCEPTED   (prove)
-- author  : @malharmanek
-- created : 2026-12-17T09:18:47.979949+00:00
-- url     : https://prove2.me/submissions/78cd3ad4-2172-4311-a197-063a83319602

import Definitions.hex_41.hex_28.Def_UhlmannRoof_RankTwo_Model

open Matrix
open scoped ComplexOrder

namespace RankTwoProjector

variable {n : Type} [Fintype n] [DecidableEq n]

theorem trace_cfc {A : Matrix n n ℂ} (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ k, ((f (hA.eigenvalues k) : ℝ) : ℂ) := by
  rw [hA.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle]
  simp [Matrix.trace_diagonal]

end RankTwoProjector

open UhlmannRoof.RankTwo RankTwoProjector

theorem solution {d : ℕ} (D : Mat d) (hD : IsState D) (hrk : D.rank = 2)
    (Q : Mat d) (hQid : Q * Q = Q)
    (hQsa : Matrix.conjTranspose Q = Q)
    (hQrange : LinearMap.range (Matrix.toLin' Q) =
      LinearMap.range (Matrix.toLin' D)) :
    (1 / 2 : ℂ) • Q = ((1 - (D * D).trace)⁻¹) • (D - D * D) := by
  classical
  have hH : D.IsHermitian := hD.1.1
  have hsa : IsSelfAdjoint D := hH.isSelfAdjoint
  set ev := hH.eigenvalues with hev
  have hnn : ∀ k, 0 ≤ ev k := hD.1.eigenvalues_nonneg
  have hsum : ∑ k, ev k = 1 := by
    have h := hH.trace_eq_sum_eigenvalues
    rw [hD.2] at h
    have h' := congrArg Complex.re h
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h'
    exact h'.symm
  -- exactly two nonzero eigenvalues
  have hcard : (Finset.univ.filter fun k => ev k ≠ 0).card = 2 := by
    rw [← hrk, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
  obtain ⟨i, j, hij, hS⟩ := Finset.card_eq_two.mp hcard
  have hmem : ∀ k, ev k ≠ 0 ↔ k = i ∨ k = j := by
    intro k
    have h := congrArg (k ∈ ·) hS
    simpa using h
  have hi : ev i ≠ 0 := (hmem i).2 (Or.inl rfl)
  have hj : ev j ≠ 0 := (hmem j).2 (Or.inr rfl)
  have hzero : ∀ k, k ≠ i ∧ k ≠ j → ev k = 0 := fun k hk => by
    by_contra h
    rcases (hmem k).1 h with h | h
    · exact hk.1 h
    · exact hk.2 h
  have hij1 : ev i + ev j = 1 := by
    rw [← hsum, Fintype.sum_eq_add i j hij hzero]
  set c := ev i * ev j with hc
  have hcpos : 0 < c :=
    mul_pos (lt_of_le_of_ne (hnn i) (Ne.symm hi)) (lt_of_le_of_ne (hnn j) (Ne.symm hj))
  set g : ℝ → ℝ := fun x => if x = 0 then 0 else 1 with hg
  have hval : ∀ k, ev k - ev k * ev k = c * g (ev k) := by
    intro k
    by_cases hk : ev k = 0
    · simp [hg, hk]
    · simp only [hg, if_neg hk, mul_one]
      rcases (hmem k).1 hk with h | h
      · rw [h]; linear_combination (-ev i) * hij1
      · rw [h]; linear_combination (-ev j) * hij1
  have hfin := D.finite_real_spectrum
  have hspec : ∀ x ∈ spectrum ℝ D, ∃ k, ev k = x := by
    intro x hx
    rw [hH.spectrum_real_eq_range_eigenvalues] at hx
    exact hx
  set M := cfc g D with hM
  -- `D - D² = c M`
  have hDD : D - D * D = (c : ℂ) • M := by
    have e1 : cfc (fun x : ℝ => x - x * x) D = D - D * D := by
      rw [cfc_sub (a := D) (fun x : ℝ => x) (fun x => x * x),
        cfc_mul (a := D) (fun x : ℝ => x) (fun x => x), cfc_id' ℝ D]
    have e2 : cfc (fun x : ℝ => x - x * x) D = cfc (fun x => c * g x) D :=
      cfc_congr fun x hx => by
        obtain ⟨k, rfl⟩ := hspec x hx
        exact hval k
    rw [← e1, e2, cfc_const_mul c g D (hfin.continuousOn _)]
    exact RCLike.real_smul_eq_coe_smul (K := ℂ) c (cfc g D)
  -- `M D = D` and `D N = M`
  have hMD : M * D = D := by
    have e := cfc_mul (a := D) g (fun x : ℝ => x) (hfin.continuousOn _)
    rw [cfc_id' ℝ D] at e
    rw [← e]
    calc cfc (fun x => g x * x) D = cfc (fun x : ℝ => x) D :=
          cfc_congr fun x _ => by by_cases hx0 : x = 0 <;> simp [hg, hx0]
      _ = D := cfc_id' ℝ D
  have hDN : D * cfc (fun x : ℝ => x⁻¹) D = M := by
    have e := cfc_mul (a := D) (fun x : ℝ => x) (fun x => x⁻¹) (hfin.continuousOn _)
      (hfin.continuousOn _)
    rw [cfc_id' ℝ D] at e
    rw [← e]
    exact cfc_congr fun x _ => by by_cases hx0 : x = 0 <;> simp [hg, hx0]
  -- `Q` fixes the range of `D`
  have hQD : Q * D = D := by
    have hcol : ∀ v, Q *ᵥ (D *ᵥ v) = D *ᵥ v := by
      intro v
      have hv : D *ᵥ v ∈ LinearMap.range (Matrix.toLin' Q) := by
        rw [hQrange]
        exact ⟨v, rfl⟩
      obtain ⟨x, hx⟩ := hv
      rw [Matrix.toLin'_apply] at hx
      rw [← hx, Matrix.mulVec_mulVec, hQid]
    ext a b
    have h := hcol (Pi.single b 1)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
    exact congrFun h a
  -- `Q = D Y` for some `Y`
  obtain ⟨Y, hY⟩ : ∃ Y : Mat d, Q = D * Y := by
    have hex : ∀ b, ∃ y, D *ᵥ y = Q.col b := fun b => by
      have hv : Q *ᵥ Pi.single b 1 ∈ LinearMap.range (Matrix.toLin' D) := by
        rw [← hQrange]
        exact ⟨_, rfl⟩
      obtain ⟨y, hy⟩ := hv
      refine ⟨y, ?_⟩
      rw [Matrix.toLin'_apply] at hy
      rw [hy, Matrix.mulVec_single_one]
    choose y hy using hex
    refine ⟨Matrix.of fun a b => y b a, ?_⟩
    ext a b
    rw [Matrix.mul_apply]
    exact (congrFun (hy b) a).symm
  have hMQ : M * Q = Q := by rw [hY, ← Matrix.mul_assoc, hMD]
  have hQM : Q * M = M := by rw [← hDN, ← Matrix.mul_assoc, hQD]
  have hMh : Mᴴ = M := (cfc_predicate g D : IsSelfAdjoint M).isHermitian.eq
  have hQeq : Q = M := by
    calc Q = Qᴴ := hQsa.symm
      _ = (M * Q)ᴴ := by rw [hMQ]
      _ = Qᴴ * Mᴴ := Matrix.conjTranspose_mul _ _
      _ = Q * M := by rw [hQsa, hMh]
      _ = M := hQM
  -- `Tr D² = λᵢ² + λⱼ²`
  have htr : (D * D).trace = ((ev i * ev i + ev j * ev j : ℝ) : ℂ) := by
    have e := cfc_mul (a := D) (fun x : ℝ => x) (fun x => x)
    rw [cfc_id' ℝ D] at e
    rw [← e, trace_cfc hH, Fintype.sum_eq_add i j hij (fun k hk => by simp [← hev, hzero k hk])]
    push_cast
    ring
  have h2c : (1 : ℝ) - (ev i * ev i + ev j * ev j) = 2 * c := by
    rw [hc]
    linear_combination (-(ev i + ev j + 1)) * hij1
  have hC : (1 : ℂ) - ((ev i * ev i + ev j * ev j : ℝ) : ℂ) = ((2 * c : ℝ) : ℂ) := by
    rw [← h2c]
    push_cast
    ring
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hcpos.ne'
  rw [hDD, htr, hC, smul_smul, ← hQeq]
  congr 1
  push_cast
  field_simp
