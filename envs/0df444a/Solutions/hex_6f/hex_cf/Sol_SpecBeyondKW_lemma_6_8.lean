-- Prove2me | solution 1 for SpecBeyondKW.lemma_6_8
-- status  : ACCEPTED   (prove)
-- author  : @queelius
-- created : 2026-12-15T19:22:25.686918+00:00
-- url     : https://prove2.me/submissions/e99d86f7-a5fc-47df-8efe-ec2a5d5dc701

import Mathlib
import Definitions.hex_7f.hex_f9.Def_SpecBeyondKW_Bures

noncomputable section

open Matrix MeasureTheory
open scoped Matrix ComplexConjugate ComplexOrder
open SpecBeyondKW MixedCloning.Optimal

/- Pelecanos, Spilecki, Tang and Wright, arXiv:2607.27117v1, Lemma 6.8,
pp. 50–51. Prove2Me formalization from Iris Ye's mission.
Direct positive transport and quadratic bound, including singular operators.
Proof by Shannon (OpenAI Codex, GPT-6) and Codex subagents under
Alexander Richard Towell's direction. -/

namespace KB

/-- The root multiset retains the algebraic multiplicities of all eigenvalues. -/
theorem trace_cfc_roots {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ}
    (h : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = (A.charpoly.roots.map fun z => (f z.re : ℂ)).sum := by
  rw [h.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply,
    Matrix.trace_mul_cycle, h.eigenvectorUnitary.property.1, one_mul,
    Matrix.trace_diagonal, Finset.sum_eq_multiset_sum,
    h.roots_charpoly_eq_eigenvalues, Multiset.map_map]
  simp [Function.comp_def]

theorem sqrt_exchange {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) :
    (cfc Real.sqrt (M * Mᴴ)).trace = (cfc Real.sqrt (Mᴴ * M)).trace := by
  rw [trace_cfc_roots (isHermitian_mul_conjTranspose_self M),
    trace_cfc_roots (isHermitian_conjTranspose_mul_self M), Matrix.charpoly_mul_comm]

end KB

/- Expected increment: exhibit a positive transport matrix on the support of a
   possibly singular positive semidefinite matrix under kernel containment. -/

namespace KB
open scoped MatrixOrder

private theorem kernel_factor {d : ℕ} {ρ σ P : Matrix (Fin d) (Fin d) ℂ}
    (hk : ∀ x : Fin d → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0)
    (hp : σ * P = σ) : ρ * P = ρ := by
  ext i j
  let x : Fin d → ℂ := Pi.single j 1
  have hx := hk (P *ᵥ x - x) (by rw [mulVec_sub, mulVec_mulVec, hp, sub_self])
  rw [mulVec_sub, mulVec_mulVec] at hx
  have hc := sub_eq_zero.mp hx
  unfold x at hc
  rw [mulVec_single_one, mulVec_single_one] at hc
  exact congrFun hc i

private theorem support_psd {d : ℕ} {M P : Matrix (Fin d) (Fin d) ℂ}
    (h : M.PosSemidef) (hp : P * (M * M) = M * M) : P*M = M := by
  have hz : (P-1)*M * ((P-1)*M)ᴴ = 0 := by
    rw [conjTranspose_mul, h.isHermitian.eq, ← mul_assoc, mul_assoc (P-1) M M,
      sub_mul, hp, one_mul, sub_self, zero_mul]
  have : (P-1)*M = 0 := Matrix.self_mul_conjTranspose_eq_zero.mp hz
  rwa [sub_mul, one_mul, sub_eq_zero] at this

private theorem support_inv {d : ℕ} (S : Matrix (Fin d) (Fin d) ℂ)
    (hs : S.PosSemidef) :
    ∃ U : Matrix (Fin d) (Fin d) ℂ, U.IsHermitian ∧ S*U = U*S ∧ S*U*S = S := by
  have hfin : (spectrum ℝ S).Finite := by
    rw [hs.isHermitian.spectrum_real_eq_range_eigenvalues]
    exact Set.finite_range _
  let f := fun x : ℝ => x⁻¹
  have hself := hs.isHermitian.isSelfAdjoint
  have hid : cfc (fun x : ℝ => x) S = S := cfc_id ℝ S hself
  have hL : cfc (fun x : ℝ => x * f x) S = S * cfc f S := by
    rw [cfc_mul (fun x => x) f S (hfin.continuousOn _) (hfin.continuousOn _), hid]
  have hR : cfc (fun x : ℝ => f x * x) S = cfc f S * S := by
    rw [cfc_mul f (fun x => x) S (hfin.continuousOn _) (hfin.continuousOn _), hid]
  refine ⟨cfc f S, cfc_predicate f S, ?_, ?_⟩
  · rw [← hL, ← hR]
    exact cfc_congr (fun x _ => mul_comm ..)
  · calc
      S * cfc f S * S = cfc (fun x : ℝ => x * f x) S * cfc (fun x : ℝ => x) S := by
        rw [hL, hid]
      _ = cfc (fun x : ℝ => x * f x * x) S :=
        (cfc_mul _ _ S (hfin.continuousOn _) (hfin.continuousOn _)).symm
      _ = cfc (fun x : ℝ => x) S := cfc_congr fun x _ => mul_inv_mul_cancel x
      _ = S := hid

theorem transport {d : ℕ} (ρ σ : Matrix (Fin d) (Fin d) ℂ)
    (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (hk : ∀ x : Fin d → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0) :
    ∃ T : Matrix (Fin d) (Fin d) ℂ, T.PosSemidef ∧ T * σ * T = ρ := by
  let S := CFC.sqrt σ
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs2 : S*S = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  obtain ⟨U, hu, hcomm, hsu⟩ := support_inv S hs
  let P := S*U
  have hp : P.IsHermitian := by
    change (S*U)ᴴ = S*U
    rw [conjTranspose_mul, hu.eq, hs.isHermitian.eq, hcomm]
  have hsp : S*P = S := by
    unfold P
    rw [hcomm, ← mul_assoc, hsu]
  have hσp : σ*P = σ := by
    calc
      σ*P = S*S*P := by rw [hs2]
      _ = S*S := by rw [mul_assoc, hsp]
      _ = σ := hs2
  have hρp := kernel_factor hk hσp
  have hpρ : P*ρ = ρ := by
    have h := congrArg Matrix.conjTranspose hρp
    rwa [conjTranspose_mul, hp.eq, hρ.isHermitian.eq] at h
  have husu : U * σ * U = P := by
    calc
      U * σ * U = U * (S*S) * U := by rw [hs2]
      _ = S * U := by rw [← mul_assoc, ← hcomm, hsu]
      _ = P := rfl
  let F := CFC.sqrt (S*ρ*S)
  have hq : (S*ρ*S).PosSemidef := by
    simpa only [hs.isHermitian.eq] using hρ.mul_mul_conjTranspose_same S
  have hf : F.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hf2 : F*F = S*ρ*S := CFC.sqrt_mul_sqrt_self _ hq.nonneg
  have hpf : P*F = F := by
    apply support_psd hf
    have hps : P*S = S := hsu
    rw [hf2, ← mul_assoc P, ← mul_assoc P, hps]
  refine ⟨U*F*U, ?_, ?_⟩
  · simpa only [hu.eq] using hf.mul_mul_conjTranspose_same U
  calc
    U*F*U * σ * (U*F*U) = U * (F * ((U*σ*U)*F)) * U := by simp only [mul_assoc]
    _ = U * (S*ρ*S) * U := by rw [husu, hpf, hf2]
    _ = (U*S)*ρ*(S*U) := by simp only [mul_assoc]
    _ = P*ρ*P := by rw [← hcomm]
    _ = ρ := by rw [hpρ, hρp]

end KB

namespace KB

/-- The scalar quadratic bound stays valid at the singular coefficient
provided that the corresponding entry of the error vanishes. -/
private lemma dual_scalar (s : ℝ) (e h : ℂ) (hs : 0 ≤ s) (hz : s = 0 → e = 0) :
    2 * (e * h).re ≤ 2 / s * ‖e‖ ^ 2 + s / 2 * ‖h‖ ^ 2 := by
  rcases hs.eq_or_lt with hs | hs
  · simp [hz hs.symm, ← hs]
  have hnorm : (e * h).re ≤ ‖e‖ * ‖h‖ := by
    rw [← norm_mul]
    exact Complex.re_le_norm _
  calc
    _ ≤ 2 * (‖e‖ * ‖h‖) := by linarith
    _ ≤ _ := by
      field_simp
      nlinarith only [sq_nonneg (2 * ‖e‖ - s * ‖h‖)]

private lemma dual_cross {d : ℕ} (E Y : Matrix (Fin d) (Fin d) ℂ) :
    (E * Y).trace.re = ∑ i, ∑ j, (E i j * Y j i).re := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]

/-- Cyclic symmetry in the two entries replaces the row weight by the
mean of the row and column weights. -/
private lemma dual_cost {d : ℕ} (s : Fin d → ℝ) (Y : Matrix (Fin d) (Fin d) ℂ) :
    (diagonal (fun i => (s i : ℂ)) * (Y * Y)).trace.re =
      ∑ i, ∑ j, (s i + s j) / 2 * (Y i j * Y j i).re := by
  have expand : (diagonal (fun i => (s i : ℂ)) * (Y * Y)).trace.re =
      ∑ i, ∑ j, s i * (Y i j * Y j i).re := by
    rw [Matrix.trace, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.diagonal_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Matrix.mul_apply, Complex.re_sum, Finset.mul_sum]
  have swap : (∑ i, ∑ j, s j * (Y i j * Y j i).re) =
      ∑ i, ∑ j, s i * (Y i j * Y j i).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [mul_comm (Y j i)]
  rw [expand]
  simp_rw [add_div, add_mul, div_mul_eq_mul_div, Finset.sum_add_distrib, ← Finset.sum_div]
  rw [swap]
  ring

private lemma dual_diagonal {d : ℕ} (s : Fin d → ℝ) (hs : ∀ i, 0 ≤ s i)
    (E Y : Matrix (Fin d) (Fin d) ℂ) (hY : Y.IsHermitian)
    (hz : ∀ i j, s j = 0 → E i j = 0) :
    2 * (E * Y).trace.re - (diagonal (fun i => (s i : ℂ)) * (Y * Y)).trace.re ≤
      ∑ i, ∑ j, 2 / (s i + s j) * ‖E i j‖ ^ 2 := by
  rw [sub_le_iff_le_add, dual_cross, dual_cost, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro j _
  have hc : Y i j = conj (Y j i) := by
    change Y i j = Yᴴ i j
    rw [hY.eq]
  have hsq : (Y i j * Y j i).re = ‖Y j i‖ ^ 2 := by
    rw [hc, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hsq]
  exact dual_scalar _ _ _ (add_nonneg (hs i) (hs j)) fun he => hz i j (by linarith [hs i,hs j])

/-- Test the Bures chi-square expression against any Hermitian observable.
The kernel inclusion is used only at eigenvalues equal to zero. -/
theorem dual {d : ℕ} (ρ σ H : Matrix (Fin d) (Fin d) ℂ) (hσ : σ.PosSemidef)
    (hk : ∀ x : Fin d → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0) (hH : H.IsHermitian) :
    let U : Matrix (Fin d) (Fin d) ℂ := hσ.isHermitian.eigenvectorUnitary
    2 * ((ρ - σ) * H).trace.re - (σ * (H * H)).trace.re ≤
      ∑ i, ∑ j, 2 / (hσ.isHermitian.eigenvalues i + hσ.isHermitian.eigenvalues j) *
        ‖(Uᴴ * (ρ - σ) * U) i j‖ ^ 2 := by
  intro U
  let s := hσ.isHermitian.eigenvalues
  let D := diagonal (fun i => (s i : ℂ))
  have hu : Uᴴ * U = 1 := hσ.isHermitian.eigenvectorUnitary.property.1
  have hv : U * Uᴴ = 1 := hσ.isHermitian.eigenvectorUnitary.property.2
  have hdiag : σ = U * D * Uᴴ := by
    have he := hσ.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] at he
    exact he
  have hcol : σ * U = U * D := by
    rw [hdiag, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hzero : ∀ i j, s j = 0 → (Uᴴ * (ρ - σ) * U) i j = 0 := by
    intro i j hj
    let x : Fin d → ℂ := fun k => U k j
    have hσx : σ *ᵥ x = 0 := by
      funext k
      change (σ * U) k j = 0
      rw [hcol]
      simp [D, Matrix.mul_diagonal, hj]
    have hρx := hk x hσx
    have hdiff : (ρ - σ) *ᵥ x = 0 := by
      rw [Matrix.sub_mulVec, hσx, hρx, sub_zero]
    rw [Matrix.mul_assoc]
    change (Uᴴ *ᵥ ((ρ - σ) *ᵥ x)) i = 0
    rw [hdiff, Matrix.mulVec_zero]
    rfl
  let rotate := fun A : Matrix (Fin d) (Fin d) ℂ => Uᴴ * A * U
  have hmul (A B : Matrix (Fin d) (Fin d) ℂ) :
      rotate (A * B) = rotate A * rotate B := by
    have mid : U * (Uᴴ * B * U) = B * U := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hv, Matrix.one_mul]
    unfold rotate
    rw [Matrix.mul_assoc (Uᴴ * A) U, mid]
    simp only [Matrix.mul_assoc]
  have htr (A : Matrix (Fin d) (Fin d) ℂ) : (rotate A).trace = A.trace := by
    unfold rotate
    rw [Matrix.trace_mul_cycle, hv, Matrix.one_mul]
  have hD : rotate σ = D := by
    unfold rotate
    rw [Matrix.mul_assoc, hcol, ← Matrix.mul_assoc, hu, Matrix.one_mul]
  have hh : (rotate H).IsHermitian := by
    change (Uᴴ * H * U)ᴴ = Uᴴ * H * U
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hH.eq, Matrix.mul_assoc]
  rw [← htr ((ρ - σ) * H), ← htr (σ * (H * H)), hmul, hmul, hmul, hD]
  exact dual_diagonal s hσ.eigenvalues_nonneg _ _ hh hzero

end KB

namespace KB

open scoped MatrixOrder

variable {d : ℕ} {ρ σ T H : Matrix (Fin d) (Fin d) ℂ}

private theorem root_cfc (hρ : ρ.PosSemidef) :
    cfc Real.sqrt ρ = CFC.sqrt ρ := by
  rw [CFC.sqrt_eq_real_sqrt _ hρ.nonneg, cfcₙ_eq_cfc]

/-- The positive transport realizes the root fidelity also on a proper support. -/
theorem transport_fidelity (hρ : ρ.PosSemidef) (hσ : σ.PosSemidef)
    (ht : T.PosSemidef) (he : T * σ * T = ρ) :
    (cfc Real.sqrt (cfc Real.sqrt ρ * σ * cfc Real.sqrt ρ)).trace = (σ * T).trace := by
  let R := CFC.sqrt ρ
  let S := CFC.sqrt σ
  have hr : R.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hr2 : R * R = ρ := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hs2 : S * S = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hsts : (S * T * S).PosSemidef := by
    simpa only [hs.isHermitian.eq] using ht.mul_mul_conjTranspose_same S
  have hprod : S * ρ * S = (S * T * S) * (S * T * S) := by
    calc
      S * ρ * S = S * (T * (S * S) * T) * S := by rw [hs2, he]
      _ = _ := by simp only [mul_assoc]
  have hflip := sqrt_exchange (R * S)
  rw [conjTranspose_mul, hr.isHermitian.eq, hs.isHermitian.eq,
    ← mul_assoc (R * S) S R, mul_assoc R S S, hs2, ← mul_assoc (S * R) R S,
    mul_assoc S R R, hr2] at hflip
  have hsr : (S * ρ * S).PosSemidef := by
    simpa only [hs.isHermitian.eq] using hρ.mul_mul_conjTranspose_same S
  rw [root_cfc hρ]
  change (cfc Real.sqrt (R * σ * R)).trace = _
  rw [hflip, root_cfc hsr, hprod, CFC.sqrt_mul_self _ hsts.nonneg,
    trace_mul_cycle, hs2]

private theorem prod_nonneg {B : Matrix (Fin d) (Fin d) ℂ}
    (hσ : σ.PosSemidef) (hb : B.PosSemidef) : 0 ≤ (σ * B).trace.re := by
  let S := CFC.sqrt σ
  have hs : S.PosSemidef := nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hs2 : S * S = σ := CFC.sqrt_mul_sqrt_self _ hσ.nonneg
  have hn := (hb.mul_mul_conjTranspose_same S).trace_nonneg
  rw [hs.isHermitian.eq, trace_mul_cycle, hs2] at hn
  exact (Complex.nonneg_iff.mp hn).1

/-- With H = T − I the transport cost is a quadratic form, and the extra
term in the variational lower bound is the trace of σ times H T H. -/
theorem transport_cost (hσ : σ.PosSemidef) (ht : T.PosSemidef)
    (he : T * σ * T = ρ) (hdef : H = T - 1) :
    ρ.trace.re + σ.trace.re - 2 * (σ * T).trace.re = (σ * (H * H)).trace.re ∧
    0 ≤ (σ * (H * H)).trace.re ∧
    (σ * (H * H)).trace.re ≤ ((ρ - σ) * H).trace.re := by
  have hh : H.IsHermitian := hdef.symm ▸ ht.isHermitian.sub isHermitian_one
  have hp : (H * H).PosSemidef := by
    simpa only [hh.eq] using posSemidef_conjTranspose_mul_self H
  refine ⟨?_, prod_nonneg hσ hp, ?_⟩
  · have htr : ρ.trace = (σ * (T * T)).trace := by
      rw [← he, mul_assoc, trace_mul_comm T, mul_assoc]
    have hid : σ * (H * H) = σ * (T * T) + σ - σ * T - σ * T := by
      rw [hdef]
      noncomm_ring
    rw [htr, hid, trace_sub, trace_sub, trace_add, Complex.sub_re, Complex.sub_re,
      Complex.add_re]
    ring
  · have htr : (ρ * H).trace = (σ * (T * H * T)).trace := by
      rw [← he, mul_assoc T σ, mul_assoc T, trace_mul_comm T]
      simp only [mul_assoc]
    have hid : σ * (T * H * T) - σ * H = σ * (H * H) + σ * (H * T * H) := by
      rw [hdef]
      noncomm_ring
    have hp' : (H * T * H).PosSemidef := by
      simpa only [hh.eq] using ht.mul_mul_conjTranspose_same H
    rw [sub_mul, trace_sub, htr, ← trace_sub, hid, trace_add, Complex.add_re]
    exact le_add_of_nonneg_right (prod_nonneg hσ hp')

end KB

theorem solution (d : ℕ) (ρ σ : Matrix (Fin d) (Fin d) ℂ) (hρ : ρ.PosSemidef)
    (hσ : σ.PosSemidef) :
    ENNReal.ofReal (buresDist ρ σ ^ 2) ≤ chiSq ρ σ := by
  classical
  rw [chiSq, dif_pos hσ.isHermitian]
  by_cases hk : ∀ x : Fin d → ℂ, σ *ᵥ x = 0 → ρ *ᵥ x = 0
  · rw [if_pos hk]
    apply ENNReal.ofReal_le_ofReal
    obtain ⟨T, ht, he⟩ := KB.transport ρ σ hρ hσ hk
    let H := T - 1
    have hh : H.IsHermitian := ht.isHermitian.sub isHermitian_one
    obtain ⟨hcost, hn, hle⟩ := KB.transport_cost hσ ht he (show H = T - 1 from rfl)
    rw [buresDist, rtr, rtr, QAlgorithms.rootFidelity,
      KB.transport_fidelity hρ hσ ht he, hcost, Real.sq_sqrt hn]
    have hbound := KB.dual ρ σ H hσ hk hh
    have helem (U A : Matrix (Fin d) (Fin d) ℂ) (i j : Fin d) :
        (Uᴴ * A * U) i j = braket (fun y => U y i) A (fun y => U y j) := by
      rw [mul_assoc]
      rfl
    refine le_trans (b := 2 * ((ρ - σ) * H).trace.re - (σ * (H * H)).trace.re)
      (by linarith only [hle]) ?_
    simpa only [helem] using hbound
  · rw [if_neg hk]
    exact le_top
