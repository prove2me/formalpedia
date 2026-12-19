-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.typicalSubspaceMass
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:48:00.089249+00:00
-- url     : https://prove2.me/submissions/2b0af2f4-8ae4-4579-a9e4-bffa220db0ad

import Definitions.hex_68.hex_41.Def_QAlgorithms_Papers_Independent_Advance50_P29
noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Advance50.P29

open QAlgorithms MeasureTheory Filter

open QAlgorithms.Papers.Independent.Information100.P22
  (densityPurification coherentInformation singleUseInformation mixed)

open QAlgorithms.Papers.Independent.Information100.P27 (shannon)

open QAlgorithms.Papers.Independent.Dependency50.P48 (wordProbability)

open QAlgorithms.Papers.Independent.Bridge50.P43 (tensorDensity)

open scoped Matrix ComplexConjugate ComplexOrder Topology

attribute [local instance] Classical.propDecidable

variable {I J E L : Type} [Fintype I] [DecidableEq I]

variable [Fintype J] [DecidableEq J] [Fintype E] [DecidableEq E]

variable [Fintype L] [DecidableEq L]

namespace TypicalTail

def mgf (P D : L → ℝ) (t : ℝ) := ∑ i, P i * Real.exp (t * D i)

theorem tilt (P D : L → ℝ) (hn : ∑ i, P i = 1)
    (h : ∑ i, P i * D i < 0) : ∃ t : ℝ, 0 < t ∧ mgf P D t < 1 := by
  have hd : HasDerivAt (mgf P D) (∑ i, P i * D i) 0 := by
    apply HasDerivAt.fun_sum (A := fun i t => P i * Real.exp (t * D i))
    intro i _
    simpa using (((hasDerivAt_id' (0:ℝ)).mul_const (D i)).exp.const_mul (P i))
  obtain ⟨t,ht,hs⟩ := (eventually_mem_nhdsWithin.and
    (hd.tendsto_slope_zero_right.eventually (gt_mem_nhds h))).exists
  change 0 < t at ht
  change t⁻¹ * (mgf P D (0 + t) - mgf P D 0) < 0 at hs
  rw [zero_add,show mgf P D 0 = 1 by simp [mgf,hn]] at hs
  exact ⟨t,ht,sub_neg.mp (lt_of_not_ge fun hh =>
    (not_lt_of_ge (mul_nonneg (inv_nonneg.mpr ht.le) hh)) hs)⟩

def term (P D : L → ℝ) (t : ℝ) {n : ℕ} (w : Fin n → L) :=
  wordProbability P w * Real.exp (t * ∑ j, D (w j))

theorem total (P D : L → ℝ) (t : ℝ) (n : ℕ) :
    (∑ w : Fin n → L, term P D t w) = mgf P D t ^ n := by
  have h := (Fintype.prod_sum (κ := fun _ : Fin n => L)
    (fun _ i => P i * Real.exp (t * D i))).symm
  simpa only [term,wordProbability,Finset.mul_sum,Real.exp_sum,mgf,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h

end TypicalTail

open TypicalTail

theorem local6bf1 [Nonempty L] (P : L → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      1 - 2 * Real.exp (-(n : ℝ) * psi) < weakTypicalMass P epsilon n := by
  let H := shannon P
  let A := fun i => -Real.logb 2 (P i) - (H + epsilon)
  let B := fun i => (H - epsilon) + Real.logb 2 (P i)
  have ha : ∑ i, P i * A i < 0 := by
    simp only [A,mul_sub,mul_neg,Finset.sum_sub_distrib,Finset.sum_neg_distrib,
      ← Finset.sum_mul,hsum,one_mul]
    unfold H shannon
    linarith
  have hb : ∑ i, P i * B i < 0 := by
    simp only [B,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,hsum,one_mul]
    unfold H shannon
    linarith
  obtain ⟨s,hs,hs'⟩ := tilt P A hsum ha
  obtain ⟨t,ht,ht'⟩ := tilt P B hsum hb
  have hn0 (D : L → ℝ) (u : ℝ) : 0 ≤ mgf P D u :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hP i) (Real.exp_pos _).le
  let r := (1 + max (mgf P A s) (mgf P B t)) / 2
  have hr : 0 < r := by
    have := le_trans (hn0 A s) (le_max_left (mgf P A s) (mgf P B t))
    unfold r
    linarith
  have hm := max_lt hs' ht'
  have hmr : max (mgf P A s) (mgf P B t) < r := by unfold r; linarith
  refine ⟨-Real.log r, neg_pos.mpr (Real.log_neg hr (by unfold r; linarith)),?_⟩
  intro n hn
  let T := weakTypicalWords P epsilon n
  have bound (w : Fin n → L) : wordProbability P w ≤
      (if w ∈ T then wordProbability P w else 0) + term P A s w + term P B t w := by
    have hw : 0 ≤ wordProbability P w := Finset.prod_nonneg fun i _ => hP (w i)
    have hterm (D : L → ℝ) (u : ℝ) : 0 ≤ term P D u w :=
      mul_nonneg hw (Real.exp_pos _).le
    have hbig (D : L → ℝ) (u : ℝ) (hu : 0 < u) (hd : 0 < ∑ j, D (w j)) :
        wordProbability P w ≤ term P D u w :=
      le_mul_of_one_le_right hw (Real.one_le_exp_iff.mpr (mul_pos hu hd).le)
    split
    · exact le_trans (le_add_of_nonneg_right (hterm A s)) (le_add_of_nonneg_right (hterm B t))
    rename_i hout
    rw [zero_add]
    rcases hw.eq_or_lt with hz|hp
    · exact hz.ge.trans (add_nonneg (hterm A s) (hterm B t))
    by_cases h1 : 0 < ∑ j, A (w j)
    · exact (hbig A s hs h1).trans (le_add_of_nonneg_right (hterm B t))
    by_cases h2 : 0 < ∑ j, B (w j)
    · exact (hbig B t ht h2).trans (le_add_of_nonneg_left (hterm A s))
    exfalso
    apply hout
    simp only [A,B,Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_neg_distrib,
      Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,not_lt] at h1 h2
    have hl : Real.logb 2 (wordProbability P w) = ∑ j, Real.logb 2 (P (w j)) :=
      Real.logb_prod _ _ (Finset.prod_ne_zero_iff.mp hp.ne')
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩
    · by_contra! h
      have hlt := Real.logb_lt_logb (by norm_num : (1:ℝ) < 2) hp h
      rw [hl,Real.logb_rpow (by norm_num) (by norm_num)] at hlt
      unfold H at h1
      linarith
    · apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hp).mp
      rw [hl]
      unfold H at h2
      linarith
  have hsumw : (∑ w : Fin n → L, wordProbability P w) = 1 := by
    simpa [hsum,wordProbability] using
      (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun _ i => P i)).symm
  have hall := Finset.sum_le_sum (s := Finset.univ) (fun w _ => bound w)
  rw [hsumw,Finset.sum_add_distrib,Finset.sum_add_distrib,total,total,← Finset.sum_filter,
    show Finset.univ.filter (fun w => w ∈ T) = T by ext; simp] at hall
  have ha' := pow_lt_pow_left₀ (max_lt_iff.mp hmr).1 (hn0 A s) hn.ne'
  have hb' := pow_lt_pow_left₀ (max_lt_iff.mp hmr).2 (hn0 B t) hn.ne'
  rw [neg_mul_neg,Real.exp_nat_mul,Real.exp_log hr]
  change 1 - 2 * r ^ n < ∑ w ∈ T, wordProbability P w
  linarith

open Matrix Finset
namespace SpectralWords
abbrev Mat (X : Type) := Matrix X X ℂ
variable {Y : Mat I}
def tensorPower (n : ℕ) (M : Mat I) := tensorDensity M n
lemma tensorMul (n : ℕ) (A B : Mat I) :
    tensorPower n (A * B) = tensorPower n A * tensorPower n B := by
  ext i j
  simp only [tensorPower,tensorDensity, Matrix.mul_apply]
  rw [Fintype.prod_sum (fun l k => A (i l) k * B k (j l))]
  simp [prod_mul_distrib]

lemma tensorDiag (n : ℕ) (p : I → ℝ) :
    tensorPower n (diagonal fun i => (p i:ℂ)) =
      diagonal (fun w : Fin n → I => (wordProbability p w:ℂ)) := by
  ext i j
  simp only [tensorPower,tensorDensity,diagonal_apply,prod_ite_zero, mem_univ,forall_true_left,
    wordProbability,Complex.ofReal_prod,funext_iff]

lemma tensorOne (n : ℕ) :
    tensorPower n (1 : Mat I) = 1 := by
  ext i j
  simp only [tensorPower,tensorDensity,Matrix.one_apply,prod_ite_zero, mem_univ,forall_true_left,prod_const_one,funext_iff]

lemma tensorStar (n : ℕ) (A : Mat I) :
    tensorPower n Aᴴ = (tensorPower n A)ᴴ := by
  ext i j
  simp [tensorPower,tensorDensity,conjTranspose_apply]

lemma trOne (hY : IsDensityMatrix Y) : ∑ i, hY.1.isHermitian.eigenvalues i = 1 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum,Complex.ofReal_one]
  have e := hY.2
  rw [hY.1.isHermitian.trace_eq_sum_eigenvalues] at e
  exact e

lemma tensorState (hY : IsDensityMatrix Y) (n : ℕ) :
    ∃ h : (tensorPower n Y).IsHermitian, ∀ g : ℝ → ℝ,
      ∑ i, g ((h.eigenvalues i)) = ∑ w : Fin n → I, g (wordProbability hY.1.isHermitian.eigenvalues w) := by
  let p := hY.1.isHermitian.eigenvalues
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  let U := tensorPower n V
  let D := diagonal (fun w : Fin n → I => (wordProbability p w:ℂ))
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hu : Uᴴ * U = 1 := by unfold U; rw [← tensorStar,← tensorMul,hv,tensorOne]
  have sp : Y = V * diagonal (fun i => (p i:ℂ)) * Vᴴ := by
    have hs := hY.1.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hs
    exact hs
  have eq : tensorPower n Y = U * D * Uᴴ := by
    calc
      _ = tensorPower n (V * diagonal (fun i => (p i:ℂ)) * Vᴴ) := congrArg (tensorPower n) sp
      _ = _ := by rw [tensorMul,tensorMul,tensorDiag,tensorStar]
  have hd : D.PosSemidef := PosSemidef.diagonal (fun w => Complex.zero_le_real.mpr
    (prod_nonneg fun i _ => hY.1.eigenvalues_nonneg _))
  have ht : (tensorPower n Y).IsHermitian := by
    rw [eq]
    exact (hd.mul_mul_conjTranspose_same _).isHermitian
  refine ⟨ht,?_⟩
  intro g
  have hc : (tensorPower n Y).charpoly = D.charpoly := by
    rw [eq,charpoly_mul_comm,← Matrix.mul_assoc,hu,Matrix.one_mul]
  have hr := ht.roots_charpoly_eq_eigenvalues
  rw [hc] at hr
  have hd' : D.charpoly.roots = Multiset.map
      (fun w : Fin n → I => (wordProbability p w:ℂ)) Finset.univ.val := by
    unfold D
    rw [charpoly_diagonal, Polynomial.roots_prod]
    · simp
    · simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero]
  have e := congrArg (fun m : Multiset ℂ => (m.map fun c => g c.re).sum) (hr.symm.trans hd')
  simp only [Multiset.map_map,Function.comp_def,RCLike.ofReal_eq_complex_ofReal,Complex.ofReal_re] at e
  exact e

lemma entropy (hY : IsDensityMatrix Y) :
    vnEntropy Y = shannon hY.1.isHermitian.eigenvalues := by
  let V : Mat I := hY.1.isHermitian.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := hY.1.isHermitian.eigenvectorUnitary.property.1
  have hh (g : ℝ → ℝ) : cfc g Y =
      V * diagonal (fun i => (g (hY.1.isHermitian.eigenvalues i):ℂ)) * Vᴴ := by
    rw [hY.1.isHermitian.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  rw [vnEntropy,hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
  simp only [Complex.ofReal_re,shannon]

lemma spectral (h : Y.IsHermitian) (g : ℝ → ℝ) :
    (cfc g Y).trace.re = ∑ i, g (h.eigenvalues i) ∧
    (cfc g Y * Y).trace.re = ∑ i, g (h.eigenvalues i) * h.eigenvalues i := by
  let V : Mat I := h.eigenvectorUnitary
  have hv : Vᴴ * V = 1 := h.eigenvectorUnitary.property.1
  have hh : cfc g Y =
      V * diagonal (fun i => (g (h.eigenvalues i):ℂ)) * Vᴴ := by
    rw [h.cfc_eq,Matrix.IsHermitian.cfc,Unitary.conjStarAlgAut_apply]
    rfl
  have hy : Y = V * diagonal (fun i => (h.eigenvalues i:ℂ)) * Vᴴ := by
    refine h.spectral_theorem.trans ?_
    rw [Unitary.conjStarAlgAut_apply]
    rfl
  constructor
  · rw [hh,trace_mul_cycle,hv,Matrix.one_mul,trace_diagonal,Complex.re_sum]
    simp only [Complex.ofReal_re]
  · rw [hh]
    conv => lhs; arg 1; arg 1; arg 2; rw [hy]
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_assoc _ Vᴴ,hv,Matrix.mul_one,
      Matrix.mul_assoc V,diagonal_mul_diagonal,trace_mul_cycle,hv,Matrix.one_mul,
      trace_diagonal,Complex.re_sum]
    simp

end SpectralWords
open SpectralWords

theorem solution [Nonempty I] (rho : Matrix I I ℂ)
    (hrho : IsDensityMatrix rho) (epsilon : ℝ) (he : 0 < epsilon) :
    ∃ psi : ℝ, 0 < psi ∧ ∀ n : ℕ, 0 < n →
      1 - 2 * Real.exp (-(n : ℝ) * psi) <
        (weakTypicalProjector rho epsilon n * tensorDensity rho n).trace.re := by
  let P := hrho.1.isHermitian.eigenvalues
  obtain ⟨psi,hpsi,hm⟩ := local6bf1 P hrho.1.eigenvalues_nonneg (trOne hrho) epsilon he
  refine ⟨psi,hpsi,fun n hn => ?_⟩
  obtain ⟨h,hh⟩ := tensorState hrho n
  rw [weakTypicalProjector,entropy hrho]
  unfold tensorPower at h hh
  rw [(spectral h _).2,hh (fun x => (if
    (2:ℝ)^(-(n:ℝ)*(shannon P + epsilon)) ≤ x ∧ x ≤ (2:ℝ)^(-(n:ℝ)*(shannon P - epsilon))
    then 1 else 0) * x)]
  simpa only [weakTypicalMass,weakTypicalWords,Finset.sum_filter,ite_mul,one_mul,zero_mul] using hm n hn

end
