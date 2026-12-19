-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Advance50.P29.typicalSubspaceDimension
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-18T15:47:50.55787+00:00
-- url     : https://prove2.me/submissions/ed8caff7-d0d9-43f7-9fb5-cdc7ba7fe61b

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


theorem local70d7 [Nonempty L] (P : L → ℝ)
    (hP : ∀ i, 0 ≤ P i) (hsum : ∑ i, P i = 1)
    (epsilon : ℝ) (he : 0 < epsilon) (n : ℕ) (hn : 0 < n) :
    ((weakTypicalWords P epsilon n).card : ℝ) <
      (2 : ℝ) ^ ((n : ℝ) * (shannon P + epsilon)) := by
  let H := shannon P
  have hx : ∃ x, (2:ℝ) ^ (-(H + epsilon)) < P x := by
    by_contra! h
    have hle : ∑ i, P i * Real.logb 2 (P i) ≤ ∑ i, P i * (-(H + epsilon)) := by
      apply Finset.sum_le_sum
      intro i _
      rcases (hP i).eq_or_lt with hi|hi
      · simp [← hi]
      exact mul_le_mul_of_nonneg_left
        ((Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hi).2 (h i)) hi.le
    rw [← Finset.sum_mul,hsum,one_mul] at hle
    unfold H shannon at hle
    linarith
  obtain ⟨x,hx⟩ := hx
  let a := (2:ℝ) ^ (-(n:ℝ) * (H + epsilon))
  let T := weakTypicalWords P epsilon n
  have hp (w : Fin n → L) : 0 ≤ wordProbability P w :=
    Finset.prod_nonneg (fun i _ => hP (w i))
  have hstrict : a < wordProbability P (fun _ : Fin n => x) := by
    unfold a wordProbability
    rw [show -(n:ℝ)*(H+epsilon) = -(H+epsilon)*(n:ℝ) by ring,
      Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2), Finset.prod_const,
      Finset.card_univ,Fintype.card_fin]
    exact pow_lt_pow_left₀ hx (by positivity) hn.ne'
  have ht : (∑ w : Fin n → L, if w ∈ T then a else 0) <
      ∑ w : Fin n → L, wordProbability P w := by
    apply Finset.sum_lt_sum
    · intro w _
      split
      · rename_i hw
        exact (Finset.mem_filter.mp hw).2.1
      · exact hp w
    · refine ⟨fun _ => x,Finset.mem_univ _,?_⟩
      split
      · exact hstrict
      · exact lt_trans (by unfold a; positivity) hstrict
  have norm : (∑ w : Fin n → L, wordProbability P w) = 1 := by
    simpa [hsum,wordProbability] using
      (Fintype.prod_sum (κ := fun _ : Fin n => L) (fun _ i => P i)).symm
  rw [norm,← Finset.sum_filter,show Finset.univ.filter (fun w => w ∈ T) = T by ext; simp,
    Finset.sum_const,nsmul_eq_mul] at ht
  unfold a at ht
  rw [neg_mul,Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),← div_eq_mul_inv] at ht
  have hz := (div_lt_iff₀ (by positivity : 0 < (2:ℝ) ^ ((n:ℝ)*(H+epsilon)))).mp ht
  rwa [one_mul] at hz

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
    (hrho : IsDensityMatrix rho) (epsilon : ℝ) (he : 0 < epsilon)
    (n : ℕ) (hn : 0 < n) :
    (weakTypicalProjector rho epsilon n).trace.re <
      (2 : ℝ) ^ ((n : ℝ) * (vnEntropy rho + epsilon)) := by
  let P := hrho.1.isHermitian.eigenvalues
  have hc := local70d7 P hrho.1.eigenvalues_nonneg (trOne hrho) epsilon he n hn
  obtain ⟨h,hh⟩ := tensorState hrho n
  rw [weakTypicalProjector,entropy hrho]
  unfold tensorPower at h hh
  rw [(spectral h _).1,hh (fun x => if
    (2:ℝ)^(-(n:ℝ)*(shannon P + epsilon)) ≤ x ∧ x ≤ (2:ℝ)^(-(n:ℝ)*(shannon P - epsilon))
    then 1 else 0)]
  rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_one]
  exact hc

end
