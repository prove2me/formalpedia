-- Prove2me | solution 1 for AgnGaussTomo.robust_seed_calibration_step
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-08T21:49:12.173992+00:00
-- url     : https://prove2.me/submissions/812e2c67-3c8d-45c4-ba19-634a2e80268c

import Mathlib
import Theorems.hex_fd.hex_53.Thm_AgnGaussTomo_robust_gaussian_parameter_estimation
import Theorems.hex_ac.hex_9d.Thm_AgnGaussTomo_fockPOVM_tv_le_traceDist
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Theorems.hex_ff.hex_3c.Thm_BosonicResources_gaussian_covariance_uncertainty
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_47.hex_d9.Thm_BosonicLearn_loewner_inv_form_le
import Theorems.hex_1d.hex_b3.Thm_BosonicResources_lemma_A3
import Theorems.hex_6d.hex_cd.Thm_AgnGaussTomo_heterodyne_covariance_inflation
import Definitions.hex_a7.hex_df.Def_GaussEITomo_Phase

/-! Robust adaptive calibration for Theorem 3.4. The countable covariance grid and
Riccati identity come from the published adaptive seed calibration proof.
The calibration rule below uses a robust Gaussian estimator on fresh outcomes. -/

namespace AgnGaussTomo.AdaptiveCalibration
section
open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal Matrix MatrixOrder BigOperators
namespace RelativeGaussian
/-- Simultaneous diagonalization of two positive definite real quadratic forms by congruence. -/
lemma sim_congr {ι : Type} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef) :
    ∃ (T : Matrix ι ι ℝ) (eig : ι → ℝ), IsUnit T ∧ (∀ i, 0 < eig i) ∧
      A = T * diagonal eig * Tᴴ ∧ B = T * Tᴴ := by
  let W := CFC.sqrt B
  have hW : W.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt B hB.isStrictlyPositive)
  have hW2 : W * W = B := CFC.sqrt_mul_sqrt_self B hB.posSemidef.nonneg
  have hWd := (Matrix.isUnit_iff_isUnit_det W).mp hW.isUnit
  let H := W⁻¹ * A * W⁻¹
  have hH : H.PosDef := by
    have h := hA.conjTranspose_mul_mul_same (B := W⁻¹)
      (Matrix.mulVec_injective_of_isUnit (Matrix.isUnit_nonsing_inv_iff.mpr hW.isUnit))
    simpa only [hW.inv.isHermitian.eq] using h
  let U : Matrix ι ι ℝ := hH.isHermitian.eigenvectorUnitary
  have hU : IsUnit U := Unitary.isUnit_coe
  have hU2 : U * Uᴴ = 1 := Unitary.coe_mul_star_self _
  have hs : H = U * diagonal hH.isHermitian.eigenvalues * Uᴴ := by
    have spec := hH.isHermitian.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at spec
    simpa [U, Function.comp_def, Matrix.star_eq_conjTranspose] using spec
  refine ⟨W * U, hH.isHermitian.eigenvalues, hW.isUnit.mul hU, hH.eigenvalues_pos, ?_, ?_⟩
  · calc A = W * H * W := by
           dsimp [H]
           rw [← Matrix.mul_assoc W, ← Matrix.mul_assoc W, Matrix.mul_nonsing_inv W hWd, Matrix.one_mul,
             Matrix.nonsing_inv_mul_cancel_right _ _ hWd]
         _ = _ := by
           conv_lhs => rw [hs]
           rw [Matrix.conjTranspose_mul, hW.isHermitian.eq]
           simp only [Matrix.mul_assoc]
  · rw [← hW2, Matrix.conjTranspose_mul, hW.isHermitian.eq, Matrix.mul_assoc,
      ← Matrix.mul_assoc U, hU2, Matrix.one_mul]


end RelativeGaussian
end

section
open MeasureTheory ProbabilityTheory Matrix
open scoped Matrix MatrixOrder ENNReal Matrix.Norms.L2Operator

namespace Calibrated

abbrev Obs (d : Type) := EuclideanSpace ℝ d
abbrev Mat (d : Type) := Matrix d d ℝ

instance matMeasurable {d : Type} : MeasurableSpace (Mat d) :=
  inferInstanceAs (MeasurableSpace (d → d → ℝ))

instance matBorel {d : Type} [Fintype d] : BorelSpace (Mat d) :=
  inferInstanceAs (BorelSpace (d → d → ℝ))

lemma closed_psd {d : Type} [Fintype d] :
    IsClosed {a : Mat d | a.PosSemidef} := by
  have hset : {a : Mat d | a.PosSemidef} =
      {a : Mat d | aᴴ = a} ∩ ⋂ x : d → ℝ, {a : Mat d | 0 ≤ star x ⬝ᵥ (a *ᵥ x)} := by
    ext a
    simp [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.IsHermitian]
  rw [hset]
  refine (isClosed_eq (by fun_prop) continuous_id).inter (isClosed_iInter fun x => ?_)
  apply isClosed_le continuous_const
  unfold dotProduct Matrix.mulVec
  fun_prop


end Calibrated
end
section
open Matrix Set MeasureTheory TopologicalSpace
open scoped Matrix MatrixOrder ENNReal
namespace Calibrated

/-- Positive definiteness is open along continuous symmetric families. -/
lemma open_pd_family {X d : Type} [TopologicalSpace X] [Fintype d]
    (f : X → Mat d) (hf : Continuous f) (hherm : ∀ x, (f x).IsHermitian) :
    IsOpen {x | (f x).PosDef} := by
  let U := Metric.sphere (0 : d → ℝ) 1
  have : CompactSpace U := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : d → ℝ) 1)
  let q (p : X × U) : ℝ := (p.2.val) ⬝ᵥ ((f p.1) *ᵥ p.2.val)
  have hq : Continuous q := by
    have u (i : d) : Continuous (fun p : X × U => p.2.val i) :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
    have v (i j : d) : Continuous (fun p : X × U => f p.1 i j) :=
      (continuous_apply j).comp ((continuous_apply i).comp (hf.comp continuous_fst))
    exact continuous_finsetSum _ (fun i _ => (u i).mul (continuous_finsetSum _ (fun j _ => (v i j).mul (u j))))
  have closedBad := isClosedMap_fst_of_compactSpace (X := X) (Y := U) {p | q p ≤ 0}
    (isClosed_le hq continuous_const)
  have eq : {x | (f x).PosDef} = (Prod.fst '' {p : X × U | q p ≤ 0})ᶜ := by
    ext x
    have h (y : U) : ‖y.val‖=1 := by simpa [U] using y.prop
    constructor
    · intro hp hbad
      obtain ⟨⟨z,y⟩,hbad,rfl⟩ := hbad
      have hne : y.val ≠ 0 := by intro hzero; simpa [hzero] using h y
      have hpos := hp.dotProduct_mulVec_pos hne
      simp only [star_trivial] at hpos
      exact (not_le_of_gt hpos) hbad
    · intro hn
      apply Matrix.PosDef.of_dotProduct_mulVec_pos (hherm x)
      intro u hu
      have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
      let y : U := ⟨‖u‖⁻¹ • u, by
        simp [U,norm_smul,Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hu'),hu'.ne']⟩
      have hy : 0 < q (x,y) := lt_of_not_ge fun hneg => hn ⟨(x,y),hneg,rfl⟩
      change 0 < (‖u‖⁻¹ • u) ⬝ᵥ ((f x) *ᵥ (‖u‖⁻¹ • u)) at hy
      rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul] at hy
      change 0 < ‖u‖⁻¹ * (‖u‖⁻¹ * (u ⬝ᵥ (f x) *ᵥ u)) at hy
      simpa using pos_of_mul_pos_right (pos_of_mul_pos_right hy (inv_nonneg.mpr hu'.le)) (inv_nonneg.mpr hu'.le)
  rw [eq]
  exact closedBad.isOpen_compl

/-- A fixed countable grid rounds every positive covariance upward by a factor 20/19. -/
lemma grid {d : Type} [Fintype d] [DecidableEq d] :
    ∃ H : ℕ → Mat d, ∃ index : Mat d → ℕ, Measurable index ∧
      ∀ D : Mat d, D.PosDef → ((H (index D))-D).PosSemidef ∧
        ((20/19:ℝ) • D-H (index D)).PosSemidef ∧ (H (index D)).PosDef := by
  classical
  have : SeparableSpace (Mat d) := inferInstanceAs (SeparableSpace (d → d → ℝ))
  let sym (x : Mat d) := (1/2:ℝ) • (x+xᴴ)
  have hs : Continuous sym := by dsimp [sym]; fun_prop
  have hh (x : Mat d) : (sym x).IsHermitian := by
    change ((1/2:ℝ) • (x+xᴴ))ᴴ = _
    simp [sym,add_comm]
  let H (i : ℕ) := sym (denseSeq (Mat d) i)
  let good (D : Mat d) (i : ℕ) := (H i-D).PosSemidef ∧ ((20/19:ℝ) • D-H i).PosSemidef ∧ (H i).PosDef
  have existsGood (D : Mat d) (hD : D.PosDef) : ∃ i, good D i := by
    let A : Set (Mat d) := {x | (sym x-D).PosDef ∧ ((20/19:ℝ) • D-sym x).PosDef}
    have hopen : IsOpen A :=
      (open_pd_family _ (hs.sub continuous_const) (fun x => (hh x).sub hD.isHermitian)).inter
        (open_pd_family _ (continuous_const.sub hs) (fun x => (hD.isHermitian.smul (IsSelfAdjoint.all _)).sub (hh x)))
    let m := (39/38:ℝ) • D
    have hsym : sym m = m := by
      have hm : m.IsHermitian := hD.isHermitian.smul (IsSelfAdjoint.all _)
      unfold sym
      rw [hm.eq]
      module
    have hm : m ∈ A := by
      change (sym m-D).PosDef ∧ ((20/19:ℝ) • D-sym m).PosDef
      rw [hsym]
      constructor <;> convert hD.smul (show 0 < (1/38:ℝ) by norm_num) using 1 <;> dsimp [m] <;> module
    obtain ⟨x,hx, i, rfl⟩ := (denseRange_denseSeq (Mat d)).inter_open_nonempty A hopen ⟨m,hm⟩
    refine ⟨i,hx.1.posSemidef,hx.2.posSemidef,?_⟩
    have := hD.add_posSemidef hx.1.posSemidef
    simpa [H,add_sub_cancel] using this
  have mgood (i : ℕ) : MeasurableSet {D : Mat d | good D i} := by
    have m1 : Continuous (fun D : Mat d => H i-D) := by fun_prop
    have m2 : Continuous (fun D : Mat d => (20/19:ℝ) • D-H i) := by fun_prop
    exact (m1.measurable closed_psd.measurableSet).inter
      ((m2.measurable closed_psd.measurableSet).inter (MeasurableSet.const _))
  let ok (D : Mat d) (i : ℕ) := good D i ∨ ¬∃ j, good D j
  have hex (D : Mat d) : ∃ i, ok D i := by by_cases h : ∃i,good D i; exact h.imp (fun _ => Or.inl); exact ⟨0,Or.inr h⟩
  have mok (i : ℕ) : MeasurableSet {D : Mat d | ok D i} := by
    suffices {D : Mat d | ok D i} = {D | good D i} ∪ (⋃ j, {D | good D j})ᶜ by
      rw [this]
      exact (mgood i).union (MeasurableSet.iUnion mgood).compl
    ext D; simp [ok]
  exact ⟨H,fun D => Nat.find (hex D),measurable_find hex mok,
    fun D hD => (Nat.find_spec (hex D)).resolve_right (not_not.mpr (existsGood D hD))⟩
end Calibrated
end
section
open Matrix RelativeGaussian
open scoped Matrix MatrixOrder BigOperators
namespace BalancedSeed

/-- Order reversal of matrix inversion, in Loewner form. -/
lemma comparison_inverse {d : Type} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℝ) (hA : A.PosDef) (hB : B.PosDef) (c : ℝ) (hc : 0 < c)
    (hab : (c • B-A).PosSemidef) : (c • A⁻¹-B⁻¹).PosSemidef := by
  apply Matrix.posSemidef_iff_dotProduct_mulVec.mpr
  refine ⟨(hA.inv.isHermitian.smul (IsSelfAdjoint.all _)).sub hB.inv.isHermitian,?_⟩
  intro x
  have hh := BosonicLearn.loewner_inv_form_le A B hA hB c hc hab x
  simpa [Matrix.sub_mulVec,Matrix.smul_mulVec,dotProduct_sub,dotProduct_smul,sub_nonneg] using hh

lemma isotropic_bound {d : Type} [Fintype d] [DecidableEq d]
    (S Ω : Matrix d d ℝ) (hS : S.PosDef) (hΩ : Ωᵀ*Ω=1) (E : ℝ) (hE : 0<E)
    (he : (E • (1:Matrix d d ℝ)-S).PosSemidef)
    (hphys : (S - (1/4:ℝ) • (Ωᵀ*S⁻¹*Ω)).PosSemidef) :
    ((2*E) • S-(1/2:ℝ) • (1:Matrix d d ℝ)).PosSemidef := by
  have h := comparison_inverse S 1 hS Matrix.PosDef.one E hE he
  have hr := h.conjTranspose_mul_mul_same Ω
  have hc : Ωᴴ = Ωᵀ := by simp
  rw [hc,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,inv_one,
    Matrix.mul_one,hΩ] at hr
  convert (hphys.smul (show 0≤2*E by positivity)).add (hr.smul (show 0 ≤ (1/2:ℝ) by norm_num)) using 1
  module

/-- A Riccati equation controls the balanced covariance without a matrix square-root inequality. -/
lemma covariance_balance {d : Type} [Fintype d] [DecidableEq d]
    (S H W : Matrix d d ℝ) (hS : S.PosDef) (hH : H.PosDef) (hW : W.PosDef)
    (a : ℝ) (ha : 0<a) (hcap : (a • S-H).PosSemidef)
    (hroot : (S-W*H⁻¹*W).PosSemidef) : (Real.sqrt a • S-W).PosSemidef := by
  have hi := comparison_inverse H S hH hS a ha hcap
  have hx := hi.mul_mul_conjTranspose_same W
  rw [hW.isHermitian.eq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul] at hx
  have h1 : (a • S-W*S⁻¹*W).PosSemidef := by convert (hroot.smul ha.le).add hx using 1; module
  obtain ⟨T,e,hT,he,hw,hs⟩ := sim_congr W S hW hS
  have ht := (Matrix.isUnit_iff_isUnit_det T).mp hT
  have ht' := (Matrix.isUnit_iff_isUnit_det Tᴴ).mp (by simpa using hT)
  have hWV : W*S⁻¹*W = T*diagonal (fun i => (e i)^2)*Tᴴ := by
    rw [hw,hs,Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ ht',Matrix.nonsing_inv_mul_cancel_left _ _ ht]
    rw [← Matrix.mul_assoc (diagonal e) (diagonal e), Matrix.diagonal_mul_diagonal]
    congr 3; funext i; ring
  have decomp (c : ℝ) (z : d → ℝ) :
      c • S - T*diagonal z*Tᴴ = T*diagonal (fun i => c-z i)*Tᴴ := by
    have heq : diagonal (fun i => c-z i) = c • (1:Matrix d d ℝ)-diagonal z := by
      ext i j
      by_cases hij : i=j
      · subst j; simp
      · simp [hij]
    rw [hs,heq,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one]
  rw [hWV,decomp] at h1
  have hdiag : (diagonal (fun i => a-(e i)^2)).PosSemidef := hT.posSemidef_star_right_conjugate_iff.mp h1
  rw [hw,decomp]
  apply Matrix.PosSemidef.mul_mul_conjTranspose_same
  apply Matrix.posSemidef_diagonal_iff.mpr
  intro i
  have hi := (Matrix.posSemidef_diagonal_iff.mp hdiag) i
  have hsq := Real.sq_sqrt ha.le
  nlinarith [Real.sqrt_nonneg a, he i]
end BalancedSeed
end

section
open Matrix BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped Matrix MatrixOrder
namespace BalancedSeed

abbrev G (n : ℕ) := Fin n ⊕ Fin n
def Ω (n : ℕ) : Matrix (G n) (G n) ℝ := fromBlocks 0 (1 : Matrix (Fin n) (Fin n) ℝ) (-1) 0
lemma omega_J (n : ℕ) : Ω n = - J (Fin n) ℝ := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> simp [Ω,Matrix.J]
lemma omega_skew (n : ℕ) : (Ω n)ᵀ = -Ω n := by simp [omega_J]
lemma omega_squared (n : ℕ) : Ω n*Ω n = -1 := by simp [omega_J,J_squared]
lemma omega_orthogonal (n : ℕ) : (Ω n)ᵀ * Ω n = 1 := by rw [omega_skew,neg_mul,omega_squared,neg_neg]

lemma start_covariance {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : G n → ℝ) (S : Matrix (G n) (G n) ℝ)
    (hg : IsGaussianState ρ μ S) (E : ℝ) (hE : 0<E) (hbound : (E • (1:Matrix (G n) (G n) ℝ)-S).PosSemidef) :
    ((2*E) • S - (1/2:ℝ) • 1).PosSemidef :=
  isotropic_bound S (Ω n) (gaussian_overlap ρ ρ μ μ S S hg hg).1 (omega_orthogonal n) E hE hbound
    (gaussian_covariance_uncertainty ρ μ S hg)

/-- Construct the balanced covariance using a positive square root of the squared
skew form. The two displayed identities implement the symplectic purity constraint
and the Riccati equation used in the Loewner bound. -/
lemma riccati_covariance {n : ℕ} (H : Matrix (G n) (G n) ℝ) (hH : H.PosDef) :
    ∃ W : Matrix (G n) (G n) ℝ, W.PosDef ∧ W*Ω n*W = (1/4:ℝ) • Ω n ∧
      W*H⁻¹*W = (1/4:ℝ) • ((Ω n)ᵀ*H⁻¹*Ω n) := by
  let A := CFC.sqrt H
  have hA : A.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt H hH.isStrictlyPositive)
  have hA2 : A*A = H := CFC.sqrt_mul_sqrt_self H hH.posSemidef.nonneg
  have ha := hA.isUnit
  have had := (Matrix.isUnit_iff_isUnit_det A).mp ha
  have hai := hA.inv.isUnit
  have hJ : IsUnit (Ω n) := ⟨⟨Ω n,-Ω n,by rw [mul_neg,omega_squared,neg_neg],by rw [neg_mul,omega_squared,neg_neg]⟩,rfl⟩
  let B := A⁻¹*Ω n*A⁻¹
  have hB : IsUnit B := (hai.mul hJ).mul hai
  have hbsk : Bᴴ = -B := by
    dsimp [B]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hA.inv.isHermitian.eq]
    have hj : (Ω n)ᴴ= -(Ω n) := by simpa using omega_skew n
    simp only [hj,Matrix.mul_neg,Matrix.neg_mul,Matrix.mul_assoc]
  let C := Bᴴ*B
  have hC : C.PosDef := (Matrix.posSemidef_conjTranspose_mul_self B).posDef_iff_isUnit.mpr (hB.star.mul hB)
  let D := CFC.sqrt C
  have hD : D.PosDef := Matrix.isStrictlyPositive_iff_posDef.mp (IsStrictlyPositive.sqrt C hC.isStrictlyPositive)
  have hD2 : D*D = C := CFC.sqrt_mul_sqrt_self C hC.posSemidef.nonneg
  have hBC : Commute C B := by
    dsimp [C,Commute,SemiconjBy]
    rw [hbsk,neg_mul,neg_mul,mul_neg,Matrix.mul_assoc]
  have hBD : Commute D B := by
    dsimp [D]
    rw [CFC.sqrt_eq_cfc]
    exact hBC.cfc_nnreal _
  let E := A*D*A
  have hE : E.PosDef := by
    have hh : (A*D*Aᴴ).PosDef := ha.posDef_star_right_conjugate_iff.mpr hD
    simpa only [hA.isHermitian.eq] using hh
  have hInv : H⁻¹ = A⁻¹*A⁻¹ := by rw [←hA2,Matrix.mul_inv_rev]
  have hric : E*H⁻¹*E = (Ω n)ᵀ*H⁻¹*Ω n := by
    have h0 : E*H⁻¹*E = A*C*A := by
      dsimp [E]
      rw [hInv,←hD2]
      simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ had,Matrix.nonsing_inv_mul_cancel_left _ _ had]
    rw [h0,hInv]
    dsimp [C,B]
    rw [Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,hA.inv.isHermitian.eq]
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ had,Matrix.nonsing_inv_mul _ had,Matrix.mul_one]
    simp
  have htemp : B*(A*Ω n*A) = -1 := by
    dsimp [B]
    simp only [Matrix.mul_assoc,Matrix.nonsing_inv_mul_cancel_left _ _ had]
    rw [←Matrix.mul_assoc (Ω n) (Ω n),omega_squared,neg_mul,Matrix.one_mul,
      Matrix.mul_neg,Matrix.nonsing_inv_mul _ had]
  have htemp' : (A*Ω n*A)*B = -1 := by
    dsimp [B]
    simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ had]
    rw [←Matrix.mul_assoc (Ω n) (Ω n),omega_squared,neg_mul,Matrix.one_mul,
      Matrix.mul_neg,Matrix.mul_nonsing_inv _ had]
  have hmid : A*Ω n*A = -B⁻¹ := by
    have h' := congrArg (B⁻¹*·) htemp
    simpa only [Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det B).mp hB),Matrix.mul_neg,Matrix.mul_one] using h'
  have hdinv : D * B⁻¹ = B⁻¹ * D := by
    have h := congrArg (fun X => B⁻¹*X*B⁻¹) hBD.eq.symm
    have hp := (Matrix.isUnit_iff_isUnit_det B).mp hB
    simpa only [Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hp,Matrix.mul_one,
      Matrix.nonsing_inv_mul_cancel_left _ _ hp] using h
  have hcomp : D*(A*Ω n*A)*D = B := by
    rw [hmid, Matrix.mul_neg,neg_mul,hdinv, Matrix.mul_assoc,hD2]
    dsimp [C]
    rw [hbsk,neg_mul,Matrix.mul_neg,neg_neg,Matrix.nonsing_inv_mul_cancel_left _ _ ((Matrix.isUnit_iff_isUnit_det B).mp hB)]
  have hΩ : E*Ω n*E = Ω n := by
    calc E*Ω n*E = A*(D*(A*Ω n*A)*D)*A := by dsimp [E]; noncomm_ring
         _ = A*B*A := by rw [hcomp]
         _ = _ := by dsimp [B]; simp only [Matrix.mul_assoc,Matrix.mul_nonsing_inv_cancel_left _ _ had,
           Matrix.nonsing_inv_mul _ had,Matrix.mul_one]
  refine ⟨(1/2:ℝ) • E, hE.smul (by norm_num),?_,?_⟩
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hΩ]; norm_num
  · rw [Matrix.smul_mul,Matrix.mul_smul,Matrix.smul_mul,smul_smul,hric]; norm_num

lemma balanced_bound {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : G n → ℝ) (S H W : Matrix (G n) (G n) ℝ)
    (hg : IsGaussianState ρ μ S) (hH : H.PosDef) (hW : W.PosDef)
    (hf : W*H⁻¹*W = (1/4:ℝ) • ((Ω n)ᵀ*H⁻¹*Ω n))
    (a : ℝ) (ha : 1≤a) (hSlo : (H-S).PosSemidef) (hShi : (a • S-H).PosSemidef) :
    (Real.sqrt a • S-W).PosSemidef := by
  have hS := (gaussian_overlap ρ ρ μ μ S S hg hg).1
  apply covariance_balance S H W hS hH hW a (by linarith) hShi
  rw [hf]
  have hi := comparison_inverse S H hS hH 1 (by norm_num) (by simpa using hSlo)
  simp only [one_smul] at hi
  have hh := hi.conjTranspose_mul_mul_same (Ω n)
  have hΩ : (Ω n)ᴴ=(Ω n)ᵀ := by simp
  rw [hΩ,Matrix.mul_sub,Matrix.sub_mul] at hh
  have hw : (S - (1/4:ℝ) • ((Ω n)ᵀ*S⁻¹*Ω n)).PosSemidef := gaussian_covariance_uncertainty ρ μ S hg
  convert hw.add (hh.smul (show 0 ≤ (1/4:ℝ) by norm_num)) using 1
  module
end BalancedSeed
end
section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix

namespace Calibrated

/-- Inflation of an empirical total covariance constructs a one-sided proxy for S. -/
lemma proxy_interval {d : Type} [Fintype d] [DecidableEq d]
    (S V C : Mat d) (hS : S.PosSemidef) (hV : V.PosSemidef) (r ζ : ℝ) (hr : 2 ≤ r)
    (hz : ζ ≤ 1/8) (hv : (r • S-V).PosSemidef)
    (hlo : (C-(1-ζ) • (S+V)).PosSemidef) (hup : ((1+ζ) • (S+V)-C).PosSemidef) :
    ((8/7:ℝ) • C-V-S).PosSemidef ∧ ((19/20*r) • S-((8/7:ℝ) • C-V)).PosSemidef := by
  have hscale : 0 ≤ (1-ζ)*(8/7:ℝ)-1 := by linarith
  have hlo' := (hlo.smul (show 0 ≤ (8/7:ℝ) by norm_num)).add ((hS.add hV).smul hscale)
  have hscale' : 0 ≤ 9/7-(1+ζ)*(8/7:ℝ) := by linarith
  have hup' := (hup.smul (show 0 ≤ (8/7:ℝ) by norm_num)).add ((hS.add hV).smul hscale')
  have hrem : 0 ≤ (19/20:ℝ)*r-9/7-(2/7:ℝ)*r := by linarith
  constructor
  · convert hlo' using 1
    module
  · convert (hup'.add (hv.smul (show 0 ≤ (2/7:ℝ) by norm_num))).add (hS.smul hrem) using 1
    module

end Calibrated
end

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open Matrix MeasureTheory ProbabilityTheory MarkovChainCLT BosonicLearn BosonicResources
open scoped ENNReal Matrix MatrixOrder InnerProductSpace
noncomputable section
private lemma quadratic_reindex {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) (S : Matrix ι ι ℝ) (z : ι → ℝ) :
    (z ∘ e) ⬝ᵥ ((S.submatrix e e) *ᵥ (z ∘ e)) = z ⬝ᵥ (S *ᵥ z) := by
  rw [Matrix.submatrix_mulVec_equiv]
  have he : (z ∘ e) ∘ e.symm = z := by ext i; simp
  rw [he, comp_equiv_dotProduct_comp_equiv]

private lemma gaussian_coordinate_change {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (μ : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    (multivariateGaussian μ S).map (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e) =
      multivariateGaussian (WithLp.toLp 2 (μ.ofLp ∘ e.symm)) (S.submatrix e.symm e.symm) := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have hcoord (x : EuclideanSpace ℝ ι) : (L x).ofLp = x.ofLp ∘ e.symm := rfl
  apply Measure.ext_of_charFun
  funext t
  obtain ⟨v, rfl⟩ := L.surjective t
  have hmap : charFun ((multivariateGaussian μ S).map L) (L v) = charFun (multivariateGaussian μ S) v := by
    rw [charFun_apply, charFun_apply, integral_map L.continuous.measurable.aemeasurable (by fun_prop)]
    simp only [L.inner_map_map]
  rw [hmap, charFun_multivariateGaussian hS.posSemidef,
      charFun_multivariateGaussian (hS.posSemidef.submatrix e.symm)]
  change Complex.exp (↑(inner ℝ v μ) * Complex.I - ↑(v.ofLp ⬝ᵥ S *ᵥ v.ofLp)/ 2) =
    Complex.exp (↑(inner ℝ (L v) (L μ)) * Complex.I -
       ↑((L v).ofLp ⬝ᵥ S.submatrix e.symm e.symm *ᵥ (L v).ofLp)/2)
  rw [L.inner_map_map, hcoord, quadratic_reindex]

private lemma tv_map_contraction {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (f : X → Y) (hf : Measurable f) (μ ν : Measure X)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    tvDist (μ.map f) (ν.map f) ≤ tvDist μ ν := by
  unfold tvDist
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  · rintro _ ⟨s,hs,rfl⟩
    rw [Measure.map_apply hf hs, Measure.map_apply hf hs]
    refine le_csSup ?_ ⟨f ⁻¹' s,hf hs,rfl⟩
    refine ⟨1, ?_⟩
    rintro _ ⟨A,_,rfl⟩
    change |μ.real A - ν.real A| ≤ 1
    rw [abs_le]
    have hμ : μ.real A ≤ 1 := measureReal_le_one
    have hν : ν.real A ≤ 1 := measureReal_le_one
    constructor <;> linarith [measureReal_nonneg (μ := μ) (s := A),measureReal_nonneg (μ := ν) (s := A)]

/-- Lemma A.3 on arbitrary finite coordinate types. Coordinates can be grouped or interleaved
without affecting the bound. -/
private lemma gaussian_geometry {ι : Type} [Fintype ι] [DecidableEq ι]
    (u v : ι → ℝ) (A B : Matrix ι ι ℝ) (hA : A.PosDef) (hB : B.PosDef)
    (t : ℝ) (ht : tvDist (multivariateGaussian (WithLp.toLp 2 u) A)
      (multivariateGaussian (WithLp.toLp 2 v) B) ≤ t) (ht' : t ≤ 1/600) :
    Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace ≤ 200*t ∧
    Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))) ≤ 200*t := by
  let e := Fintype.equivFin ι
  let P := multivariateGaussian (WithLp.toLp 2 u) A
  let Q := multivariateGaussian (WithLp.toLp 2 v) B
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  have ht2 := tv_map_contraction L L.continuous.measurable P Q
  change tvDist ((multivariateGaussian (WithLp.toLp 2 u) A).map L)
     ((multivariateGaussian (WithLp.toLp 2 v) B).map L) ≤ tvDist P Q at ht2
  rw [gaussian_coordinate_change e _ _ hA, gaussian_coordinate_change e _ _ hB] at ht2
  have h := (BosonicResources.lemma_A3 _ _ _ _ (hA.submatrix e.symm.injective)
      (hB.submatrix e.symm.injective) ((ht2.trans ht).trans ht')).1.trans (ht2.trans ht)
  have hi : ((B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm) *
      (B.submatrix e.symm e.symm)⁻¹ * (A.submatrix e.symm e.symm - B.submatrix e.symm e.symm)).trace =
      (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace := by
    have hsub : A.submatrix e.symm e.symm - B.submatrix e.symm e.symm =
        (A-B).submatrix e.symm e.symm := rfl
    simp only [Matrix.inv_submatrix_equiv, hsub, Matrix.submatrix_mul_equiv,
      Matrix.trace, Matrix.diag, Matrix.submatrix_apply]
    exact e.symm.sum_comp (fun i => (B⁻¹ * (A-B) * B⁻¹ * (A-B)) i i)
  have hz : ((v ∘ e.symm) - (u ∘ e.symm)) = (v-u) ∘ e.symm := rfl
  rw [hi, hz, Matrix.inv_submatrix_equiv, quadratic_reindex] at h
  constructor <;> linarith [le_max_left (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u)))), le_max_right (Real.sqrt (B⁻¹ * (A-B) * B⁻¹ * (A-B)).trace)
    (Real.sqrt ((v-u) ⬝ᵥ (B⁻¹ *ᵥ (v-u))))]

private lemma moments_of_tv {ι : Type} [Fintype ι] [DecidableEq ι]
    (a m : ι → ℝ) (U C : Matrix ι ι ℝ) (hU : U.PosDef) (hC : C.PosDef)
    (t : ℝ) (ht : tvDist (multivariateGaussian (WithLp.toLp 2 a) U)
       (multivariateGaussian (WithLp.toLp 2 m) C) ≤ t) (ht' : t ≤ 1 / 600) :
    GaussEITomo.vnorm2 (GaussEITomo.invSqrt C *ᵥ (a-m)) ≤ 200*t ∧
      frobNorm (GaussEITomo.invSqrt C * U * GaussEITomo.invSqrt C - 1) ≤ 200*t := by
  obtain ⟨hcov,hmean⟩ := gaussian_geometry a m U C hU hC t ht ht'
  let R := CFC.sqrt C
  let T := R⁻¹
  have hR : R * R = C := CFC.sqrt_mul_sqrt_self _ hC.posSemidef.nonneg
  have hunit : IsUnit R := by
    apply (isUnit_pow_iff (show 2 ≠ 0 by decide)).mp
    rw [sq,hR]
    exact hC.isUnit
  have hdet := R.isUnit_iff_isUnit_det.mp hunit
  have hT : Tᵀ = T := (CFC.sqrt_nonneg C).posSemidef.inv.isHermitian.eq
  have hTT : T*T = C⁻¹ := by rw [← hR, Matrix.mul_inv_rev]
  have hrtr : T*C*T = 1 := by
    rw [← hR, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet, one_mul, Matrix.mul_nonsing_inv _ hdet]
  have hn : (m-a) = -(a-m) := by abel
  constructor
  · convert hmean using 1
    unfold GaussEITomo.vnorm2
    congr 1
    change ∑ i, (T *ᵥ (a - m)) i ^ 2 = _
    rw [hn, mulVec_neg, neg_dotProduct, dotProduct_neg, neg_neg, ← hTT, ← mulVec_mulVec,
      dotProduct_mulVec, ← hT, vecMul_transpose, hT]
    simp [dotProduct, sq]
  · let D := U-C
    let X := T*D*T
    have hX : Xᵀ = X := by
      simp only [X,D,transpose_mul,transpose_sub,hT,show Uᵀ = U from hU.isHermitian.eq,
        show Cᵀ = C from hC.isHermitian.eq,Matrix.mul_assoc]
    have hdiff : T*U*T - 1 = X := by dsimp [X,D]; rw [mul_sub,sub_mul,hrtr]
    have hsq : (X*X).trace = (C⁻¹ * D * C⁻¹ * D).trace := by
      calc (X*X).trace = (T * (D*T*T*D) * T).trace := by dsimp [X]; noncomm_ring
           _ = (T*T*(D*T*T*D)).trace := trace_mul_cycle _ _ _
           _ = (C⁻¹ * D * C⁻¹ * D).trace := by rw [hTT]; congr 1; rw [← hTT]; noncomm_ring
    change frobNorm (T*U*T-1) ≤ 200*t
    rw [hdiff]
    convert hcov using 1
    unfold frobNorm
    congr 1
    rw [← hsq]
    simp only [Matrix.trace, diag, Matrix.mul_apply, Real.norm_eq_abs, sq_abs]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    have hij := congrFun (congrFun hX i) j
    change X j i = X i j at hij
    rw [hij, sq]

private lemma relative_moments_in_coordinates {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : Fin d ≃ ι) (a : EuclideanSpace ℝ (Fin d)) (U : Matrix (Fin d) (Fin d) ℝ)
    (m : ι → ℝ) (C : Matrix ι ι ℝ) (hU : U.PosDef) (hC : C.PosDef)
    (t : ℝ) (ht' : t ≤ 1 / 600)
    (ht : tvDist (multivariateGaussian a U)
      (multivariateGaussian (WithLp.toLp 2 (m ∘ b)) (C.submatrix b b)) ≤ t) :
    let ah := a.ofLp ∘ b.symm
    let Uh := U.submatrix b.symm b.symm
    Uh.transpose = Uh ∧
      GaussEITomo.vnorm2 (GaussEITomo.invSqrt C *ᵥ (ah - m)) ≤ 200*t ∧
      frobNorm (GaussEITomo.invSqrt C * Uh * GaussEITomo.invSqrt C - 1) ≤ 200*t := by
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ b
  have h := (tv_map_contraction L L.continuous.measurable _ _).trans ht
  rw [gaussian_coordinate_change b a U hU,
    gaussian_coordinate_change b _ _ (hC.submatrix b.injective)] at h
  have mback : ((m ∘ b) ∘ b.symm) = m := by funext i; simp
  have cback : (C.submatrix b b).submatrix b.symm b.symm = C := by ext i j; simp
  simp only [mback, cback] at h
  have hu := hU.submatrix b.symm.injective
  exact ⟨hu.isHermitian.eq, moments_of_tv _ _ _ _ hu hC t h ht'⟩


/-- Each positive input is rounded upwards on a fixed countable table before choosing
its balanced seed. This makes a jointly measurable index available to the adaptive measurement. -/
private theorem seed_table (n : ℕ) :
    ∃ (seed : ℕ → Calibrated.Mat (BalancedSeed.G n)) (select : Calibrated.Mat (BalancedSeed.G n) → ℕ),
      Measurable select ∧ seed 0 = (1/2:ℝ) • 1 ∧ (∀ k, ∃ τ : State (Occupation (Fin n)),
        IsGaussianState τ 0 (seed k) ∧ IsPure τ) ∧
      ∀ (π : State (Occupation (Fin n))) (m : BalancedSeed.G n → ℝ) (S H : Calibrated.Mat (BalancedSeed.G n)),
        IsGaussianState π m S → ∀ r : ℝ, 2 ≤ r → (H-S).PosSemidef →
          ((19/20*r) • S-H).PosSemidef → (Real.sqrt r • S-seed (select H)).PosSemidef := by
  classical
  obtain ⟨H,select,hsel,hgrid⟩ := Calibrated.grid (d:=BalancedSeed.G n)
  let vac := (1/2:ℝ) • (1:Calibrated.Mat (BalancedSeed.G n))
  have vacuum : ∃ τ : State (Occupation (Fin n)), IsGaussianState τ 0 vac ∧ IsPure τ := by
    apply pure_covariance_realization _ (PosDef.one.smul (by norm_num))
    dsimp only; simp [vac,smul_smul] <;> norm_num
  have devices (k : ℕ) : ∃ W : Calibrated.Mat (BalancedSeed.G n),
      (∃ τ : State (Occupation (Fin n)), IsGaussianState τ 0 W ∧ IsPure τ) ∧
      ((H k).PosDef → ∀ (π : State (Occupation (Fin n))) (m : BalancedSeed.G n → ℝ) (S : Calibrated.Mat (BalancedSeed.G n)),
       IsGaussianState π m S → ∀ a : ℝ, 1≤a → (H k-S).PosSemidef → (a • S-H k).PosSemidef →
          (Real.sqrt a • S-W).PosSemidef) := by
    by_cases hh : (H k).PosDef
    · obtain ⟨W,hW,hpure,hr⟩ := BalancedSeed.riccati_covariance (H k) hh
      refine ⟨W,pure_covariance_realization _ hW hpure, fun _ π m S hg => ?_⟩
      exact BalancedSeed.balanced_bound π m S (H k) W hg hh hW hr
    · exact ⟨vac,vacuum,fun hp => (hh hp).elim⟩
  choose w hw hb using devices
  let seed : ℕ → Calibrated.Mat (BalancedSeed.G n) := Nat.rec vac (fun k _ => w k)
  have hseed (j : ℕ) : ∃ τ : State (Occupation (Fin n)), IsGaussianState τ 0 (seed j) ∧ IsPure τ := by
    cases j with
    | zero => exact vacuum
    | succ k => exact hw k
  refine ⟨seed,fun H => Nat.succ (select H), (measurable_of_countable Nat.succ).comp hsel,rfl,hseed,?_⟩
  intro π m S X hg r hr hlo hhi
  have hs := (gaussian_overlap _ _ _ _ _ _ hg hg).1
  have hx : X.PosDef := by simpa using hs.add_posSemidef hlo
  obtain ⟨h₁,h₂,h₃⟩ := hgrid X hx
  have h₄ : (H (select X)-S).PosSemidef := by convert h₁.add hlo using 1; abel
  have h₅ : (r • S-H (select X)).PosSemidef := by
    convert (hhi.smul (show 0 ≤ (20/19:ℝ) by norm_num)).add h₂ using 1
    module
  exact hb _ h₃ π m S hg r (by linarith) h₄ h₅

private lemma relative_interval {d : Type} [Fintype d] [DecidableEq d] (C U : Matrix d d ℝ)
    (hC : C.PosDef) (hU : Uᵀ=U)
    (hw : frobNorm (GaussEITomo.invSqrt C * U * GaussEITomo.invSqrt C - 1) ≤ 1/8) :
    (U - (1-(1/8:ℝ)) • C).PosSemidef ∧ ((1+(1/8:ℝ)) • C-U).PosSemidef := by
  let V := (2:ℝ) • C-1
  have vEq : (1/2:ℝ) • (V+1)=C := by dsimp only [V]; module
  have hh := heterodyne_covariance_inflation V U (1/8) (by norm_num) hU (vEq ▸ hC) (by rwa [vEq])
  dsimp only at hh
  obtain ⟨h₁,h₂⟩ := hh
  constructor
  · convert h₁.smul (show 0≤(7/16:ℝ) by norm_num) using 1
    dsimp only [V]; norm_num; module
  · convert h₂.smul (show 0≤(7/16:ℝ) by norm_num) using 1
    dsimp only [V]; norm_num; module

/-- One measurable robust calibration round. A pure readout seed of covariance W bounded
by rS can be replaced by a pure seed bounded by √r S using only fresh outcomes from a
state within trace distance 1/20000 of the Gaussian reference. The countable output
index supplies a measurable choice of a physical Gaussian POVM at the next round. -/
theorem _root_.solution (n : ℕ) (hn : 1 ≤ n) (δ : ℝ)
    (hδ : 0 < δ) (hδ1 : δ < 1) :
    ∃ (N : ℕ) (seed : ℕ → Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
      (next : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ ×
        (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → ℕ),
      (N:ℝ) ≤ 32768 * ((n+n:ℕ):ℝ)^2 * Real.log (Real.exp 1+(n+n:ℕ)+1/δ+20000) * 20000^2 ∧
      Measurable next ∧ seed 0 = (1/2:ℝ) • 1 ∧
      (∀ k, ∃ τ : State (Occupation (Fin n)), IsGaussianState τ 0 (seed k) ∧ IsPure τ) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (r : ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal (1/20000) →
        2 ≤ r → (r • S-W).PosSemidef →
        ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin N => P.law ρ.coefficients)
          {x | (Real.sqrt r • S - seed (next (W,x))).PosSemidef} := by
  classical
  let o : ℝ := 1/20000
  obtain ⟨N,a,U,cost,_,mU,hU,stat⟩ := robust_gaussian_parameter_estimation (n+n) (by omega) δ o hδ hδ1
    (by norm_num [o]) (by norm_num [o])
  obtain ⟨w,select,hsel,hvac,hw,bal⟩ := seed_table n
  let e : (Fin n ⊕ Fin n) ≃ Fin (n+n) := finSumFinEquiv
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let f (x : Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) := fun i => L (x i)
  have hf : Measurable f := measurable_pi_lambda _ fun i => L.continuous.measurable.comp (measurable_pi_apply i)
  let Uhat (x : Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n)) := (U (f x)).submatrix e e
  have hUm : Measurable Uhat := by
    apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
    exact (mU (e i) (e j)).comp hf
  let next (p : Calibrated.Mat (BalancedSeed.G n) × (Fin N → EuclideanSpace ℝ (Fin n ⊕ Fin n))) :=
    select ((8/7:ℝ) • Uhat p.2-p.1)
  have mnext : Measurable next := by
    apply hsel.comp
    apply measurable_pi_lambda; intro i; apply measurable_pi_lambda; intro j
    exact (((mU (e i) (e j)).comp (hf.comp measurable_snd)).const_mul (8/7:ℝ)).sub
      ((measurable_pi_apply j).comp ((measurable_pi_apply i).comp measurable_fst))
  refine ⟨N,w,next,?_,mnext,hvac,hw,?_⟩
  · convert cost using 1; norm_num [o,div_eq_mul_inv] <;> ring
  intro W P ρ π m S r hP hπ hclose hr hW
  let law := P.law ρ.coefficients
  let _ : IsProbabilityMeasure law := P.law_prob _ ρ.density
  let _ : IsProbabilityMeasure (P.law π.coefficients) := P.law_prob _ π.density
  let _ : IsProbabilityMeasure (law.map L) := Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  let sample : ProbabilityMeasure (EuclideanSpace ℝ (Fin (n+n))) := ⟨law.map L, inferInstance⟩
  obtain ⟨G,hG,hmass,hgood⟩ := stat sample
  let C := S+W
  have hs := (gaussian_overlap _ _ _ _ _ _ hπ hπ).1
  obtain ⟨q,hq,_⟩ := hP
  have hh := hq (0 : EuclideanSpace ℝ (Fin n ⊕ Fin n))
  have hWpos := (gaussian_overlap _ _ _ _ _ _ hh hh).1
  have hC : C.PosDef := hs.add hWpos
  have coordinateLaw : (P.law π.coefficients).map L =
      multivariateGaussian (WithLp.toLp 2 (m ∘ e.symm)) (C.submatrix e.symm e.symm) := by
    rw [gaussian_measurement_law P W (by exact ⟨q,hq,by assumption⟩) π m S hπ,gaussian_coordinate_change e _ _ hC]
  have htv : tvDist (sample : Measure _) (multivariateGaussian (WithLp.toLp 2 (m ∘ e.symm))
      (C.submatrix e.symm e.symm)) ≤ o := by
    rw [← coordinateLaw]
    apply (tv_map_contraction L L.continuous.measurable law (P.law π.coefficients)).trans
    exact (ENNReal.ofReal_le_ofReal_iff (by norm_num [o] : 0≤o)).mp ((fockPOVM_tv_le_traceDist P ρ π).trans hclose)
  have hsubset : f ⁻¹' G ⊆ {x | (Real.sqrt r • S - w (next (W,x))).PosSemidef} := by
    intro x hx
    have h := hgood (f x) hx _ _ (hC.submatrix e.symm.injective) htv
    have he := relative_moments_in_coordinates e.symm _ _ m C (hU (f x)) hC (7*o) (by norm_num [o]) h
    have hz : frobNorm (GaussEITomo.invSqrt C * Uhat x * GaussEITomo.invSqrt C - 1) ≤ 1/8 :=
      he.2.2.trans (by norm_num [o])
    obtain ⟨lo,hi⟩ := relative_interval C (Uhat x) hC he.1 hz
    obtain ⟨p₁,p₂⟩ := Calibrated.proxy_interval S W (Uhat x) hs.posSemidef hWpos.posSemidef r (1/8) hr le_rfl hW lo hi
    exact bal π m S _ hπ r hr p₁ p₂
  apply le_trans (b:=(Measure.pi fun _ : Fin N => law) (f ⁻¹' G)) ?_ (measure_mono hsubset)
  rw [← Measure.map_apply hf hG]
  change ENNReal.ofReal (1-δ) ≤ ((Measure.pi fun _ : Fin N => law).map f) G
  rw [Measure.pi_map_pi (f:=fun _ : Fin N => L) (fun _ => L.continuous.measurable.aemeasurable)]
  exact hmass

end
end AgnGaussTomo.AdaptiveCalibration
