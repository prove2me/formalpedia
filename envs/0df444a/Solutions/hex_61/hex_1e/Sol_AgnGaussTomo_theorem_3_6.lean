-- Prove2me | solution 1 for AgnGaussTomo.theorem_3_6
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:38:24.107517+00:00
-- url     : https://prove2.me/submissions/ad70b1e9-587c-4771-92b1-494ca2570872

import Mathlib
import Definitions.hex_14.hex_bc.Def_AgnGaussTomo_grouped
import Definitions.hex_a1.hex_37.Def_AgnGaussTomo_opNorm
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Definitions.hex_93.hex_6a.Def_AgnGaussTomo_Succeeds
import Theorems.hex_3a.hex_e6.Thm_AgnGaussTomo_robust_iterative_seed_calibration
import Theorems.hex_d5.hex_5d.Thm_AgnGaussTomo_calibrated_gaussian_reconstruction
import Definitions.hex_8e.hex_cb.Def_AgnGaussTomo_LL
import Theorems.hex_18.hex_18.Thm_BosonicResources_pure_covariance_realization
import Theorems.hex_e3.hex_18.Thm_BosonicLearn_traceDist_le_one
import Definitions.hex_37.hex_38.Def_OptGaussTomo_boseGauss
import Definitions.hex_78.hex_dd.Def_BosonicLearn_traceDist
import Definitions.hex_fa.hex_94.Def_AgnGaussTomo_IsGaussianPOVM
import Theorems.hex_b6.hex_44.Thm_AgnGaussTomo_calibrated_pure_batch

open Matrix BosonicLearn
open scoped Matrix MatrixOrder Matrix.Norms.L2Operator
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

namespace AgnGaussTomo.GroupedCalibration
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Write a positive covariance and its inverse in the same orthonormal eigenbasis. -/
private theorem inverse_coordinates (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    ∃ (e : Matrix ι ι ℝ ≃⋆ₐ[ℝ] Matrix ι ι ℝ) (a : ι → ℝ),
      (∀ i, 0 < a i) ∧ e A = diagonal a ∧ e A⁻¹ = diagonal (fun i => (a i)⁻¹) ∧
      (∀ X, opNorm (e X) = opNorm X) ∧ (∀ X, (e X).PosSemidef ↔ X.PosSemidef) := by
  let u := hA.isHermitian.eigenvectorUnitary
  let e := Unitary.conjStarAlgAut ℝ (Matrix ι ι ℝ) (star u)
  let a := hA.isHermitian.eigenvalues
  have ha (i) : 0 < a i := hA.eigenvalues_pos i
  have hdiag : e A = diagonal a := by
    simpa [e,u,a] using hA.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  refine ⟨e, a, ha, hdiag, ?_, ?_, ?_⟩
  · have hL : e A * e A⁻¹ = 1 := by
      rw [← map_mul, A.mul_nonsing_inv (A.isUnit_iff_isUnit_det.mp hA.isUnit), map_one]
    have hR : e A * diagonal (fun i => (a i)⁻¹) = 1 := by
      rw [hdiag, diagonal_mul_diagonal]; simp [(ha _).ne']
    exact Matrix.right_inv_eq_right_inv hL hR
  · intro X
    change ‖e X‖ = ‖X‖
    simp only [e, Unitary.conjStarAlgAut_apply, ← Unitary.coe_star,
      CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]
  · intro X
    rw [← Matrix.nonneg_iff_posSemidef, ← Matrix.nonneg_iff_posSemidef]
    exact ⟨fun h => by simpa using map_nonneg e.symm h, fun h => map_nonneg e h⟩

/-- A positive covariance dominates the identity after scaling by the inverse norm. -/
private theorem identity_le_invNorm_smul (A : Matrix ι ι ℝ) (hA : A.PosDef) :
    1 ≤ opNorm A⁻¹ • A := by
  obtain ⟨e,a,ha,hA',hi,hn,hp⟩ := inverse_coordinates A hA
  apply le_iff.mpr
  apply (hp _).mp
  rw [map_sub, map_smul, map_one, hA']
  have hnorm : opNorm A⁻¹ = ‖fun i => (a i)⁻¹‖ := by
    rw [← hn A⁻¹, hi]; exact l2_opNorm_diagonal _
  rw [← diagonal_one (n := ι), ← diagonal_smul, diagonal_sub]
  apply PosSemidef.diagonal
  intro i
  have h := norm_le_pi_norm (fun j => (a j)⁻¹) i
  rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha _)), ← hnorm] at h
  simpa [Pi.smul_apply, smul_eq_mul] using
    (sub_nonneg.mpr ((inv_le_iff_one_le_mul₀ (ha i)).mp h))

private def groupEquiv (n : ℕ) : (Fin n ⊕ Fin n) ≃ InterleavedQuadrature (Fin n) where
  toFun := groupIdx
  invFun i := if i.2 = 0 then Sum.inl i.1 else Sum.inr i.1
  left_inv i := by cases i <;> rfl
  right_inv i := by rcases i with ⟨j,k⟩; fin_cases k <;> rfl

theorem grouped_gaussian {n : ℕ} (π : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hp : GaussianAt π.coefficients m V) :
    IsGaussianState π (m ∘ groupIdx) ((1 / 2 : ℝ) • grouped V) := by
  let e := groupEquiv n
  change GaussianAt π.coefficients (fun i => m (e (e.symm i)))
    (fun i j => 2 * ((1/2 : ℝ) * V (e (e.symm i)) (e (e.symm j))))
  simpa only [Equiv.apply_symm_apply, ← mul_assoc, one_div, mul_inv_cancel₀ (two_ne_zero' ℝ),
    one_mul] using hp

/-- In grouped coordinates, the inverse-norm promise makes the vacuum seed an
admissible initial seed for the adaptive calibration procedure. -/
theorem vacuum_seed_bound {n : ℕ} (π : State (Occupation (Fin n)))
    (m : InterleavedQuadrature (Fin n) → ℝ) (V : OscillatorCovariance (Fin n))
    (hg : GaussianAt π.coefficients m V) (κ : ℝ) (hκ : opNorm V⁻¹ ≤ κ) :
    (κ • ((1/2 : ℝ) • grouped V) - (1/2 : ℝ) • 1).PosSemidef := by
  let e := groupEquiv n
  have hS := (BosonicResources.gaussian_overlap π π _ _ _ _
    (grouped_gaussian π m V hg) (grouped_gaussian π m V hg)).1
  have hX : (grouped V).PosDef := by
    simpa only [smul_smul, show (2 : ℝ) * (1/2) = 1 by norm_num, one_smul]
      using hS.smul (show 0 < (2 : ℝ) by norm_num)
  have hV : V.PosDef := by
    change (V.submatrix e e).PosDef at hX
    simpa using hX.submatrix e.symm.injective
  have hs : 1 ≤ κ • V := (identity_le_invNorm_smul V hV).trans
    (smul_le_smul_of_nonneg_right hκ hV.posSemidef.nonneg)
  have ht := (Matrix.le_iff.mp hs).submatrix e
  change (κ • V.submatrix e e - (1 : OscillatorCovariance (Fin n)).submatrix e e).PosSemidef at ht
  rw [Matrix.submatrix_one_equiv] at ht
  change (κ • ((1/2 : ℝ) • V.submatrix e e) - (1/2 : ℝ) • 1).PosSemidef
  convert ht.smul (show 0 ≤ (1/2 : ℝ) by norm_num) using 1
  module

end
end AgnGaussTomo.GroupedCalibration

/-! The conditional product law for a frozen final readout follows the published
adaptive calibration certificate. The final readout may depend on all calibration outcomes. -/

section
open MeasureTheory ProbabilityTheory BosonicLearn
open scoped ENNReal

namespace AgnGaussTomo.RobustReadout

abbrev Hist (O : Type) (N : ℕ) := Fin N → O

def takeHist {O : Type} {L t : ℕ} (h : L ≤ t) (x : Hist O t) : Hist O L :=
  fun i => x (Fin.castLE h i)

def lastHist {O : Type} (L M : ℕ) (x : Hist O (L+M)) : Hist O M :=
  fun i => x (Fin.natAdd L i)

lemma measurable_take {O : Type} [MeasurableSpace O] {L t : ℕ} (h : L ≤ t) :
    Measurable (takeHist (O := O) h) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

lemma measurable_last {O : Type} [MeasurableSpace O] (L M : ℕ) :
    Measurable (lastHist (O := O) L M) :=
  measurable_pi_lambda _ fun _ => measurable_pi_apply _

def snocHist {O : Type} {t : ℕ} (p : Hist O t × O) : Hist O (t+1) :=
  Fin.snoc (α := fun _ => O) p.1 p.2

lemma measurable_snoc {O : Type} [MeasurableSpace O] (t : ℕ) : Measurable (snocHist (O := O) (t := t)) := by
  apply measurable_pi_lambda
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [snocHist] using (measurable_snd : Measurable (Prod.snd : Hist O t × O → O))
  · simp only [snocHist,Fin.snoc_castSucc]
    exact ((measurable_pi_apply (X := fun _ : Fin t => O) j).comp measurable_fst)

private lemma take_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    takeHist (Nat.le_add_right L (k+1)) (snocHist (b,o)) = takeHist (Nat.le_add_right L k) b := by
  funext i
  change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.castLE (Nat.le_add_right L k) i)) = _
  exact Fin.snoc_castSucc (α := fun _ => O) o _ _

private lemma last_snoc {O : Type} (L k : ℕ) (b : Hist O (L+k)) (o : O) :
    lastHist L (k+1) (snocHist (b,o)) = snocHist (lastHist L k b, o) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change Fin.snoc (α := fun _ => O) b o (Fin.last (L+k)) = Fin.snoc (α := fun _ => O) _ _ (Fin.last k)
    simp
  · change Fin.snoc (α := fun _ => O) b o (Fin.castSucc (Fin.natAdd L j)) = Fin.snoc (α := fun _ => O) _ _ (Fin.castSucc j)
    simp only [Fin.snoc_castSucc]
    rfl

lemma seq_probability {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (t : ℕ) (ht : t ≤ N) : IsProbabilityMeasure (sequentialLaw κ t ht) := by
  induction t with
  | zero => dsimp [sequentialLaw]; infer_instance
  | succ t ih =>
    have := ih (Nat.le_of_succ_le ht)
    have := hκ ⟨t,ht⟩
    exact Measure.isProbabilityMeasure_map (measurable_snoc t).aemeasurable

private lemma snoc_pi {O : Type} [MeasurableSpace O] (P : Measure O) [IsProbabilityMeasure P]
    (k : ℕ) (f : Hist O (k+1) → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ b, ∫⁻ o, f (snocHist (b,o)) ∂P ∂Measure.pi (fun _ : Fin k => P)) =
    ∫⁻ x, f x ∂Measure.pi (fun _ : Fin (k+1) => P) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k+1) => O) (Fin.last k)
  have h := (measurePreserving_piFinSuccAbove (fun _ : Fin (k+1) => P) (Fin.last k)).symm
  have hm : ((P.prod (Measure.pi (fun _ : Fin k => P))).map e.symm) = _ := h.map_eq
  rw [← hm,lintegral_map hf e.symm.measurable]
  calc
    _ = ∫⁻ p, f (snocHist (p.2,p.1)) ∂(P.prod (Measure.pi fun _ : Fin k => P)) :=
      (lintegral_prod_symm' _ ((hf.comp (measurable_snoc k)).comp measurable_swap)).symm
    _ = _ := by
      apply lintegral_congr
      intro u
      simp [e,snocHist,MeasurableEquiv.piFinSuccAbove_symm_apply,Fin.insertNthEquiv]

/-- The law of a repeated final measurement is an iid statistical experiment conditional on its prefix. -/
theorem integral_repeated {O : Type} [MeasurableSpace O] {N : ℕ}
    (κ : (t : Fin N) → Kernel (Hist O t) O) (hκ : ∀ t, IsMarkovKernel (κ t))
    (L : ℕ) (hL : L ≤ N) (K : Kernel (Hist O L) O) [IsMarkovKernel K]
    (hpost : ∀ (t : Fin N) (h : L ≤ t) (x : Hist O t), κ t x = K (takeHist h x))
    (k : ℕ) (hk : L+k ≤ N) (f : Hist O L × Hist O k → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) hk) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin k => K h)) ∂sequentialLaw κ L hL := by
  induction k with
  | zero =>
    apply lintegral_congr
    intro h
    rw [Measure.pi_of_empty (fun _ : Fin 0 => K h) (lastHist L 0 h), lintegral_dirac']
    · rfl
    · exact hf.comp measurable_prodMk_left
  | succ k ih =>
    let g (p : Hist O L × Hist O k) := ∫⁻ o, f (p.1,snocHist (p.2,o)) ∂K p.1
    have hinner : Measurable (fun p : (Hist O L × Hist O k) × O => f (p.1.1, snocHist (p.1.2,p.2))) :=
      hf.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snoc k).comp
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
    have hg : Measurable g := hinner.lintegral_kernel_prod_right' (κ := K.comap Prod.fst measurable_fst)
    have := seq_probability κ hκ (L+k) (by omega)
    have := hκ ⟨L+k,hk⟩
    have hb : Measurable (fun x : Hist O (L+(k+1)) => f (takeHist (Nat.le_add_right L (k+1)) x,lastHist L (k+1) x)) :=
      hf.comp ((measurable_take _).prodMk (measurable_last _ _))
    change (∫⁻ x, f _ ∂((sequentialLaw κ (L+k) _ ⊗ₘ κ ⟨L+k,hk⟩).map snocHist)) = _
    refine (lintegral_map hb (measurable_snoc (L+k))).trans ?_
    refine (Measure.lintegral_compProd (hb.comp (measurable_snoc (L+k)))).trans ?_
    simp only [Function.comp_apply, hpost ⟨L+k,hk⟩ (Nat.le_add_right L k)]
    refine Eq.trans (b := ∫⁻ x, g (takeHist (Nat.le_add_right L k) x,lastHist L k x) ∂sequentialLaw κ (L+k) (by omega)) ?_ ?_
    · apply lintegral_congr
      intro x
      apply lintegral_congr
      intro o
      rw [take_snoc L k x o,last_snoc L k x o]
    rw [ih (by omega) g hg]
    apply lintegral_congr
    intro h
    exact snoc_pi (K h) k (fun y => f (h,y)) (hf.comp measurable_prodMk_left)
end AgnGaussTomo.RobustReadout
end

section
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal

namespace AgnGaussTomo.RobustReadout

/-- Retain the prefix of a scheme and repeat its last measurement using that prefix. -/
noncomputable def repeatReadout {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) : AdaptiveScheme n (L+M) O where
  povm t x := if h : (t:ℕ) < L then R.povm ⟨t,Nat.lt_succ_of_lt h⟩ x
    else R.povm (Fin.last L) (takeHist (le_of_not_gt h) x)
  round ρ t := if h : (t:ℕ) < L then R.round ρ ⟨t,Nat.lt_succ_of_lt h⟩
    else (R.round ρ (Fin.last L)).comap (takeHist (le_of_not_gt h)) (measurable_take _)
  round_markov ρ t := by
    split
    · exact R.round_markov ρ _
    · have := R.round_markov ρ (Fin.last L)
      infer_instance
  round_born ρ hρ t x := by
    split
    · exact R.round_born ρ hρ _ _
    · simp only [Kernel.comap_apply]
      exact R.round_born ρ hρ _ _

private lemma prefix_eq {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (t : ℕ) (ht : t ≤ L) :
    sequentialLaw ((repeatReadout R M).round ρ) t (ht.trans (Nat.le_add_right L M)) =
    sequentialLaw (R.round ρ) t (ht.trans (Nat.le_succ L)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    dsimp only [sequentialLaw]
    rw [ih (Nat.le_of_succ_le ht)]
    simp only [repeatReadout, dif_pos (show t<L by omega)]

theorem repeated_integral {O : Type} [MeasurableSpace O] {n L : ℕ}
    (R : AdaptiveScheme n (L+1) O) (M : ℕ) (ρ : Matrix (Occupation (Fin n)) (Occupation (Fin n)) ℂ)
    (f : Hist O L × Hist O M → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ x, f (takeHist (Nat.le_add_right L M) x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ) =
    ∫⁻ h, (∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ (Fin.last L) h))
      ∂sequentialLaw (R.round ρ) L (Nat.le_succ L) := by
  have := R.round_markov ρ (Fin.last L)
  rw [← prefix_eq R M ρ L le_rfl]
  apply integral_repeated ((repeatReadout R M).round ρ) ((repeatReadout R M).round_markov ρ)
    L (Nat.le_add_right L M) (R.round ρ (Fin.last L)) _ M le_rfl f hf
  intro t ht x
  simp only [repeatReadout,dif_neg (not_lt.mpr ht),Kernel.comap_apply]

end AgnGaussTomo.RobustReadout
end

namespace AgnGaussTomo.RobustReadout
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

/-- Collect a fresh batch from the last calibrated device. The success set of the decoder
can depend on the (countably many) devices and on the unknown input state. -/
theorem finish_batch {n L M : ℕ} {O Y : Type} [MeasurableSpace O] [MeasurableSpace Y]
    (R : AdaptiveScheme n (L+1) O) (ρ : State (Occupation (Fin n)))
    (idx : Hist O L → ℕ) (mi : Measurable idx) (read : O → Y) (mr : Measurable read)
    (law : ℕ → Measure Y) (hlaw : ∀ h,
      ((R.povm (Fin.last L) h).law ρ.coefficients).map read = law (idx h))
    (A : Set ℕ) (g : ℕ → Hist Y M → Prop) (d : ℝ) (_hd : 0 ≤ d) (hd' : d ≤ 1)
    (hp : ENNReal.ofReal (1-d) ≤ sequentialLaw (R.round ρ.coefficients) L (Nat.le_succ L) (idx ⁻¹' A))
    (hq : ∀ j ∈ A, ∃ E : Set (Hist Y M), MeasurableSet E ∧
      ENNReal.ofReal (1-d) ≤ (Measure.pi fun _ : Fin M => law j) E ∧ ∀ y ∈ E, g j y) :
    Succeeds (repeatReadout R M) ρ.coefficients
      (fun x => g (idx (takeHist (Nat.le_add_right L M) x)) (fun i => read (lastHist L M x i))) (2*d) := by
  classical
  have wit (j : ℕ) : ∃ E : Set (Hist Y M), MeasurableSet E ∧ (∀ y ∈ E, g j y) ∧
      (j ∈ A → ENNReal.ofReal (1-d) ≤ (Measure.pi fun _ : Fin M => law j) E) := by
    by_cases hj : j ∈ A
    · obtain ⟨E,me,pe,ge⟩ := hq j hj
      exact ⟨E,me,ge,fun _ => pe⟩
    · exact ⟨∅,MeasurableSet.empty,by simp,fun h => (hj h).elim⟩
  choose E me ge pe using wit
  let batch (x : Hist O M) := fun i => read (x i)
  have mb : Measurable batch := measurable_pi_lambda _ fun i => mr.comp (measurable_pi_apply i)
  let D : Set (Hist O L × Hist O M) := {p | batch p.2 ∈ E (idx p.1)}
  have md : MeasurableSet D := by
    have he : D = ⋃ j : ℕ, (idx ⁻¹' {j}) ×ˢ (batch ⁻¹' E j) := by ext p; simp [D,Set.mem_prod]
    rw [he]
    exact MeasurableSet.iUnion fun j => (mi (measurableSet_singleton j)).prod (mb (me j))
  let cut (x : Hist O (L+M)) := (takeHist (Nat.le_add_right L M) x,lastHist L M x)
  have mc : Measurable cut := (measurable_take _).prodMk (measurable_last _ _)
  refine ⟨cut ⁻¹' D,mc md,fun x hx => ge _ _ hx,?_⟩
  let f := D.indicator (fun _ => (1 : ℝ≥0∞))
  have mf : Measurable f := measurable_const.indicator md
  have ind : (cut ⁻¹' D).indicator (1 : Hist O (L+M) → ℝ≥0∞) = fun x => f (cut x) := by
    funext x
    by_cases hx : cut x ∈ D <;> simp [f,Set.indicator,hx]
  rw [← lintegral_indicator_one (mc md),ind]
  change _ ≤ ∫⁻ x, f (takeHist _ x,lastHist L M x) ∂transcriptLaw (repeatReadout R M) ρ.coefficients
  rw [repeated_integral R M ρ.coefficients f mf]
  let μ := sequentialLaw (R.round ρ.coefficients) L (Nat.le_succ L)
  have ma := mi (Set.to_countable A).measurableSet
  calc
    _ ≤ ENNReal.ofReal ((1-d)*(1-d)) := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg d])
    _ = ENNReal.ofReal (1-d) * ENNReal.ofReal (1-d) := ENNReal.ofReal_mul (by linarith)
    _ ≤ ENNReal.ofReal (1-d) * μ (idx ⁻¹' A) := by gcongr
    _ = ∫⁻ h, (idx ⁻¹' A).indicator (fun _ => ENNReal.ofReal (1-d)) h ∂μ :=
      (lintegral_indicator_const ma _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro h
      by_cases hh : h ∈ idx ⁻¹' A
      · rw [Set.indicator_of_mem hh]
        have hei : (fun y => f (h,y)) = (batch ⁻¹' E (idx h)).indicator (fun _ => (1 : ℝ≥0∞)) := by
          funext y
          by_cases hy : batch y ∈ E (idx h) <;> simp [f,D,Set.indicator,hy]
        change _ ≤ ∫⁻ y, f (h,y) ∂Measure.pi (fun _ : Fin M => R.round ρ.coefficients (Fin.last L) h)
        rw [hei,lintegral_indicator_const (mb (me _)) _,one_mul,R.round_born _ ρ.density]
        let := (R.povm (Fin.last L) h).law_prob _ ρ.density
        rw [← Measure.map_apply mb (me _),Measure.pi_map_pi (f := fun _ : Fin M => read) (fun _ => mr.aemeasurable),hlaw]
        exact pe _ hh
      · simp [Set.indicator_of_notMem hh]

end
end AgnGaussTomo.RobustReadout

namespace AgnGaussTomo.RobustReadout
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal
noncomputable section

abbrev Lab (n : ℕ) := (Fin n ⊕ Fin n → ℝ) × ℝ
abbrev Sample (n : ℕ) := EuclideanSpace ℝ (Fin n ⊕ Fin n)
abbrev Cov (n : ℕ) := Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ
abbrev Density (n : ℕ) := State (Occupation (Fin n))

/-- The same calibration prefix supports any decoder with a fresh-batch guarantee for
every seed covariance bounded by twice the reference covariance. -/
theorem calibrated_protocol {Z : Type} (n : ℕ) (hn : 1 ≤ n) (κ δ : ℝ) (hκ : 1 ≤ κ)
    (hδ : 0 < δ) (hδ' : δ < 1) (M : ℕ) (decode : Cov n → Hist (Sample n) M → Z) :
    ∃ (K B : ℕ) (S : AdaptiveScheme n (B*K+M) (Lab n)) (est : Hist (Lab n) (B*K+M) → Z),
      (K:ℝ) ≤ 5 * LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/(δ/2)+20000)*20000^2 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ (∀ x, ∃ W y, est x = decode W y) ∧
      ∀ (ρ π : Density n) (m : Fin n ⊕ Fin n → ℝ) (V : Cov n), IsGaussianState π m V →
        (κ • V - (1/2:ℝ) • 1).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal (1/20000) →
        ∀ good : Z → Prop,
          (∀ (W : Cov n) (P : FockPOVM (Occupation (Fin n)) (Sample n)),
            IsGaussianMeasurement P W → ((2:ℝ) • V-W).PosSemidef →
            ∃ E : Set (Hist (Sample n) M), MeasurableSet E ∧
              ENNReal.ofReal (1-δ/2) ≤ (Measure.pi fun _ : Fin M => P.law ρ.coefficients) E ∧
              ∀ y ∈ E, good (decode W y)) →
          Succeeds S ρ.coefficients (fun x => good (est x)) δ := by
  classical
  obtain ⟨K,B,R,idx,w,P,hK,hB,hR,mi,hP,hmap,hcal⟩ :=
    robust_iterative_seed_calibration n hn κ (δ/2) hκ (by positivity) (by linarith)
  let read (v : Lab n) : Sample n := WithLp.toLp 2 v.1
  have mr : Measurable read := (PiLp.continuous_toLp 2 _).measurable.comp measurable_fst
  let est (x : Hist (Lab n) (B*K+M)) :=
    decode (w (idx (takeHist (Nat.le_add_right (B*K) M) x))) (fun i => read (lastHist (B*K) M x i))
  refine ⟨K,B,repeatReadout R M,est,hK,hB,?_,fun x => ⟨_,_,rfl⟩,?_⟩
  · intro t x
    dsimp only [repeatReadout]
    split <;> exact hR _ _
  intro ρ π m V hg hinit hdist good hdec
  let A : Set ℕ := {j | ((2:ℝ) • V-w j).PosSemidef}
  have h := finish_batch (M := M) R ρ idx mi read mr (fun j => (P j).law ρ.coefficients)
    (hmap ρ) A (fun j y => good (decode (w j) y)) (δ/2) (by positivity) (by linarith)
    (hcal ρ π m V hg hinit hdist) (fun j hj => hdec (w j) (P j) (hP j) hj)
  simpa only [show 2*(δ/2)=δ by ring] using h

end
end AgnGaussTomo.RobustReadout

namespace AgnGaussTomo
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal

/-- End-to-end unsqueezing for mixed Gaussian comparators. The total copies are the
sum of the calibration and reconstruction batches. Both budgets display the confidence
dependence, including the logarithm of the number of calibration stages. -/
theorem iterative_gaussian_reconstruction (n : ℕ) (hn : 1 ≤ n) (κ δ t : ℝ)
    (hκ : 1 ≤ κ) (hδ : 0 < δ) (hδ' : δ < 1) (ht : 0 < t) (ht' : t ≤ 1/20000) :
    ∃ (K B M : ℕ) (S : AdaptiveScheme n (B*K+M) ((Fin n ⊕ Fin n → ℝ) × ℝ))
      (est : (Fin (B*K+M) → (Fin n ⊕ Fin n → ℝ) × ℝ) → State (Occupation (Fin n))),
      (K:ℝ) ≤ 5 * LL κ ∧
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+((K:ℝ)+1)/(δ/2)+20000)*20000^2 ∧
      (M:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/(δ/2)+1/t)/t^2 ∧
      AgnGaussTomo.IsGaussianScheme S ∧ (∀ x, est x ∈ OptGaussTomo.boseGauss n) ∧
      ∀ (ρ π : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
        (V : OscillatorCovariance (Fin n)), GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal t →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (est x).coefficients ≤
          ENNReal.ofReal (60000*(n:ℝ)*t)) δ := by
  obtain ⟨M,decode,hM,hout,hdec⟩ := calibrated_gaussian_reconstruction n hn (δ/2) t
    (by positivity) (by linarith) ht ht'
  obtain ⟨K,B,R,est,hK,hB,hR,range,law⟩ := RobustReadout.calibrated_protocol n hn κ δ hκ hδ hδ' M decode
  refine ⟨K,B,M,R,est,hK,hB,hM,hR,?_,?_⟩
  · intro x
    obtain ⟨W,y,hy⟩ := range x
    exact hy ▸ hout W y
  intro ρ π m V hg hinv hcl
  have hπ := GroupedCalibration.grouped_gaussian π m V hg
  have hinit := GroupedCalibration.vacuum_seed_bound π m V hg κ hinv
  exact law ρ π _ _ hπ hinit (hcl.trans (ENNReal.ofReal_le_ofReal ht'))
    (fun z => traceDist ρ.coefficients z.coefficients ≤ ENNReal.ofReal (60000*(n:ℝ)*t))
    (fun W P hp hseed => hdec W P ρ π _ _ hp hπ hseed hcl)

end AgnGaussTomo

namespace AgnGaussTomo

open Real

/-- Combining the calibration and reconstruction batch bounds with confidence
`δ/2` each, and reconstruction tolerance `ε/10^8`, gives the copy bound
of Theorem 3.6 for every universal constant `C ≥ 10^35`. -/
theorem pure_warm_start_copy_bound (n K B M : ℕ) (ε δ κ C : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hδ : 0 < δ) (hδ1 : δ < 1 / 2)
    (hC : 10^35 ≤ C) (hK : (K : ℝ) ≤ 5 * LL κ)
    (hB : (B : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
      log (exp 1 + (n+n : ℕ) + ((K : ℝ)+1)/(δ/2) + 20000) * 20000^2)
    (hM : (M : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 *
      log (exp 1 + (n+n : ℕ) + 1/(δ/2) + 1/(ε/10^8)) / (ε/10^8)^2) :
    ((B*K+M : ℕ) : ℝ) ≤ C * (n : ℝ)^2 / ε^2 * LL κ * log (1/δ)^5 *
      log (exp 1 + n + 1/ε + 1/δ + LL κ)^C := by
  let H := exp 1 + n + 1/ε + 1/δ + LL κ
  have hn : 0 ≤ (n : ℝ) := by positivity
  have he := exp_pos (1 : ℝ)
  have hu : 0 < 1/ε := by positivity
  have hv : 0 < 1/δ := by positivity
  have hL : 1 ≤ LL κ := le_max_left _ _
  have hH : exp 1 ≤ H := by dsimp [H]; linarith
  have hH1 : 1 ≤ H := (one_le_exp (by norm_num : 0 ≤ (1 : ℝ))).trans hH
  have hlogH : 1 ≤ log H := by simpa using log_le_log he hH
  have hquad : H ≤ H^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hH1) (show 0 ≤ H by linarith)]
  have hg (x : ℝ) (hx : 0 < x) (hb : x ≤ 10^9 * H^2) : log x ≤ 2*10^9 * log H := by
    have h := log_le_log hx hb
    rw [log_mul (by norm_num) (by positivity : H^2 ≠ 0), log_pow H] at h
    have hc := log_le_self (by norm_num : (0 : ℝ) ≤ 10^9)
    refine h.trans ((add_le_add hc (le_refl _)).trans ?_)
    norm_num
    linarith only [hlogH]
  have hKH : (K : ℝ)+1 ≤ 6*H := by dsimp [H]; linarith
  have hvH : 1/δ ≤ H := by dsimp [H]; linarith
  have hp := mul_le_mul hKH hvH hv.le (by linarith : 0 ≤ 6*H)
  have hprod : ((K : ℝ)+1)/(δ/2) ≤ 12*H^2 := by
    rw [show ((K : ℝ)+1)/(δ/2) = 2*(((K : ℝ)+1)*(1/δ)) by ring]
    linarith only [hp, show 6*H*H = 6*H^2 by ring]
  have hhead : exp 1 + ((n+n : ℕ) : ℝ) ≤ 2*H := by push_cast; dsimp [H]; linarith
  have hlogB := hg (exp 1 + (n+n : ℕ) + ((K : ℝ)+1)/(δ/2) + 20000) (by positivity) (by
    linarith only [hhead,hprod,hquad,hH1])
  have hscaledδ : 1/(δ/2) = 2*(1/δ) := by ring
  have hscaledε : 1/(ε/10^8) = 10^8*(1/ε) := by ring
  have huH : 1/ε ≤ H := by dsimp [H]; linarith
  have hlogM := hg (exp 1 + (n+n : ℕ) + 1/(δ/2) + 1/(ε/10^8)) (by positivity) (by
    rw [hscaledδ,hscaledε]
    linarith only [hhead,hvH,huH,hquad,hH1])
  let X := (n : ℝ)^2 / ε^2 * LL κ * log H
  have hεsq : ε^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hε1) (show 0 ≤ 1+ε by linarith)]
  have hnε : (n : ℝ)^2 ≤ n^2 / ε^2 := by
    apply (le_div_iff₀ (by positivity)).mpr
    simpa using mul_le_mul_of_nonneg_left hεsq (sq_nonneg (n : ℝ))
  have hb : (B : ℝ)*(K : ℝ) ≤ 10^25 * X := by
    calc (B : ℝ)*K ≤ (32768 * ((n+n : ℕ) : ℝ)^2 * (2*10^9*log H) * 20000^2) * (5*LL κ) := by
           apply mul_le_mul (hB.trans ?_) hK (by positivity) (by positivity)
           gcongr
         _ = 524288000000000000000000 * ((n : ℝ)^2 * LL κ * log H) := by push_cast; ring
         _ ≤ 10^25 * X := by dsimp [X]; gcongr; norm_num
  have hm : (M : ℝ) ≤ 10^31 * X := by
    calc (M : ℝ) ≤ 32768 * ((n+n : ℕ) : ℝ)^2 * (2*10^9*log H) / (ε/10^8)^2 := by
           exact hM.trans (by gcongr)
         _ = 2621440000000000000000000000000 * ((n : ℝ)^2 / ε^2 * log H) := by
           push_cast
           ring
         _ ≤ 10^31 * X := by
           have h := mul_le_mul_of_nonneg_left hL (show 0 ≤ (n : ℝ)^2 / ε^2 by positivity)
           dsimp [X]
           gcongr <;> first | simpa using h | norm_num
  have hhalf : (1/2 : ℝ) ≤ log (1/δ) := by
    refine le_trans (by linarith [log_two_gt_d9] : (1/2 : ℝ) ≤ log 2) (log_le_log (by norm_num) ?_)
    apply (le_div_iff₀ hδ).mpr
    linarith
  have hf : (1/32 : ℝ) ≤ log (1/δ)^5 := by
    calc (1/32 : ℝ) = (1/2 : ℝ)^5 := by norm_num
         _ ≤ _ := pow_le_pow_left₀ (by norm_num) hhalf 5
  have hrpow : log H ≤ (log H)^C := by
    simpa using rpow_le_rpow_of_exponent_le hlogH (by linarith only [hC] : (1 : ℝ) ≤ C)
  have hX : 0 ≤ X := by dsimp [X]; positivity
  push_cast
  change (B : ℝ)*K+M ≤ C * n^2 / ε^2 * LL κ * log (1/δ)^5 * (log H)^C
  calc _ ≤ (10^25 + 10^31)*X := by linarith only [hb,hm]
       _ ≤ (10^35 / 32) * X := mul_le_mul_of_nonneg_right (by norm_num) hX
       _ = (10^35 * (n : ℝ)^2 / ε^2 * LL κ) * (1/32) * log H := by dsimp [X]; ring
       _ ≤ _ := by gcongr

end AgnGaussTomo

namespace AgnGaussTomo.PureWarm
open MeasureTheory ProbabilityTheory BosonicLearn BosonicResources Matrix
open QAlgorithms.Papers.Independent.Dependency50.P33 (State NuclearExpansion traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)
open scoped ENNReal
noncomputable section
private lemma traceDist_zero_modes (ρ σ : State (Occupation (Fin 0))) :
    traceDist σ.coefficients ρ.coefficients = 0 := by
  have huniq : ∀ u v : Occupation (Fin 0), u = v := fun u v => funext fun i => i.elim0
  have hval : ∀ (τ : State (Occupation (Fin 0))) (u v : Occupation (Fin 0)),
      τ.coefficients u v = 1 := by
    intro τ u v
    have hd := τ.density
    rw [huniq v u]
    have him : (τ.coefficients u u).im = 0 := by
      classical
      have h := (hd.2.1 {u} (fun _ => 1)).1
      simpa using h
    have hre : (τ.coefficients u u).re = 1 := by
      have h := hd.2.2.2
      rw [tsum_eq_single u (fun i hi => absurd (huniq i u) hi)] at h
      exact h
    exact Complex.ext (by simp [hre]) (by simp [him])
  have heq : σ.coefficients - ρ.coefficients = 0 := by
    ext u v
    simp [hval σ u v, hval ρ u v]
  unfold traceDist
  rw [heq]
  have h0 : traceSize (0 : Matrix (Occupation (Fin 0)) (Occupation (Fin 0)) ℂ) = 0 := by
    refine le_antisymm ?_ (by simp)
    let e : NuclearExpansion (0 : Matrix (Occupation (Fin 0)) (Occupation (Fin 0)) ℂ) :=
      { left := fun _ => 0
        right := fun _ => 0
        summable := by simp [summable_zero]
        coefficients := by
          intro i j
          simp }
    have h : traceSize (0 : Matrix (Occupation (Fin 0)) (Occupation (Fin 0)) ℂ) ≤
        ENNReal.ofReal (∑' n : ℕ, ‖e.left n‖ * ‖e.right n‖) := iInf_le _ e
    simpa [e] using h
  rw [h0]
  simp


private def emptyScheme (n : ℕ) : AdaptiveScheme n 0 (RobustReadout.Lab n) where
  povm i := i.elim0
  round _ i := i.elim0
  round_markov _ i := i.elim0
  round_born _ _ i := i.elim0

private lemma empty_success (n : ℕ) (ρ : RobustReadout.Density n) (P : Prop) (hP : P)
    (δ : ℝ) (hd : 0 ≤ δ) : Succeeds (emptyScheme n) ρ.coefficients (fun _ => P) δ := by
  refine ⟨Set.univ,MeasurableSet.univ,fun _ _ => hP,?_⟩
  simpa [transcriptLaw,sequentialLaw] using (ENNReal.ofReal_le_one.mpr (show 1-δ ≤ 1 by linarith))

private lemma a_pure_gaussian (n : ℕ) : ∃ σ : RobustReadout.Density n, σ ∈ OptGaussTomo.bosePure n := by
  let V := (1/2:ℝ) • (1 : RobustReadout.Cov n)
  obtain ⟨σ,h,p⟩ := pure_covariance_realization V (PosDef.one.smul (by norm_num)) (by
    dsimp only; simp [V,smul_smul]; norm_num)
  exact ⟨σ,⟨_,_,h⟩,p⟩

/-- The one-batch guarantee that is used after a pure reference has been calibrated.
Its estimator and its copy count are independent of the unknown contamination level. -/
def PureBatchGuarantee : Prop :=
  ∀ (n : ℕ), 1≤n → ∀ (δ η : ℝ), 0<δ → δ<1 → 0<η → η≤1 →
    ∃ (B : ℕ) (decode : RobustReadout.Cov n → RobustReadout.Hist (RobustReadout.Sample n) B →
        RobustReadout.Density n),
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/δ+1/η)/η^2 ∧
      (∀ W x, decode W x ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : RobustReadout.Cov n) (P : FockPOVM (Occupation (Fin n)) (RobustReadout.Sample n))
        (ρ π : RobustReadout.Density n) (m : Fin n ⊕ Fin n → ℝ) (V : RobustReadout.Cov n) (o : ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m V → IsPure π → ((2:ℝ) • V-W).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → 4*o+15*η ≤ 1/1800 →
        ∃ E : Set (RobustReadout.Hist (RobustReadout.Sample n) B), MeasurableSet E ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin B => P.law ρ.coefficients) E ∧
          ∀ x ∈ E, traceDist ρ.coefficients (decode W x).coefficients ≤ ENNReal.ofReal (1801*o+6750*η)

/-- Uniform warm-start guarantee with linear contamination error. -/
theorem warm_start_linear (batch : PureBatchGuarantee)
    (n : ℕ) (ε δ κ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) (hδ' : δ < 1/2) (hκ : 1 ≤ κ) :
    ∃ (N : ℕ) (S : AdaptiveScheme n N (RobustReadout.Lab n))
      (est : RobustReadout.Hist (RobustReadout.Lab n) N → RobustReadout.Density n),
      (N:ℝ) ≤ (10^35:ℝ) * (n:ℝ)^2 / ε^2 * LL κ * Real.log (1/δ)^5 *
        Real.log (Real.exp 1+n+1/ε+1/δ+LL κ)^(10^35:ℝ) ∧
      AgnGaussTomo.IsGaussianScheme S ∧ (∀ x, est x ∈ OptGaussTomo.bosePure n) ∧
      ∀ (ρ π : RobustReadout.Density n) (m : InterleavedQuadrature (Fin n) → ℝ)
        (V : OscillatorCovariance (Fin n)) (o : ℝ), π ∈ OptGaussTomo.bosePure n →
        GaussianAt π.coefficients m V → opNorm V⁻¹ ≤ κ →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → o≤1/100000 →
        Succeeds S ρ.coefficients (fun x => traceDist ρ.coefficients (est x).coefficients ≤
          ENNReal.ofReal (1801*o+ε)) δ := by
  have hlog : 0 ≤ Real.log (1/δ) := Real.log_nonneg (by rw [le_div_iff₀ hδ]; linarith)
  have hLL : 0 ≤ LL κ := (show (0:ℝ) ≤ 1 by norm_num).trans (le_max_left _ _)
  have hg : 0 ≤ Real.log (Real.exp 1+n+1/ε+1/δ+LL κ) :=
    Real.log_nonneg (by
      have hn0 : (0:ℝ) ≤ n := by positivity
      linarith [Real.add_one_le_exp 1, (one_div_pos.mpr hε), (one_div_pos.mpr hδ)])
  by_cases hcases : n = 0 ∨ 1 ≤ ε
  · obtain ⟨σ,hs⟩ := a_pure_gaussian n
    refine ⟨0,emptyScheme n,fun _ => σ,?_,(fun i => i.elim0),fun _ => hs,?_⟩
    · simp only [Nat.cast_zero]; positivity
    intro ρ π m V o hπ _ _ _ ho _
    apply empty_success n ρ _ _ δ hδ.le
    rcases hcases with rfl | hεbig
    · rw [traceDist_zero_modes σ ρ]; exact bot_le
    · refine (traceDist_le_one ρ σ).trans ?_
      exact ENNReal.one_le_ofReal.mpr (by linarith)
  have hn : 1 ≤ n := by omega
  have hε1 : ε ≤ 1 := by by_contra h; exact hcases (Or.inr (le_of_lt (not_le.mp h)))
  let η := ε/10^8
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp [η]; linarith
  obtain ⟨M,decode,hM,hout,hdec⟩ := batch n hn (δ/2) η (by positivity) (by linarith) hη hη1
  obtain ⟨K,B,R,est,hK,hB,hR,hrange,law⟩ := RobustReadout.calibrated_protocol n hn κ δ hκ hδ
    (by linarith) M decode
  refine ⟨B*K+M,R,est,pure_warm_start_copy_bound n K B M ε δ κ _ hε hε1 hδ hδ'
    (le_refl _) hK hB hM,hR,?_,?_⟩
  · intro x
    obtain ⟨W,y,hy⟩ := hrange x
    exact hy ▸ hout W y
  intro ρ π m V o hp hg hinv hcl ho hsmall
  have hπ := GroupedCalibration.grouped_gaussian π m V hg
  have init := GroupedCalibration.vacuum_seed_bound π m V hg κ hinv
  apply law ρ π _ _ hπ init (hcl.trans (ENNReal.ofReal_le_ofReal (by linarith)))
    (fun z => traceDist ρ.coefficients z.coefficients ≤ ENNReal.ofReal (1801*o+ε))
  intro W P hP hV
  obtain ⟨E,me,mass,bound⟩ := hdec W P ρ π _ _ o hP hπ hp.2 hV hcl ho (by dsimp [η]; linarith)
  refine ⟨E,me,mass,fun x hx => (bound x hx).trans (ENNReal.ofReal_le_ofReal ?_)⟩
  dsimp [η]; linarith

end
end AgnGaussTomo.PureWarm

open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (GaussianAt InterleavedQuadrature OscillatorCovariance)

open AgnGaussTomo

theorem solution : ∃ optBarTr : ℝ, 0 < optBarTr ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (n : ℕ) (ε δ κ : ℝ), 0 < ε → 0 < δ → δ < 1 / 2 → 1 ≤ κ →
      ∃ (N : ℕ) (S : BosonicLearn.AdaptiveScheme n N ((Fin n ⊕ Fin n → ℝ) × ℝ))
        (est : (Fin N → (Fin n ⊕ Fin n → ℝ) × ℝ) → State (Occupation (Fin n))),
        (N : ℝ) ≤ C * (n : ℝ) ^ 2 / ε ^ 2 * LL κ * Real.log (1 / δ) ^ 5 *
          Real.log (Real.exp 1 + n + 1 / ε + 1 / δ + LL κ) ^ C ∧
        IsGaussianScheme S ∧
        (∀ x, est x ∈ OptGaussTomo.bosePure n) ∧
        ∀ (ρ ψ : State (Occupation (Fin n))) (m : InterleavedQuadrature (Fin n) → ℝ)
          (V : OscillatorCovariance (Fin n)) (o : ℝ),
          ψ ∈ OptGaussTomo.bosePure n → GaussianAt ψ.coefficients m V → opNorm V⁻¹ ≤ κ →
          BosonicLearn.traceDist ρ.coefficients ψ.coefficients ≤ ENNReal.ofReal o →
          0 ≤ o → o ≤ optBarTr →
          Succeeds S ρ.coefficients (fun x =>
            BosonicLearn.traceDist ρ.coefficients (est x).coefficients ≤
              ENNReal.ofReal (C * o * (1 + |Real.log o|) ^ C + ε)) δ := by
  refine ⟨1/100000,by norm_num,10^35,by norm_num,?_⟩
  intro n ε δ κ hε hδ hδ' hκ
  obtain ⟨N,S,est,hN,hS,hout,hs⟩ :=
    PureWarm.warm_start_linear calibrated_pure_batch n ε δ κ hε hδ hδ' hκ
  refine ⟨N,S,est,hN,hS,hout,?_⟩
  intro ρ ψ m V o hp hg hinv hcl ho hsmall
  obtain ⟨E,me,g,mass⟩ := hs ρ ψ m V o hp hg hinv hcl ho hsmall
  refine ⟨E,me,fun x hx => (g x hx).trans (ENNReal.ofReal_le_ofReal ?_),mass⟩
  have hf : (1:ℝ) ≤ (1+|Real.log o|)^(10^35:ℝ) :=
    Real.one_le_rpow (by linarith only [abs_nonneg (Real.log o)]) (by norm_num)
  have hC : (1801:ℝ) ≤ 10^35 := by norm_num
  exact add_le_add_left ((mul_le_mul_of_nonneg_right hC ho).trans
    (le_mul_of_one_le_right (by positivity) hf)) ε
