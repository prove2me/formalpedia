-- Prove2me | solution 1 for AgnGaussTomo.calibrated_pure_batch
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-12-09T01:37:05.029183+00:00
-- url     : https://prove2.me/submissions/88ede14d-8046-47b8-b6d3-894e48cf8ba0

import Mathlib
import Theorems.hex_6f.hex_9d.Thm_AgnGaussTomo_gaussian_parameter_oracle_estimation
import Theorems.hex_13.hex_05.Thm_AgnGaussTomo_calibrated_pure_reconstruction
import Theorems.hex_ac.hex_9d.Thm_AgnGaussTomo_fockPOVM_tv_le_traceDist
import Theorems.hex_e3.hex_3a.Thm_BosonicResources_gaussian_measurement_law
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
import Theorems.hex_40.hex_70.Thm_BosonicLearn_traceDist_triangle

namespace AgnGaussTomo.PureBatch
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open Matrix MeasureTheory ProbabilityTheory MarkovChainCLT BosonicLearn BosonicResources
open scoped ENNReal Matrix MatrixOrder InnerProductSpace
noncomputable section
private abbrev G (n : ℕ) := Fin n ⊕ Fin n
private abbrev Obs (n : ℕ) := EuclideanSpace ℝ (G n)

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

/-- The robust final batch for a pure Gaussian reference after calibration. The estimator
uses the precision η to determine its sample size, uniformly over contamination o. -/
private theorem batch_theorem (n : ℕ) (hn : 1≤n)
    (δ η : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (hη : 0<η) (hη1 : η≤1) :
    ∃ (B : ℕ)
      (est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n))),
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/δ+1/η)/η^2 ∧
      (∀ W x, est W x ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (o : ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S → IsPure π → ((2:ℝ) • S-W).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → 4*o+15*η ≤ 1/1800 →
        ∃ E : Set (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet E ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin B => P.law ρ.coefficients) E ∧
          ∀ x ∈ E, traceDist ρ.coefficients (est W x).coefficients ≤ ENNReal.ofReal (1801*o+6750*η) := by
  classical
  obtain ⟨B,a,U,cost,_,_,hU,stat⟩ := gaussian_parameter_oracle_estimation (n+n) (by omega) δ η hδ hδ1 hη hη1
  obtain ⟨decode,pure,accurate⟩ := calibrated_pure_reconstruction n η hη
  let e : (Fin n ⊕ Fin n) ≃ Fin (n+n) := finSumFinEquiv
  let L := LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ e
  let f (x : Fin B → Obs n) := fun i => L (x i)
  have hf : Measurable f := measurable_pi_lambda _ fun i => L.continuous.measurable.comp (measurable_pi_apply i)
  let fitted (x : Fin B → Obs n) := multivariateGaussian (a (f x)) (U (f x))
  let Q (x : Fin B → Obs n) : ProbabilityMeasure (Obs n) :=
    ⟨(fitted x).map L.symm, Measure.isProbabilityMeasure_map L.symm.continuous.measurable.aemeasurable⟩
  refine ⟨B,fun W x => decode W (Q x),cost,fun W x => pure W _,?_⟩
  intro W P ρ π m S o hP hπ pπ hcal hcl ho small
  let law := P.law ρ.coefficients
  let _ : IsProbabilityMeasure law := P.law_prob _ ρ.density
  let _ : IsProbabilityMeasure (P.law π.coefficients) := P.law_prob _ π.density
  let _ : IsProbabilityMeasure (law.map L) := Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
  let sample : ProbabilityMeasure (EuclideanSpace ℝ (Fin (n+n))) := ⟨law.map L, inferInstance⟩
  obtain ⟨E,mE,mass,good⟩ := stat sample
  have hs := (gaussian_overlap _ _ _ _ _ _ hπ hπ).1
  have hgp := hP.choose_spec.1 (0 : Obs n)
  have hW := (gaussian_overlap _ _ _ _ _ _ hgp hgp).1
  have hC := hs.add hW
  have coord : (P.law π.coefficients).map L =
      multivariateGaussian (WithLp.toLp 2 (m ∘ e.symm)) ((S+W).submatrix e.symm e.symm) := by
    rw [gaussian_measurement_law P W hP π m S hπ,gaussian_coordinate_change e _ _ hC]
  have htv : tvDist (sample : Measure _) ((P.law π.coefficients).map L) ≤ o := by
    apply (tv_map_contraction L L.continuous.measurable law (P.law π.coefficients)).trans
    exact (ENNReal.ofReal_le_ofReal_iff ho).mp ((fockPOVM_tv_le_traceDist P ρ π).trans hcl)
  refine ⟨f ⁻¹' E,hf mE,?_,?_⟩
  · rw [← Measure.map_apply hf mE]
    change ENNReal.ofReal (1-δ) ≤ ((Measure.pi fun _ : Fin B => law).map f) E
    rw [Measure.pi_map_pi (f:=fun _ : Fin B => L) (fun _ => L.continuous.measurable.aemeasurable)]
    exact mass
  · intro x hx
    have fit := good (f x) hx (WithLp.toLp 2 (m ∘ e.symm)) _ (hC.submatrix e.symm.injective)
    rw [←coord] at fit
    let _ : IsProbabilityMeasure ((P.law π.coefficients).map L) :=
      Measure.isProbabilityMeasure_map L.continuous.measurable.aemeasurable
    have pull := tv_map_contraction L.symm L.symm.continuous.measurable (fitted x) ((P.law π.coefficients).map L)
    have undo : ((P.law π.coefficients).map L).map L.symm = P.law π.coefficients := by
      rw [Measure.map_map L.symm.continuous.measurable L.continuous.measurable]
      have id' : (L.symm ∘ L) = id := by funext z; simp
      rw [id',Measure.map_id]
    rw [undo] at pull
    have bound : tvDist (Q x : Measure (Obs n)) (P.law π.coefficients) ≤ 2*o+7*η :=
      pull.trans (fit.trans (by linarith only [htv]))
    rw [gaussian_measurement_law P W hP π m S hπ] at bound
    have pair := accurate W (Q x) π m S (2*o+7*η) hπ pπ hW.posSemidef hcal (by positivity) (by linarith) bound
    have total := (traceDist_triangle ρ.coefficients π.coefficients (decode W (Q x)).coefficients).trans (add_le_add hcl pair)
    rw [← ENNReal.ofReal_add ho (by positivity)] at total
    exact total.trans (ENNReal.ofReal_le_ofReal (by ring_nf; rfl))
end
end AgnGaussTomo.PureBatch

open MeasureTheory ProbabilityTheory Matrix BosonicResources BosonicLearn MarkovChainCLT
open QAlgorithms.Papers.Independent.Dependency50.P33 (State)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open scoped ENNReal Matrix MatrixOrder

theorem solution (n : ℕ) (hn : 1≤n)
    (δ η : ℝ) (hδ : 0<δ) (hδ1 : δ<1) (hη : 0<η) (hη1 : η≤1) :
    ∃ (B : ℕ)
      (est : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ →
        (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)) → State (Occupation (Fin n))),
      (B:ℝ) ≤ 32768*((n+n:ℕ):ℝ)^2*Real.log (Real.exp 1+(n+n:ℕ)+1/δ+1/η)/η^2 ∧
      (∀ W x, est W x ∈ OptGaussTomo.bosePure n) ∧
      ∀ (W : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)
        (P : FockPOVM (Occupation (Fin n)) (EuclideanSpace ℝ (Fin n ⊕ Fin n)))
        (ρ π : State (Occupation (Fin n))) (m : Fin n ⊕ Fin n → ℝ)
        (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (o : ℝ),
        IsGaussianMeasurement P W → IsGaussianState π m S → IsPure π → ((2:ℝ) • S-W).PosSemidef →
        traceDist ρ.coefficients π.coefficients ≤ ENNReal.ofReal o → 0≤o → 4*o+15*η ≤ 1/1800 →
        ∃ E : Set (Fin B → EuclideanSpace ℝ (Fin n ⊕ Fin n)), MeasurableSet E ∧
          ENNReal.ofReal (1-δ) ≤ (Measure.pi fun _ : Fin B => P.law ρ.coefficients) E ∧
          ∀ x ∈ E, traceDist ρ.coefficients (est W x).coefficients ≤ ENNReal.ofReal (1801*o+6750*η) := AgnGaussTomo.PureBatch.batch_theorem n hn δ η hδ hδ1 hη hη1
