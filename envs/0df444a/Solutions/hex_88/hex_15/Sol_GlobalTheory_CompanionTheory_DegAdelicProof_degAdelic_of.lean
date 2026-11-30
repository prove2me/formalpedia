-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegAdelicProof.degAdelic_of
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T09:29:11.008982+00:00
-- url     : https://prove2.me/submissions/4c6ae27a-5180-4e1c-b31c-a3923cbdadd9

import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegAdelicProof
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1

theorem aux_ultra {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    IsUltrametricDist (w.adicCompletion E) := by
  first
    | infer_instance
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => Valued.toNormedField.norm_add_le_max_norm _ _ x y
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => IsUltrametricDist.norm_add_le_max x y

theorem aux_li {K : Type} [Field K] {n k : ℕ} (M : Matrix (Fin n) (Fin k) K)
    (h : LinearIndependent K Mᵀ) : ∃ L : Matrix (Fin k) (Fin n) K, L * M = 1 := by
  have hinj : Function.Injective (Matrix.toLin' M) := by
    have : Function.Injective M.mulVec := Matrix.mulVec_injective_iff.mpr h
    exact this
  obtain ⟨g, hg⟩ := (Matrix.toLin' M).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_id] at this
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegAdelicProof
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
theorem _root_.solution (hF : MulF) (hI : MulI) (hL : LogAbsBasic) (hS : FinSupp) : DegAdelic  := by
  intro E _ _ _ n k x t s M hli hts
  have hu : ∀ w : HeightOneSpectrum (𝓞 E), IsUltrametricDist (w.adicCompletion E) := aux_ultra
  obtain ⟨Li, hLi⟩ := aux_li M hli
  set A : Matrix (Fin n) (Fin k) (Ad E) := (x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E)) with hA
  set d : Matrix (Fin k) (Fin k) (Ad E) := (s⁻¹ : GA E k).val with hd
  have tinv : (t⁻¹ : GA E n).val * M.map (algebraMap E (Ad E)) = M.map (algebraMap E (Ad E)) * d := by
    have h1 := congrArg (fun Z => (t⁻¹ : GA E n).val * Z * (s⁻¹ : GA E k).val) hts
    simp only [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul] at h1
    rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one] at h1
    exact h1.symm
  have fr : ((t * x)⁻¹ : GA E n).val * M.map (algebraMap E (Ad E)) = A * d := by
    rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, tinv, hA, Matrix.mul_assoc]
  have hY : (Li.map (algebraMap E (Ad E)) * x.val) * A = 1 := by
    rw [hA, Matrix.mul_assoc, ← Matrix.mul_assoc x.val, Units.mul_inv, Matrix.one_mul, ← Matrix.map_mul, hLi]
    exact Matrix.map_one _ (map_zero _) (map_one _)
  obtain ⟨nzI, nzF, fin⟩ := hS E (Fin n) (Fin k) A _ hY
  have hdu : IsUnit d.det := by
    have : d * (s : GA E k).val = 1 := by rw [hd, Units.inv_mul]
    have h2 := congrArg Matrix.det this
    rw [Matrix.det_mul, Matrix.det_one] at h2
    exact IsUnit.of_mul_eq_one _ h2
  have su : IsUnit (s.val.det) := (Matrix.isUnit_iff_isUnit_det _).mp s.isUnit
  have fin2 := (hL E).1 _ hdu
  have h0 : logAbs d.det = -logAbs s.val.det := by
    have prod : d.det * s.val.det = 1 := by
      rw [← Matrix.det_mul, hd, Units.inv_mul, Matrix.det_one]
    have a := (hL E).2.1 _ _ hdu su
    have b := (hL E).2.2 1 one_ne_zero
    rw [map_one] at b
    rw [prod, b] at a
    linarith
  have nzv : ∀ v : InfinitePlace E, ‖cV v d.det‖ ≠ 0 := fun v => norm_ne_zero_iff.mpr (hdu.map (cV v)).ne_zero
  have nzw : ∀ w : HeightOneSpectrum (𝓞 E), ‖cW w d.det‖ ≠ 0 := fun w => norm_ne_zero_iff.mpr (hdu.map (cW w)).ne_zero
  have dm : ∀ {R : Type} [CommRing R] (f : Ad E →+* R), (d.map f).det = f d.det := by
    intro R _ f
    exact (RingHom.map_det f d).symm
  have eI : ∀ v, Real.log (nI ((A * d).map (cV v))) = Real.log (nI (A.map (cV v))) + Real.log (‖cV v d.det‖ ^ 2) := by
    intro v
    rw [Matrix.map_mul, (hI (Fin n) (Fin n) (Fin k) _).2.1, dm, Real.log_mul (nzI v) (pow_ne_zero _ (nzv v))]
  have eF : ∀ w : HeightOneSpectrum (𝓞 E), Real.log (nF ((A * d).map (cW w)))
      = Real.log (nF (A.map (cW w))) + Real.log ‖cW w d.det‖ := by
    intro w
    haveI := hu w
    rw [Matrix.map_mul, (hF (w.adicCompletion E) (Fin n) (Fin n) (Fin k) _).2.1, dm, Real.log_mul (nzF w) (nzw w)]
  have f1 : (Function.support fun w : HeightOneSpectrum (𝓞 E) => Real.log (nF (A.map (cW w)))).Finite := by
    refine fin.subset fun w hw => ?_
    intro h
    exact hw (by show Real.log (nF (A.map (cW w))) = 0; rw [h, Real.log_one])
  have dg : ∀ y : GA E n, degM y M = -(∑ v, Real.log (nI (((y⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))).map (cV v))) +
      ∑ᶠ w, Real.log (nF (((y⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))).map (cW w)))) := fun y => rfl
  rw [dg, dg, fr, ← hA, Finset.sum_congr rfl (fun v _ => eI v), finsum_congr eF, Finset.sum_add_distrib,
    finsum_add_distrib f1 fin2]
  unfold PositivityTheory.Rg.BcB.logAbs at h0 ⊢
  linarith

