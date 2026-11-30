-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBasisGen.degG_reindex
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:28:45.656191+00:00
-- url     : https://prove2.me/submissions/a7e7c97e-1cf8-4ddf-8f52-624744b91a85

import Definitions.hex_1f.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBasisGeneral
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBasisGen

theorem aux_ultra {E : Type} [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) :
    IsUltrametricDist (w.adicCompletion E) := by
  first
    | infer_instance
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => Valued.toNormedField.norm_add_le_max_norm _ _ x y
    | exact IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm fun x y => IsUltrametricDist.norm_add_le_max x y

section
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}

theorem aux_sub {κ κ' : Type} (e : κ' ≃ κ) (x : GA E n) (M : Matrix (Fin n) κ E) :
    ((x⁻¹ : GA E n).val * (M.submatrix id e).map (algebraMap E (Ad E)))
      = ((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))).submatrix id e := rfl

theorem aux_smul {κ : Type} [Fintype κ] [DecidableEq κ] {R : Type} [CommRing R] (f : Ad E →+* R) (x : GA E n)
    (P : Matrix (Fin n) κ E) (s : Matrix κ κ E) :
    (((x⁻¹ : GA E n).val * (P * s).map (algebraMap E (Ad E))).map f)
      = (((x⁻¹ : GA E n).val * P.map (algebraMap E (Ad E))).map f) * ((s.map (algebraMap E (Ad E))).map f) := by
  have e : (x⁻¹ : GA E n).val * (P * s).map (algebraMap E (Ad E))
      = ((x⁻¹ : GA E n).val * P.map (algebraMap E (Ad E))) * s.map (algebraMap E (Ad E)) := by
    rw [Matrix.map_mul, Matrix.mul_assoc]
  rw [e]
  exact Matrix.map_mul

theorem aux_det {κ : Type} [Fintype κ] [DecidableEq κ] {R : Type} [CommRing R] (f : Ad E →+* R) (s : Matrix κ κ E) :
    ((s.map (algebraMap E (Ad E))).map f).det = f (algebraMap E (Ad E) s.det) := by
  rw [RingHom.map_det, RingHom.map_det]
  rfl
end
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
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc
open PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBasisGen
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n : ℕ}
theorem _root_.solution (hF : WedgeF) (hI : WedgeI) {κ κ' : Type} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] (e : κ' ≃ κ) (x : GA E n) (M : Matrix (Fin n) κ E) :
    degG x (M.submatrix id e) = degG x M  := by
  have hu : ∀ w : HeightOneSpectrum (𝓞 E), IsUltrametricDist (w.adicCompletion E) := aux_ultra
  unfold PositivityTheory.Rg.BcB.D1.degG
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun v _ => ?_
    congr 1
    exact (hI (Fin n)).reindex κ κ' e (((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))).map (cV v))
  · refine finsum_congr fun w => ?_
    congr 1
    haveI := hu w
    exact (hF (w.adicCompletion E) (Fin n)).reindex κ κ' e (((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))).map (cW w))

