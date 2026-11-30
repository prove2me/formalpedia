-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegBound.rows_mul_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T16:50:12.135784+00:00
-- url     : https://prove2.me/submissions/9aed65ff-bb02-469b-b892-22bc91f10d5d

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_d2.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DegreeBoundedOfBasis
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Topology
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegBound
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.DegBound
theorem _root_.solution (x : GA E n) (M : Matrix (Fin n) (Fin k) E) (s : Fin k → Fin n)
    (hs : M.submatrix s id = 1) :
    x.val.submatrix s id * ((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))) = 1 := by
  have h : x.val * ((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))) = M.map (algebraMap E (Ad E)) := by
    rw [← Matrix.mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
  have h2 : (x.val.submatrix s id * ((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E)))) =
      (x.val * ((x⁻¹ : GA E n).val * M.map (algebraMap E (Ad E)))).submatrix s id := by
    ext i j; rfl
  rw [h2, h]
  have h3 : (M.map (algebraMap E (Ad E))).submatrix s id = (M.submatrix s id).map (algebraMap E (Ad E)) := rfl
  rw [h3, hs]
  exact Matrix.map_one _ (map_zero _) (map_one _)
end GlobalTheory.CompanionTheory.DegBound
