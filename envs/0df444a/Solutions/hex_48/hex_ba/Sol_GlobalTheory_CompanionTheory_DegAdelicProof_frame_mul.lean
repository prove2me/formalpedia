-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DegAdelicProof.frame_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:29:12.004327+00:00
-- url     : https://prove2.me/submissions/ac89df58-6f5d-4377-8dbc-4a2474f78b9a

import Mathlib
import Definitions.hex_e5.hex_f3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_LogAbsBasic
import Definitions.hex_2b.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicDegreeFormula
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
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DegAdelicProof
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {n k : ℕ}
namespace GlobalTheory.CompanionTheory.DegAdelicProof
theorem _root_.solution (x t : GA E n) (s : GA E k) (M : Matrix (Fin n) (Fin k) E)
    (h : t.val * M.map (algebraMap E (Ad E)) = M.map (algebraMap E (Ad E)) * s.val) :
    frame (t * x) M = frame x M * (s⁻¹ : GA E k).val := by
  have h' : (t⁻¹ : GA E n).val * M.map (algebraMap E (Ad E)) =
      M.map (algebraMap E (Ad E)) * (s⁻¹ : GA E k).val := by
    calc (t⁻¹ : GA E n).val * M.map (algebraMap E (Ad E))
        = (t⁻¹ : GA E n).val * (M.map (algebraMap E (Ad E)) * (s.val * (s⁻¹ : GA E k).val)) := by
          rw [Units.mul_inv, Matrix.mul_one]
      _ = (t⁻¹ : GA E n).val * (t.val * M.map (algebraMap E (Ad E))) * (s⁻¹ : GA E k).val := by
          rw [h, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = M.map (algebraMap E (Ad E)) * (s⁻¹ : GA E k).val := by
          rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  unfold frame
  rw [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_assoc, h', Matrix.mul_assoc]
end GlobalTheory.CompanionTheory.DegAdelicProof
