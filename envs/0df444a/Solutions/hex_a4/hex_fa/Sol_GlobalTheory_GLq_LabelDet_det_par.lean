-- Prove2me | solution 1 for GlobalTheory.GLq.LabelDet.det_par
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T07:19:43.213301+00:00
-- url     : https://prove2.me/submissions/a812c974-7fdc-40ff-a154-dc7063d8410f

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_a4.hex_47.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemRootsBarXSubC
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Theorems.hex_43.hex_9c.Thm_GlobalTheory_GLq_LabelDet_det_inPar
import Theorems.hex_b9.hex_55.Thm_GlobalTheory_GLq_LabelDet_det_toG

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.LabelDet
open GlobalTheory.GLq GlobalTheory.GLp Formalism.MainNotions.ArithmeticCylinders Formalism.CyclotomicNorms Polynomial
open scoped Classical ComplexOrder
variable {g : ℕ} [hg : Fact g.Prime]
open Polynomial
open scoped Classical ComplexOrder
variable {g : ℕ} [hg : Fact g.Prime]
namespace GlobalTheory.GLq.LabelDet
namespace _root_.GlobalTheory.GLq.LabelDet
theorem _root_.solution (a b : ℕ) (p : _root_.GlobalTheory.GLq.Gn g (a + b))
    (h : _root_.GlobalTheory.GLq.InPar a (p : _root_.GlobalTheory.GLq.Mt g (a + b))) :
    Matrix.GeneralLinearGroup.det p =
      Matrix.GeneralLinearGroup.det (_root_.GlobalTheory.GLq.toG (_root_.GlobalTheory.GLq.tl a
        (p : _root_.GlobalTheory.GLq.Mt g (a + b)))) *
      Matrix.GeneralLinearGroup.det (_root_.GlobalTheory.GLq.toG (_root_.GlobalTheory.GLq.br a b
        (p : _root_.GlobalTheory.GLq.Mt g (a + b)))) := by
  have hdet := _root_.GlobalTheory.GLq.LabelDet.det_inPar a b _ h
  have hp := (Matrix.GeneralLinearGroup.det p).ne_zero
  rw [Matrix.GeneralLinearGroup.val_det_apply] at hp
  rw [hdet] at hp
  obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hp
  apply Units.ext
  rw [Units.val_mul, _root_.GlobalTheory.GLq.LabelDet.det_toG _ h1, _root_.GlobalTheory.GLq.LabelDet.det_toG _ h2,
    Matrix.GeneralLinearGroup.val_det_apply, ← hdet]
end _root_.GlobalTheory.GLq.LabelDet
end GlobalTheory.GLq.LabelDet
