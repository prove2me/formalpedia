-- Prove2me | solution 1 for GlobalTheory.LeviCut.phiL_psiL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:21:03.403807+00:00
-- url     : https://prove2.me/submissions/43d4c52e-7843-44a6-8c89-68672f12e96f

import Mathlib
import Definitions.hex_c9.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaSchur
import Definitions.hex_c3.hex_5a.Def_Formalism_GradedWeylDivisibility_DualWeylDominanceOf
import Definitions.hex_aa.hex_9f.Def_Formalism_GradedWeylDivisibility_FinalC
import Definitions.hex_fb.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylRestrictionLatticeTensorOfSubstitutionSt
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply



set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.LeviCut
namespace GlobalTheory.LeviCut
theorem _root_.solution (p q : ℕ) (f : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ) :
    phiL p q (aeval (psiL p q) (map (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ) f)) = resT ℤ p q f := by
  have : (phiL p q).comp ((aeval (psiL p q)).toRingHom.comp (map (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ))) = (resT ℤ p q).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro r
      exact RingHom.congr_fun (RingHom.ext_int (((phiL p q).comp ((aeval (psiL p q)).toRingHom.comp (map (C : ℤ →+* MvPolynomial (Fin q × Fin q) ℤ)))).comp C) ((resT ℤ p q).toRingHom.comp C)) r
    rintro ⟨i, j⟩
    induction i using Fin.addCases <;> induction j using Fin.addCases <;>
        (simp [phiL, psiL, resT, resVarT])
  exact DFunLike.congr_fun this f
end GlobalTheory.LeviCut
