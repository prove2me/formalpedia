-- Prove2me | solution 2 for PositivityTheory.Rg.BcB.G3.ClsEqP.psi_rel
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:24:21.388648+00:00
-- url     : https://prove2.me/submissions/f49cbb11-ab72-4b00-9ad1-5c96379dd628

import Definitions.hex_cd.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_TensorCompl
import Definitions.hex_9e.hex_5f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsNorm
import Definitions.hex_98.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousInvolutiveLocalTransposeInverse
import Definitions.hex_9f.hex_75.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_FactorFields_PClsEq
import Theorems.hex_2d.hex_62.Thm_CompanionTheory_Rg_BcB_G3_ClsEqP_psi_rel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.G3
open scoped Classical TensorProduct
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G3 PositivityTheory.Rg.BcB.G3.ClsEqP
variable {k : Type} [Field k] {n : ℕ} {B : Type} [CommRing B]
theorem _root_.solution {d : B} {ρ : B →+* Matrix (Fin n) (Fin n) k} {s : k} (hd : ρ d = (s ^ 2) • (1 : Matrix (Fin n) (Fin n) k)) :
    psi ρ s (X ^ 2 - C d) = 0 := by
  first
  | exact (CompanionTheory.Rg.BcB.G3.ClsEqP.psi_rel hd)
  | (intros; exact (CompanionTheory.Rg.BcB.G3.ClsEqP.psi_rel hd))
  | (apply CompanionTheory.Rg.BcB.G3.ClsEqP.psi_rel <;> first | assumption | infer_instance)
