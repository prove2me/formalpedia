-- Prove2me | solution 1 for Spinor.HyperbolicPresentation.exists_quadratic_eq_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T06:30:24.022132+00:00
-- url     : https://prove2.me/submissions/2668f90a-122f-483c-ba7d-ba0557de23a8

import Definitions.hex_f6.hex_06.Def_Spinor_Chiral
import Definitions.hex_c6.hex_15.Def_Spinor_HyperbolicAction
import Definitions.hex_ee.hex_dc.Def_Spinor_OrthogonalAction
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Definitions.hex_e1.hex_4c.Def_Spinor_Presentation
import Theorems.hex_36.hex_6a.Thm_QuadraticForm_isTotallyIsotropic_bot
import Theorems.hex_1b.hex_84.Thm_Spinor_coe_basisTransvectionSpinOfDistinctAux
import Theorems.hex_88.hex_52.Thm_Spinor_evenSplitSpin_smul_def
import Theorems.hex_14.hex_dc.Thm_Spinor_hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
import Theorems.hex_40.hex_d9.Thm_Spinor_oddSplitSpin_smul_def
import Theorems.hex_d4.hex_d5.Thm_Spinor_spinRepresentation_apply
import Theorems.hex_20.hex_1e.Thm_Spinor_spinRepresentation_eq_one_iff
attribute [local simp] QuadraticForm.isTotallyIsotropic_bot
attribute [local simp] Spinor.coe_basisTransvectionSpinOfDistinctAux
attribute [local simp] Spinor.evenSplitSpin_smul_def
attribute [local simp] Spinor.hyperbolicIsotropicSubmodule_splitIsometryEquivOfIsCompl
attribute [local simp] Spinor.oddSplitSpin_smul_def
attribute [local simp] Spinor.spinRepresentation_apply
attribute [local simp] Spinor.spinRepresentation_eq_one_iff



set_option autoImplicit false
open Spinor
universe uK uV
variable {K : Type uK} [Field K]
variable {V : Type uV} [AddCommGroup V] [Module K V]
open Spinor.HyperbolicPresentation
variable {Q : QuadraticForm K V}
variable [Invertible (2 : K)]
omit [Invertible (2 : K)]
namespace Spinor.HyperbolicPresentation
theorem _root_.solution [FiniteDimensional K V]
    (P : HyperbolicPresentation Q) (hW : 0 < Module.finrank K P.W) :
    ∃ v : V, Q v = -1 := by
  haveI : Nontrivial P.W := Module.nontrivial_of_finrank_pos hW
  obtain ⟨w, hw⟩ := exists_ne (0 : P.W)
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one K hw
  refine ⟨P.iso.symm (-f, w), ?_⟩
  calc
    Q (P.iso.symm (-f, w)) = QuadraticForm.dualProd K P.W (-f, w) := P.iso.symm.map_app (-f, w)
    _ = (-1 : K) := by
      simp [QuadraticForm.dualProd, hf]
end Spinor.HyperbolicPresentation
