-- Prove2me | solution 1 for GlobalTheory.DualWeyl.form_rhoU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T13:56:45.958349+00:00
-- url     : https://prove2.me/submissions/69eb6419-dee3-422d-a4d8-a8ae5214b1ea

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Theorems.hex_eb.hex_de.Thm_GlobalTheory_DualWeyl_form_rowAct
import Theorems.hex_43.hex_6a.Thm_GlobalTheory_DualWeyl_transpose_mem_unitaryGroup

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain MeasureTheory
open Formalism.GradedWeylDivisibility (dualWeyl rowAct initMinor lpMinor hw shapeDeg colW initW nuNext ssIdx)
open scoped Matrix ComplexConjugate InnerProductSpace
noncomputable section
open GlobalTheory GlobalTheory.DualWeyl
variable {N : ℕ}
variable {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl
theorem _root_.solution (u : UN N) (f f' : nabla la ℂ) :
    form la (rhoU la u f : Pol N ℂ) (rhoU la u f' : Pol N ℂ) = form la f f' :=
  form_rowAct ⟨u.1ᵀ, transpose_mem_unitaryGroup u.2⟩ _ _
end GlobalTheory.DualWeyl
