-- Prove2me | solution 1 for GlobalTheory.DualWeyl.rho_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:40:56.393273+00:00
-- url     : https://prove2.me/submissions/b4fe79fc-ca73-45c4-96b8-e18b58de1f53

import Mathlib
import Definitions.hex_61.hex_5d.Def_Formalism_SatakeDualWeyl_DualWeylRepApply
import Definitions.hex_28.hex_b2.Def_Formalism_HarderNarasimhan_StatementPl
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_68.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeHasBasisAtEveryFinitePlace
import Definitions.hex_53.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPNabStdOfIsBasisAt
import Definitions.hex_45.hex_67.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IntegralConjInnerMulInnerOfIsEmptyEquiv
import Definitions.hex_5d.hex_55.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUnitaryMulTriangular
import Theorems.hex_5c.hex_70.Thm_GlobalTheory_DualWeyl_coe_rho
import Theorems.hex_59.hex_d5.Thm_GlobalTheory_NabStab_rowAct_smul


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
variable {R S : Type} [CommRing R] [CommRing S] {la : Fin N → ℕ}
namespace GlobalTheory.DualWeyl
theorem _root_.solution (t : R) (g : Matrix (Fin N) (Fin N) R) (f : nabla la R) :
    rho la R (t • g) f = t ^ size la • rho la R g f := by
  refine Subtype.ext ?_
  rw [coe_rho, Matrix.transpose_smul, GlobalTheory.NabStab.rowAct_smul t _ _ f.2.1]
  rfl
end GlobalTheory.DualWeyl
