-- Prove2me | solution 1 for GlobalTheory.TwLat.ClSurj.invT_invT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:59:58.788225+00:00
-- url     : https://prove2.me/submissions/2072a907-3f23-417a-8b52-41e1007e2532

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_cb.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharpolyMulLeftGeneratorEqMapSymmStatement
import Definitions.hex_60.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FullLatticeSandwichBetweenIntegralElements
import Definitions.hex_01.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjOfCharpolyEqOfCharpolySeparableStatement
import Definitions.hex_fd.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraceFormOfUnitaryGeneratorInvariantFormStatement
import Definitions.hex_18.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormGramAsymmetryForcesBetaRelationStatement
import Definitions.hex_a1.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwistedConjDeltaOfUnitModNorms
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TwLat GlobalTheory.TwLat.ClSurj
variable {R : Type} [CommRing R] {n : ℕ}
namespace GlobalTheory.TwLat.ClSurj
theorem _root_.solution (g : GL (Fin n) R) : invT n R (invT n R g) = g := by
  apply Units.ext
  show (((invT n R g)⁻¹ : GL (Fin n) R).val)ᵀ = g.val
  rw [← map_inv]
  show (((g⁻¹)⁻¹ : GL (Fin n) R).val)ᵀᵀ = g.val
  rw [inv_inv, transpose_transpose]
end GlobalTheory.TwLat.ClSurj
