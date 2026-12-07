-- Prove2me | solution 1 for GlobalTheory.TwLat.ClSurj.mul_inv_mul_cancel_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:00:05.949288+00:00
-- url     : https://prove2.me/submissions/d71b82eb-f5b9-4fab-94ad-34a18487868a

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
theorem _root_.solution {G : Type} [Group G] (a b P : G) (hP : ∀ g : G, g * (P * P) = (P * P) * g) :
    (a * P * b * P⁻¹)⁻¹ * (a * P) * (b * P * a * P⁻¹) = a * P := by
  have h : (a * P * b * P⁻¹)⁻¹ * (a * P) * (b * P * a * P⁻¹) = (P * P) * a * P⁻¹ := by group
  rw [h, ← hP a]
  group
end GlobalTheory.TwLat.ClSurj
