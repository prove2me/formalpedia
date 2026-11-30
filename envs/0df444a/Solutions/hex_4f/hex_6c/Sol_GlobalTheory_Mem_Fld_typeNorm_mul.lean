-- Prove2me | solution 1 for GlobalTheory.Mem.Fld.typeNorm_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:11:54.284965+00:00
-- url     : https://prove2.me/submissions/08ea2e63-793b-4a5c-a58b-bd870aebdf20

import Mathlib
import Definitions.hex_9e.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_RootOfUnityEightQMemCoeffGaloisSubfield
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_93.hex_41.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CmCurveGoodOutsidePrimePremises_e87ddea43482082e
import Definitions.hex_a5.hex_a7.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_RootValueClassBasis
import Definitions.hex_cd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedCoefficientFieldInComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Host GlobalTheory.NT GlobalTheory.Published GlobalTheory.Mem.Chr
open scoped nonZeroDivisors IntermediateField
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Fld
open GlobalTheory.IndefiniteRowSideFullHecke.RootValueClassBasis (ClassBasis)
variable {R : Ranks} (H : Host R)
namespace GlobalTheory.Mem.Fld
theorem _root_.solution (p q : ℕ) (γ γ' : H.E) : typeNorm H p q (γ * γ') = typeNorm H p q γ * typeNorm H p q γ' := by
  rw [typeNorm, typeNorm, typeNorm, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun g _ => by rw [map_mul, map_mul, map_mul]; ring
end GlobalTheory.Mem.Fld
