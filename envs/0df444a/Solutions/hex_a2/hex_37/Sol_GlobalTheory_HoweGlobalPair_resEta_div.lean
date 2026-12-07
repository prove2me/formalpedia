-- Prove2me | solution 1 for GlobalTheory.HoweGlobalPair.resEta_div
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:02:27.450755+00:00
-- url     : https://prove2.me/submissions/e5ca102d-fc8d-42dc-9ecc-9c82e4b48dd1

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_55.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsThetaSubGAlgDOne
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_f3.hex_6b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityUnitary_04890ad4cb16f96d
import Definitions.hex_27.hex_c3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HoweDualityReal_e92bbcc59ed05d18
import Definitions.hex_95.hex_45.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__HypothesesAbsDet_6833bb21ab80e2a5
import Definitions.hex_ee.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AlgAtLeAlgD
import Definitions.hex_3a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RelInfAlt
import Definitions.hex_ee.hex_31.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TensorEqTopOrLeKerFiniteLengthModulesStatement
import Definitions.hex_58.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsLinearTensorPolyVacuumPureTensorsStatement
import Definitions.hex_9e.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberLieAlgebraPreservesPolynomialFockStatement
import Definitions.hex_e0.hex_84.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FirstMemberMaximalCompactPreservesPolynomialFockStatement
import Definitions.hex_d8.hex_11.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsOrbitKernelStatement
import Definitions.hex_8f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HoweDualityRealPlacesPolynomialVectorsSmallPairStatement
import Definitions.hex_9b.hex_01.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryDualPairGlobalToLocalTensorTransferStatement
import Definitions.hex_f9.hex_61.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatchedMapsGaussianKernel
import Theorems.hex_c1.hex_32.Thm_GlobalTheory_IsGenerated_pow_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped TensorProduct
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.HoweGlobalPair
namespace GlobalTheory.HoweGlobalPair
theorem _root_.solution {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {K : Subgroup Rˣ}
    {χ χ' : Aˣ →* Circle} {n m k : ℕ} (h : ResEtaPow K χ n) (h' : ResEtaPow K χ' m) (hk : k = n + m) :
    ResEtaPow K (χ / χ') k := by
  subst hk
  intro x
  rw [MonoidHom.div_apply, Circle.coe_div, h x, h' x]
  split_ifs
  · exact div_one 1
  · rw [pow_add, div_eq_mul_inv, ← inv_pow, inv_neg, inv_one]
end GlobalTheory.HoweGlobalPair
