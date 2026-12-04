-- Prove2me | solution 1 for GlobalTheory.HypPairLat.isIntegral_sigma
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:13:49.771691+00:00
-- url     : https://prove2.me/submissions/265d9ee3-8b08-453a-87f0-8d1231a0988e

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_f1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionHermitianLinearFormFgModuleStatement
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicDualPartnerSelfDualHermitianLattiStatement
import Definitions.hex_b9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualHermitianLatticeExistsNonzeroPairingStatement
import Definitions.hex_a1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitEmbeddingIntegralAndMaximalIdealStatement
import Definitions.hex_76.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleFractionalIdealIntegralAvoidMaximalsStatement
import Definitions.hex_7b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU
open GlobalTheory GlobalTheory.HypPairLat
theorem solution {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {e : E}
    (h : IsIntegral ℤ e) : IsIntegral ℤ (σ e) := by
  exact h.map (σ.toRingHom.toIntAlgHom)
