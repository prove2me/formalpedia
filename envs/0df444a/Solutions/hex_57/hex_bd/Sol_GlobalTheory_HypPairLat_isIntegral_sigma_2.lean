-- Prove2me | solution 2 for GlobalTheory.HypPairLat.isIntegral_sigma
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:18:16.419479+00:00
-- url     : https://prove2.me/submissions/01fcbcde-8a54-4a4c-9730-eefec95a8356

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_42.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddConjEqOneOfFormallyUnramified
import Definitions.hex_f1.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionHermitianLinearFormFgModuleStatement
import Definitions.hex_97.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsotropicDualPartnerSelfDualHermitianLattiStatement
import Definitions.hex_b9.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualHermitianLatticeExistsNonzeroPairingStatement
import Definitions.hex_a1.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitEmbeddingIntegralAndMaximalIdealStatement
import Definitions.hex_76.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleFractionalIdealIntegralAvoidMaximalsStatement
import Definitions.hex_7b.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHyperbolicPairSelfDualLatticeIsotropic
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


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
namespace GlobalTheory.HypPairLat
theorem _root_.solution {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E →ₐ[F] E) {e : E}
    (h : IsIntegral ℤ e) : IsIntegral ℤ (σ e) :=
  h.map (σ.toRingHom.toIntAlgHom)
end GlobalTheory.HypPairLat
