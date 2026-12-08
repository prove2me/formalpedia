-- Prove2me | solution 1 for GlobalTheory.T.archimedean_unitary_approximation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T00:02:41.039288+00:00
-- url     : https://prove2.me/submissions/08bddf1b-3b57-4a06-9fba-6e081c1c78ce

import Mathlib
import Definitions.hex_1a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitaryApproximation
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_2f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConj
import Definitions.hex_f8.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DarbouxAdaptedPlaneEvaluation
import Definitions.hex_d8.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StabiliserEqCentraliserCartan
import Definitions.hex_14.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicColumnsRingIsoComplex
import Definitions.hex_20.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueArchimedeanMatrixAdeleExtensionOfCom
import Definitions.hex_e1.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfAtOfPiInf
import Definitions.hex_9a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAtEvIPiInfEq
import Definitions.hex_4c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanUnitaryApproximationStatement
import Theorems.hex_0d.hex_0a.Thm_GlobalTheory_ArchGlueMat_exists_unitary_glue
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (τ : ∀ w : InfinitePlace F, EmbOver E w) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (k k' : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ), IsCMExt F E σ → (∀ w, k w * k' w = 1) → (∀ w, (k w)ᵀ * J.map (τ w).1 * (k w).map star = J.map (τ w).1) → ∃ K : UA σ J, At (evI F) (mat K - 1) ∧ ∀ w, (mat K).map (piInf (τ w)) = k w := by
  first | exact @GlobalTheory.ArchGlueMat.exists_unitary_glue | exact GlobalTheory.ArchGlueMat.exists_unitary_glue | (intros; apply GlobalTheory.ArchGlueMat.exists_unitary_glue <;> assumption)
end _root_.GlobalTheory.T
