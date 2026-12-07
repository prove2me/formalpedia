-- Prove2me | solution 1 for GlobalTheory.T.bounded_norm_compact_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T09:33:24.977002+00:00
-- url     : https://prove2.me/submissions/db510507-b534-4565-bac5-4a54848293a0

import Mathlib
import Definitions.hex_15.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimage
import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_40.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedNormCompactPreimageStatement
import Theorems.hex_c4.hex_f9.Thm_GlobalTheory_AdeleBoundedCompact_exists_compact_of_bounded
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
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ → ∀ (τ : ∀ w : NumberField.InfinitePlace F, GlobalTheory.AdelicU.EmbOver E w) (C : Set (TensorProduct F (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af F) E)), IsCompact C → ∀ R : ℝ, ∃ K : Set (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E), IsCompact K ∧ ∀ z : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E, Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sndA F) (AlgHom.id F E) z ∈ C → (∀ w, ‖GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.piInf (τ w) z‖ ≤ R) → z ∈ K := by
  first | exact @GlobalTheory.AdeleBoundedCompact.exists_compact_of_bounded | exact GlobalTheory.AdeleBoundedCompact.exists_compact_of_bounded | (intros; apply GlobalTheory.AdeleBoundedCompact.exists_compact_of_bounded <;> assumption)
end _root_.GlobalTheory.T
