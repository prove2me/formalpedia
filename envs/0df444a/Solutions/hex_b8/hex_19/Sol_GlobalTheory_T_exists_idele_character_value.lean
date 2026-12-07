-- Prove2me | solution 1 for GlobalTheory.T.exists_idele_character_value
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:28:43.915425+00:00
-- url     : https://prove2.me/submissions/4c8a1367-a183-4afc-8994-7a09386faf3e

import Mathlib
import Definitions.hex_14.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleCharacterValue
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_47.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdeleCharacterValueStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_30.hex_24.Thm_GlobalTheory_IdeleAtPlace_exists_idele_char_eq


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (emb : ∀ w : InfinitePlace F, EmbOver E w) (w₀ : InfinitePlace F) (ξ : E), ξ ≠ 0 → ∃ t : (AE F E)ˣ, ∀ (χ : Chr F E) (m : InfinitePlace F → ℤ), HasExp emb χ m → (χ t : ℂ) = ((emb w₀).1 ξ / (‖(emb w₀).1 ξ‖ : ℂ)) ^ m w₀ := by
  first | exact @GlobalTheory.IdeleAtPlace.exists_idele_char_eq | exact GlobalTheory.IdeleAtPlace.exists_idele_char_eq | (intros; apply GlobalTheory.IdeleAtPlace.exists_idele_char_eq <;> assumption)
end _root_.GlobalTheory.T
