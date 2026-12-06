-- Prove2me | solution 1 for GlobalTheory.T.exists_open_subgroup_compact_inter_finite
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:09:07.699267+00:00
-- url     : https://prove2.me/submissions/d9e86ff3-6015-49ed-bf2a-74282640a10d

import Mathlib
import Definitions.hex_09.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupCompactInterFinite
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_6a.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupCompactInterFiniteStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_8d.hex_b8.Thm_GlobalTheory_ThetaCplV_exists_isOpen_isCompact_finU


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsCMExt F E σ → ∃ U : Subgroup (UA σ J), IsOpen (U : Set (UA σ J)) ∧ IsCompact ((U ⊓ finU σ J : Subgroup (UA σ J)) : Set (UA σ J)) := by
  first | exact @GlobalTheory.ThetaCplV.exists_isOpen_isCompact_finU | exact GlobalTheory.ThetaCplV.exists_isOpen_isCompact_finU | (intros; apply GlobalTheory.ThetaCplV.exists_isOpen_isCompact_finU <;> assumption)
end _root_.GlobalTheory.T
