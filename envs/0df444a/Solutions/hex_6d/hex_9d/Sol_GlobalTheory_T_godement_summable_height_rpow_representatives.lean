-- Prove2me | solution 1 for GlobalTheory.T.godement_summable_height_rpow_representatives
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:22:49.443082+00:00
-- url     : https://prove2.me/submissions/00276f80-d742-4c41-b5f3-308f20fd45d3

import Mathlib
import Definitions.hex_16.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GodementSummableHeightRpowRepresentatives
import Definitions.hex_90.hex_0c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ScalesBy
import Definitions.hex_54.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GodementSummableHeightRpowRepresentativesStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_7c.hex_e9.Thm_GlobalTheory_ResidueEisenstein_summable_height_rpow_reps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.ResLine GlobalTheory.ResidueEisenstein
open GlobalTheory.Doubling (absE)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ) (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E) (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)) (h : GAd σ J → ℝ), DataJ σ J X Y L a h → ∀ T, IsRepsJ σ J X T → ∀ (g : GAd σ J) (e : ℝ), ((n : ℝ) - (r + 1)) < e → Summable fun t : T => h (t.1.1 * g) ^ e := by
  first | exact @GlobalTheory.ResidueEisenstein.summable_height_rpow_reps | exact GlobalTheory.ResidueEisenstein.summable_height_rpow_reps | (intros; apply GlobalTheory.ResidueEisenstein.summable_height_rpow_reps <;> assumption)
end _root_.GlobalTheory.T
