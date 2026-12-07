-- Prove2me | solution 1 for GlobalTheory.SplitPairNondegF.detect_conj_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:07:45.165523+00:00
-- url     : https://prove2.me/submissions/8c99f760-fc2a-4ee2-b63b-81fa65df4e69

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_de.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceMul
import Definitions.hex_59.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigmaSigmaOfCm
import Theorems.hex_3e.hex_eb.Thm_GlobalTheory_SplitPairNondegF_exists_detect
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitPairNondegF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}
namespace GlobalTheory.SplitPairNondegF
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), (∀ x, σ (σ x) = x) → ∀ (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (nS nT : ℕ)
    (JS : Matrix (Fin nS) (Fin nS) E) (JT : Matrix (Fin nT) (Fin nT) E),
      IsHermND σ JS → IsHermND σ JT → ∀ ξ₀ : E, ξ₀ ≠ 0 → σ ξ₀ = -ξ₀ → ∀ e, IsSplitIdemF σ e →
      ∀ y : WOF F E nS nT, (∀ i j, cAF σ e * y i j = y i j) → y ≠ 0 →
        ∃ g : WOF F E nS nT, (∀ i j, e * g i j = g i j) ∧
          ψ (symplOHF σ JS JT ξ₀ g y - symplOHF σ JS JT ξ₀ y g) ≠ 1 := by
  intro F E _ _ _ _ _ σ hσ ψ hψ nS nT JS JT hS hT ξ₀ hξ0 hξ e he y hyY hy
  exact exists_detect hσ hψ hS hT hξ0 hξ he hyY hy
end GlobalTheory.SplitPairNondegF
