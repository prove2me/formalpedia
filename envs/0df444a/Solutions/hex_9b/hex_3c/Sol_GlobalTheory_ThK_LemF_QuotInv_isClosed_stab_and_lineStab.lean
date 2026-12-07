-- Prove2me | solution 1 for GlobalTheory.ThK.LemF.QuotInv.isClosed_stab_and_lineStab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:26:43.492365+00:00
-- url     : https://prove2.me/submissions/ca46b50c-7f91-4a39-a49b-ad0e2d3e57db

import Mathlib
import Definitions.hex_c7.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeEvFun
import Definitions.hex_17.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsPowApply
import Definitions.hex_f7.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingLocalMeasurable
import Theorems.hex_09.hex_49.Thm_GlobalTheory_ThK_LemF_QuotInv_isClosed_stabAt_vec
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_ThK_LemF_QuotInv_isClosed_stabAt_mul_levi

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open GlobalTheory.ThK.LemF.QuotInv
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.LemF GlobalTheory.ThK.LemF.QuotInv
namespace GlobalTheory.ThK.LemF.QuotInv
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ)
    (G : Geo σ (b + 2) a') (G₁ : Geo σ b a') (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' → ∀ (v : Pl F),
    ∀ m₀ : idelesAt E (evFin F v) →* UAtSub σ G.V (evFin F v), (∀ t, IsLevi H t.1 (1 : UA σ G₁.V.J) (m₀ t).1) →
      IsClosed (stabAt σ G.V (evFin F v) H.x : Set (UAtSub σ G.V (evFin F v))) ∧
      IsClosed {x : UAtSub σ G.V (evFin F v) | ∃ q ∈ stabAt σ G.V (evFin F v) H.x, ∃ t, x = q * m₀ t} := by
  intro F E _ _ _ _ _ σ B b a' G G₁ H H' _ X om om' om₁ om₁' _ _ v m₀ hL
  exact ⟨isClosed_stabAt_vec G.V (evFin F v) H.x,
    isClosed_stabAt_mul_levi G.V (evFin F v) H.x m₀ fun t => (hL t).1⟩
end GlobalTheory.ThK.LemF.QuotInv
