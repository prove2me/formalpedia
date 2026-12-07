-- Prove2me | solution 1 for GlobalTheory.T.unipotent_compact_fundamental_set
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:00:38.052208+00:00
-- url     : https://prove2.me/submissions/c4452392-a700-48af-8510-75630fd2633c

import Mathlib
import Definitions.hex_52.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCompactFundamentalSet
import Mathlib
import Definitions.hex_11.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiffsZeroOfLev
import Definitions.hex_94.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentCompactFundamentalSetStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f5.hex_da.Thm_GlobalTheory_ThK_UnipCocompact_exists_compact_rat_mul_mem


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
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (a a' : ℕ)
    (G : Geo σ a a') (X : Chars F E) (om : Rep σ G.V G.W) (om' : Rep σ G.V' G.W), IsTriple B G X om om' →
    ∀ (d₁ : ℕ) (W₁ : Spc F E d₁) (H' : Plane E (a + a') d₁) (i₀ i₁ : ℕ), H'.IsAdapted σ B G.W W₁ i₀ i₁ →
    ∃ K : Set (unip σ G.W H'), IsCompact K ∧ ∀ u : unip σ G.W H', ∃ γ ∈ (ratU σ G.W.J).subgroupOf (unip σ G.W H'), γ * u ∈ K := by
  first | exact @GlobalTheory.ThK.UnipCocompact.exists_compact_rat_mul_mem | exact GlobalTheory.ThK.UnipCocompact.exists_compact_rat_mul_mem | (intros; apply GlobalTheory.ThK.UnipCocompact.exists_compact_rat_mul_mem <;> assumption)
end _root_.GlobalTheory.T
