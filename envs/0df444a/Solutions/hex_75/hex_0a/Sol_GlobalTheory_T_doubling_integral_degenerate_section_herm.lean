-- Prove2me | solution 1 for GlobalTheory.T.doubling_integral_degenerate_section_herm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-08T17:08:18.559226+00:00
-- url     : https://prove2.me/submissions/615fb485-7dd8-4c6c-8f63-c43bcd13c63c

import Mathlib
import Definitions.hex_84.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralDegenerateSectionHerm
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_57.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompReixMemAdm
import Definitions.hex_e0.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralDegenerateSectionHermStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a4.hex_de.Thm_GlobalTheory_ThK_Bot_UnfFirst_holValueAt_first
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re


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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot GlobalTheory.DblBox
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E), B.IsGood σ → ∀ (n r s' : ℕ) (X : Spc F E n), X.IsHerm σ B r s' → min r s' = 0 →
    ∀ (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B X X₂ i K₂ →
    ∀ (χ : Chr F E) (s₀ : ℂ) (σ₀ : ℝ), ∀ f ∈ degPSOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ χ s₀,
    (∀ s : ℂ, σ₀ < s.re →
      GlobalTheory.AutomorphicL2Unitary.LeftInv (siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype ⊓ ratU σ X₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ f s₀ s) ∧
      ∀ g, GlobalTheory.Eis.CosetConv (siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype) (ratU σ X₂.J) (flatOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ f s₀ s) g) →
    ∀ Ψ : UA σ X₂.J → ℂ, (∀ g, GlobalTheory.Cont.HolValueAt (fun s => GlobalTheory.Eis.cosetSum (siegelOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype) (ratU σ X₂.J)
      (flatOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ f s₀ s) g) s₀ (Ψ g)) →
    ∀ (μ : Measure (UA σ X.J)) (𝓕 : Set (UA σ X.J)), μ.IsHaarMeasure → IsFundamentalDomain (ratU σ X.J) 𝓕 μ →
      GlobalTheory.Cont.HolValueAt (fun s => ∫ g, flatOf finSumFinEquiv (UG (cA σ) (incM F X₂.J)).subtype (absE F E) K₂ f s₀ s (i (g, 1)) ∂μ) s₀
        (∫ g in 𝓕, Ψ (i (g, 1)) ∂μ) := by
  first | exact @GlobalTheory.ThK.Bot.UnfFirst.holValueAt_first | exact GlobalTheory.ThK.Bot.UnfFirst.holValueAt_first | (intros; apply GlobalTheory.ThK.Bot.UnfFirst.holValueAt_first <;> assumption)
end _root_.GlobalTheory.T
