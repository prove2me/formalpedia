-- Prove2me | solution 1 for GlobalTheory.T.doubling_integral_unfolding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T05:47:12.984738+00:00
-- url     : https://prove2.me/submissions/b67db976-c1b9-4557-8fdd-b213540c7865

import Mathlib
import Definitions.hex_13.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralUnfolding
import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_4b.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingIntegralUnfoldingStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_74.hex_b2.Thm_GlobalTheory_ThK_Bot_Euler_zeta_euler
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E) (om : Rep σ X W) (r s' r₁ s₁ : ℕ),
    IsPair B M χX χW om r s' r₁ s₁ → min r s' = 0 → min r₁ s₁ = 0 → 1 ≤ n → n < d → Even d →
    ∀ (X₂ : Spc F E (n + n)) (i : UA σ X.J × UA σ X.J →* UA σ X₂.J) (K₂ : Subgroup (UA σ X₂.J)), IsDbl B X X₂ i K₂ →
    ∀ [MeasurableSpace (Fin n × Fin d → AF F)] [BorelSpace (Fin n × Fin d → AF F)] (m : Measure (Fin n × Fin d → AF F)), m.IsAddHaarMeasure →
    ∀ K : Subgroup (UA σ X.J), IsStab B K → ∀ f ∈ M.Pol B.ψ B.emb, ∀ φ : ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ, (∀ v, φ v ∈ SB _) → (∀ᶠ v in cofinite, φ v = M.vac v) → pure f φ ≠ 0 →
    ∀ (μ : Measure (⊤ : Subgroup (UA σ X.J))) (μi : Measure (UAtSub σ X (evI F))) (μv : ∀ v : Pl F, Measure (UAtSub σ X (evFin F v))),
      μ.IsHaarMeasure → μi.IsHaarMeasure → (∀ v, (μv v).IsHaarMeasure ∧ μv v {g | g.1 ∈ K} = 1) →
      ∃ (c : ℂ) (R : ℝ), c ≠ 0 ∧ ∀ s : ℂ, R < s.re → ∃ P : ℂ, HasProd (fun v : Pl F => zetaOn m om (pure f φ) i K₂ _ (μv v) s) P ∧
        zetaOn m om (pure f φ) i K₂ ⊤ μ s = c * zetaOn m om (pure f φ) i K₂ _ μi s * P := by
  first | exact @GlobalTheory.ThK.Bot.Euler.zeta_euler | exact GlobalTheory.ThK.Bot.Euler.zeta_euler | (intros; apply GlobalTheory.ThK.Bot.Euler.zeta_euler <;> assumption)
end _root_.GlobalTheory.T
