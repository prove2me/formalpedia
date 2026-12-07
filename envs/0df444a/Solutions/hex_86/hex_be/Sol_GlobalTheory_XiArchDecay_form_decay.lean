-- Prove2me | solution 1 for GlobalTheory.XiArchDecay.form_decay
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:43.162399+00:00
-- url     : https://prove2.me/submissions/19198993-98a1-448f-bd56-ed0135e6d645

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigATripleMatchedFold
import Definitions.hex_7c.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdmittedFormEqAdelicThetaDistribution
import Definitions.hex_f7.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelsAdaptedPlaneEigenMap
import Theorems.hex_28.hex_9c.Thm_GlobalTheory_ConeTateDecay_value_decay
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_73.hex_27.Thm_GlobalTheory_Orb_IsGroupCoord_pi
import Theorems.hex_8d.hex_09.Thm_PI_VolStabS_IsAdmS_adm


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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XiArchDecay
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.XiArchDecay
theorem _root_.solution {κ ι : Type} [Fintype κ] [Fintype ι] (ψ : AddChar (AF F) ℂ) (hψ : IsStd ψ)
    (S U : ι → (κ → AF F) × (κ → AF F)) (hSU : ∀ i j, (S j).1 ⬝ᵥ (U i).2 - (U i).1 ⬝ᵥ (S j).2 = if i = j then 1 else 0)
    (l : ((κ → AF F) → ℂ) →ₗ[ℂ] ℂ) (hl : l ∈ (adeleClass F).adm κ)
    (hinv : ∀ i (a : AF F), ∀ Φ ∈ schA F κ, l (schr ψ (a • U i) Φ) = l Φ) (N : ℕ) :
    ∀ Φ ∈ schA F κ, ∃ C : ℝ, ∀ x : ι → AF F, (∀ i, (x i).2 = 0) →
      ‖l (schr ψ (∑ i, x i • S i) Φ)‖ * (1 + ‖fun i => evI F (x i)‖) ^ N ≤ C := by
  intro Φ hΦ
  obtain ⟨C, hC⟩ := GlobalTheory.ConeTateDecay.value_decay (κ₁ := Empty) ψ hψ S U hSU (LinearMap.pi fun _ => l)
    (fun g hg => by
      obtain ⟨T, hT⟩ := hl g hg
      refine ⟨T.smulRight (oneS F), fun f => funext fun y => ?_⟩
      change T f * 1 = l _
      rw [hT, mul_one])
    (fun i a Ψ hΨ => funext fun _ => hinv i a Ψ hΨ) (isCompact_singleton (x := 0)) 0 N Φ hΦ
  exact ⟨C, fun x hx => hC x (funext hx)⟩
end GlobalTheory.XiArchDecay
