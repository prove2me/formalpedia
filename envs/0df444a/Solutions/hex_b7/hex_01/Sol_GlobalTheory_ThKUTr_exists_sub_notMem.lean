-- Prove2me | solution 1 for GlobalTheory.ThKUTr.exists_sub_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:32:57.204434+00:00
-- url     : https://prove2.me/submissions/11edcc5b-b407-48e3-a274-84a4752ea70e

import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmData
import Theorems.hex_0b.hex_c8.Thm_GlobalTheory_ThKUTr_intRestr_coe
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ThKUTr
namespace GlobalTheory.ThKUTr
theorem _root_.solution {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] (σ : E →ₐ[F] E) (hne : ¬ ∀ x, σ x = x) (hU : Algebra.Unramified (𝓞 F) (𝓞 E))
    (P : Ideal (𝓞 E)) (hP : P ≠ ⊤) : ∃ θ : 𝓞 E, θ - intRestr σ θ ∉ P := by
  by_contra hc
  push Not at hc
  have hF : Algebra.FormallyUnramified (𝓞 F) (𝓞 E) := hU.formallyUnramified
  have he : AlgHom.id (𝓞 F) (𝓞 E) = intRestr σ :=
    Algebra.FormallyUnramified.ext_of_iInf P (Ideal.iInf_pow_eq_bot_of_isDomain P hP)
      fun x => Ideal.Quotient.eq.2 (hc x)
  have h1 : ∀ y : 𝓞 E, σ (algebraMap (𝓞 E) E y) = algebraMap (𝓞 E) E y := fun y => by
    rw [← intRestr_coe, ← he]; rfl
  apply hne
  intro x
  obtain ⟨a, b, _, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) x
  rw [map_div₀, h1, h1]
end GlobalTheory.ThKUTr
