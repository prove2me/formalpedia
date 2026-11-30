-- Prove2me | solution 1 for GlobalTheory.TamOne.locCount_eq_card_congRel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T19:13:46.568175+00:00
-- url     : https://prove2.me/submissions/118c865d-9582-49b5-ab6b-2e96cf21e305

import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_35.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCountEqCardCongruenceQuotient
import Theorems.hex_8f.hex_d2.Thm_GlobalTheory_TamOneGlob_proj_mem_stabOne
import Theorems.hex_6f.hex_98.Thm_GlobalTheory_TamOneGlob_emb_mem_stabSet
import Theorems.hex_2b.hex_b1.Thm_GlobalTheory_TamOneGlob_rel_iff
import Theorems.hex_b0.hex_a1.Thm_GlobalTheory_TamOneGlob_card_quot_eq_of_surj
import Theorems.hex_90.hex_83.Thm_GlobalTheory_TamOneGlob_congRel_equiv
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_4f.hex_f5.Thm_GlobalTheory_AdelicU_mem_levelOpen_iff_latHat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
noncomputable section
open GlobalTheory.TamOneGlob
namespace GlobalTheory.TamOne
theorem _root_.solution : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) (Λ : Submodule (𝓞 E) (Fin n → E)), Λ.FG → ∀ (v : HeightOneSpectrum (𝓞 F)) (k : ℕ), locCount σ J Λ v k = Nat.card (Quot (congRel σ J Λ v ((v.asIdeal ^ k).map (algebraMap (𝓞 F) (𝓞 E))))) := by
  intro F E _ _ _ _ _ σ n J Λ hΛ v k
  unfold locCount
  have hlev : ∀ a : stabSet σ J Λ, a.1.1 ∈ levelOpen σ J Λ := fun a =>
    (mem_levelOpen_iff_latHat σ J hΛ a.1.1).2 a.2
  refine card_quot_eq_of_surj _ _ (congRel_equiv σ J Λ v _)
    (fun a : stabSet σ J Λ => (⟨proj σ J v a.1.1, proj_mem_stabOne σ J hΛ v a⟩ : stabOne σ J Λ v))
    (fun x => ⟨⟨⟨emb σ J v x.1, emb_mem_SUAdelic σ J v x.1 x.2.1⟩, emb_mem_stabSet σ J hΛ v x.1 x.2⟩,
      Subtype.ext (proj_emb_self σ J v x.1)⟩)
    (fun a b => rel_iff σ J hΛ v k (hlev a) (hlev b))
end GlobalTheory.TamOne
