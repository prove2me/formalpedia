-- Prove2me | solution 1 for Formalism.L2.Th1.GD.SepPairs_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:33:01.204386+00:00
-- url     : https://prove2.me/submissions/4247897b-68d9-46bb-b9bd-e7df86d58509

import Definitions.hex_fa.hex_e9.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_StatementE
import Definitions.hex_68.hex_14.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussianEigenFrames_GramFrameComposition_AgreeOnAdjoin
import Theorems.hex_d8.hex_d0.Thm_Formalism_L2_Th1_GD_CharacterSeparation_sqrt_norm_p_lt
import Theorems.hex_99.hex_b0.Thm_Formalism_L2_Th1_GD_CharacterSeparation_agree_on_adjoin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.GD
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open CharacterSeparation
namespace Formalism.L2.Th1.GD
theorem _root_.solution (hE : EmbSep) (hI : InertiaRam) : SepPairs := by
  intro p _ hp E _ _ _ c s δ hδ hc hs hcc hss hsc H emb hinj hemb hpart hKur τ ρ hρ
  obtain ⟨hn, hin, hun⟩ := hI p hp E s δ (emb τ) hδ hs hss (hKur τ)
  have hδint : IsIntegral ℤ δ := by
    refine ⟨Polynomial.X ^ 2 + Polynomial.C (p : ℤ), ?_, ?_⟩
    · exact Polynomial.monic_X_pow_add_C _ (by norm_num)
    · simp [hδ]
  let K : IntermediateField ℚ E := IntermediateField.adjoin ℚ ({δ} : Set E)
  have hδK : δ ∈ K := IntermediateField.mem_adjoin_simple_self ℚ δ
  have hδK' : IsIntegral ℤ (⟨δ, hδK⟩ : K) := by
    rw [← isIntegral_algebraMap_iff (B := E) (algebraMap K E).injective]
    exact hδint
  let π : 𝓞 K := ⟨⟨δ, hδK⟩, hδK'⟩
  have hπ : algebraMap K E (π : K) = δ := rfl
  obtain ⟨y, hy⟩ := hE p K E (emb τ) ((emb ρ).comp (c : E →+* E)) ((emb τ).comp (s : E →+* E))
    ⟨π, by rw [hπ, hn]; exact sqrt_norm_p_lt p, by rw [hπ]; exact hun⟩
    (fun x => agree_on_adjoin _ _ δ (by
      simp only [RingHom.comp_apply, RingHom.coe_coe, hc, hs, map_neg, hemb ρ τ]) _ x.2)
    (fun y => lt_of_le_of_lt (hin y) (sqrt_norm_p_lt p))
    (by
      intro heq
      apply hρ
      have h1 : ∀ z, emb ρ z = emb τ (s (c z)) := by
        intro z
        have := RingHom.congr_fun heq (c z)
        simpa only [RingHom.comp_apply, RingHom.coe_coe, hcc] using this
      obtain ⟨b, t⟩ := τ
      apply hinj
      ext z
      cases b with
      | false => exact (h1 z).trans (hpart t z).symm
      | true =>
        show emb ρ z = emb (false, t) z
        rw [h1 z, hpart t (s (c z)), hsc (s (c z)), hss, hcc])
  exact ⟨y, hy⟩
end Formalism.L2.Th1.GD
