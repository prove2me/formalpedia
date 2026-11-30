-- Prove2me | solution 1 for Formalism.L2.NC.Xv_read
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T01:20:41.686635+00:00
-- url     : https://prove2.me/submissions/148dd4ae-611c-45e5-8b49-00c96af867fd

import Definitions.hex_e7.hex_0e.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_ChiDefs
import Definitions.hex_2c.hex_5b.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_RingSpecSidedEmbeddingFixedField
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain
open Formalism Formalism.L2 Formalism.L2.NC
namespace Formalism.L2.NC
theorem _root_.solution {D : D7} {K : NChiData D} (T : NormalizedCharacterCompatibility D K) (s : D.ntw.Tw) (lam : D.ntw.abelian₂ s) :
    ∃ B : Finset (HeightOneSpectrum (𝓞 D.host.E)), ∀ P ∉ B, ∃ α : ℂ, (K.lamH s lam).At P α ∧ ∃ x : ↥D.LL0,
      complexEmbeddingRestrictedToSubfield D x = α⁻¹ ∧
      ∀ σ : G D.host.E D.nd.Om, IsFrob (F := D.host.E) (D.nd.plOm.1 P) (normV P) σ →
        algebraMap (D.ntw.O s) (FractionRing (D.ntw.O s)) (D.ntw.Xv s lam P) = K.embO s (D.ntw.sideL s lam) x := by
  classical
  obtain ⟨B, hB⟩ := T.lamG s lam
  refine ⟨B ∪ D.ntw.S0 s, fun P hP => ?_⟩
  obtain ⟨α, hα, x, hx, hσ⟩ := hB P (fun h => hP (Finset.mem_union_left _ h))
  refine ⟨α, hα, x, by rw [hx, zpow_zero, mul_one], fun σ hσ' => ?_⟩
  rw [D.ntw.Xv_def s lam P (fun h => hP (Finset.mem_union_right _ h)) σ hσ']
  exact hσ σ hσ'
end Formalism.L2.NC
