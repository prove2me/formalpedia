-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Tf.Loc.stableLattice_unitIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:33:05.313593+00:00
-- url     : https://prove2.me/submissions/cfe8f4ca-0df6-4bf5-b7a0-d00d0c3fb797

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_54.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeSecondProperty
import Theorems.hex_08.hex_5e.Thm_GlobalTheory_CompanionTheory_Tf_Loc_isUnitIntegral_of_conj_mem_unitGL
import Theorems.hex_dc.hex_e8.Thm_GlobalTheory_CompanionTheory_Tf_Loc_normGL_mem_unitGL
import Theorems.hex_1d.hex_16.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_one
import Theorems.hex_10.hex_e7.Thm_PositivityTheory_Rg_Tf_Loc_sigmaGL_pow
import Theorems.hex_67.hex_3d.Thm_PositivityTheory_Rg_Tf_Loc_twNorm_twConj_of_pow_eq_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Tf GlobalTheory.CompanionTheory.Tf.Loc
namespace GlobalTheory.CompanionTheory.Tf.Loc
theorem _root_.solution : D0a → L2 := by
  intro hD
  refine ⟨?_, ?_⟩
  · rintro F _ _ _ _ n γ ⟨g, hg⟩
    exact isUnitIntegral_of_conj_mem_unitGL γ g hg
  · intro k E _ _ _ _ _ _ _ _ _ _ _ _ hun σ hgen n δ g hmem
    have hστ := (hD k E hun σ hgen).2.2.2.1
    have hℓ : σ ^ Module.finrank k E = 1 := by
      rw [← IsGalois.card_aut_eq_finrank]; exact pow_card_eq_one'
    have hθ : (sigmaGL σ : Monoid.End (GL (Fin n) E)) ^ Module.finrank k E = 1 := by
      rw [← sigmaGL_pow, hℓ, sigmaGL_one]
    have h := normGL_mem_unitGL σ (hστ · n ·) hmem
    rw [normGL, twNorm_twConj_of_pow_eq_one _ hθ] at h
    exact h
end GlobalTheory.CompanionTheory.Tf.Loc
