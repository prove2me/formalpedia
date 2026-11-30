-- Prove2me | solution 1 for Formalism.MainNotions.StandardLatticesGL3.normConj_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T16:46:10.580854+00:00
-- url     : https://prove2.me/submissions/d40dea2f-0618-4786-b6c5-8ef450cac3a1

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_0f.hex_1e.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLatticesGL3
import Theorems.hex_12.hex_52.Thm_Formalism_MainNotions_StandardLatticesGL3_admissible_self_dual_even

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.StandardLatticesGL3
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions.TaylorLogMetric
open scoped Pointwise
namespace Formalism.MainNotions.StandardLatticesGL3
theorem _root_.solution (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (e : FamE D) (hc : Crv D cc δ)
    (h0 : t0Ex D) (hn : useNorm D) (ht : natTie D cc δ e) :
    ∀ N N' L₁ L₁' L₂ L₂', admitted D N N' L₁ L₁' → admitted D N N' L₂ L₂' →
    ∀ (M : IntermediateField ℚ ℂ) [FiniteDimensional ℚ M], DataIn D (tor0 D cc δ) M →
      CoefIn D (e N N' L₁ L₁') M → CoefIn D (e N N' L₂ L₂') M → ∀ ρ : M →ₐ[ℚ] ℂ,
        normSq D (torConj D (tor0 D cc δ) M ρ) (La D (torConj D (tor0 D cc δ) M ρ) L₁ L₁')
            (fnConj D M ρ (e N N' L₁ L₁')) =
          normSq D (torConj D (tor0 D cc δ) M ρ) (La D (torConj D (tor0 D cc δ) M ρ) L₂ L₂')
            (fnConj D M ρ (e N N' L₂ L₂')) := by
  intro N N' L₁ L₁' L₂ L₂' h1 h2 M _ hM hc1 hc2 ρ
  obtain ⟨hL₁, hL₁', hE⟩ := admissible_self_dual_even h1
  obtain ⟨hL₂, hL₂', -⟩ := admissible_self_dual_even h2
  obtain ⟨⟨t0, ht0⟩, hconj⟩ := h0 cc δ hc
  obtain ⟨t0', ht0'⟩ := hconj M ρ hM.2.1 hM.2.2
  rw [(hn cc δ hc t0 ht0 N N' L₁ L₁' hL₁ hL₁' hE _ (ht t0 ht0 N N' L₁ L₁' h1) M ρ hM hc1 t0' ht0').1,
    (hn cc δ hc t0 ht0 N N' L₂ L₂' hL₂ hL₂' hE _ (ht t0 ht0 N N' L₂ L₂' h2) M ρ hM hc2 t0' ht0').1]
end Formalism.MainNotions.StandardLatticesGL3
