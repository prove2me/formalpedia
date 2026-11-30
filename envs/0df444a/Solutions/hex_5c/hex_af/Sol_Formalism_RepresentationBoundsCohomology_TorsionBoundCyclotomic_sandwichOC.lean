-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.sandwichOC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T07:21:30.651974+00:00
-- url     : https://prove2.me/submissions/15c4eba4-2ce8-4028-b6cb-6da76e4d08ac

import Definitions.hex_d8.hex_f3.Def_Formalism_WachLatticeTwists_HodgeTateChains_GammaIterateMatrixCongruence
import Definitions.hex_f4.hex_4e.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_FrobeniusPowerCongruenceHolds
import Definitions.hex_63.hex_71.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_UnitCongruenceGivesPerturbation
import Definitions.hex_a2.hex_52.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_MemSmulTopOf
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_d2.hex_d9.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_minimal_exponent_attained


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Matrix
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : StatSandwichOC := by
  intro ℓ hℓ AA OC _ _ ϑ x c r M0 h0 A A' hc hAA' hA'A
  have hle := (minimal_exponent_attained ℓ hℓ (M0 + h0)).1
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hle
  have hmap : ∀ B B' : Matrix (Fin r) (Fin r) AA,
      B * B' = (x ^ (M0 + h0)) • (1 : Matrix (Fin r) (Fin r) AA) →
      B.map ϑ * B'.map ϑ = ((ϑ x) ^ (M0 + h0)) • (1 : Matrix (Fin r) (Fin r) OC) := by
    intro B B' h
    rw [← Matrix.map_mul, h, Matrix.map_smul' ϑ _ _ (map_mul ϑ),
      Matrix.map_one ϑ (map_zero ϑ) (map_one ϑ), map_pow]
  have hs : ((ϑ x) ^ k * c) * (ϑ x) ^ (M0 + h0) = (ℓ : OC) := by
    rw [← hc, hk, pow_add]; ring
  refine ⟨((ϑ x) ^ k * c) • A'.map ϑ, ?_, ?_⟩
  · rw [Matrix.mul_smul, hmap A A' hAA', smul_smul, hs]
  · rw [Matrix.smul_mul, hmap A' A hA'A, smul_smul, hs]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
