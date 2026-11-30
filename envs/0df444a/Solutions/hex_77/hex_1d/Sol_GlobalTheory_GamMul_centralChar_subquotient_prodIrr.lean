-- Prove2me | solution 1 for GlobalTheory.GamMul.centralChar_subquotient_prodIrr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T06:58:12.314567+00:00
-- url     : https://prove2.me/submissions/ea82ad4d-2c9a-41c3-9e23-22382bbbd0d2

import Mathlib
import Definitions.hex_bd.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCuspSpaceBot
import Definitions.hex_4e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CentralCharacterEqProdSupercuspidalSupport
import Definitions.hex_21.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentralCharacterSubquotientProductIrreducibles
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_9b.Thm_GlobalTheory_CentralSupport_hasCentralChar_multiProd_prod
import Theorems.hex_d6.hex_dd.Thm_GlobalTheory_LocGL_exists_smooth_hasCentralChar
import Theorems.hex_23.hex_3a.Thm_GlobalTheory_SmGL_Model_nontrivial_of_isIrreducible
import Theorems.hex_67.hex_74.Thm_GlobalTheory_SmGL_Model_scalar_of_isSubquotient


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix MeasureTheory
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GlobalTheory.GamMul DiscreteGroups.sglob.LConv
open GlobalTheory GlobalTheory.GamMul
namespace GlobalTheory.GamMul
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], (∀ x : IrrGL k, ∃ ω : kˣ →* ℂˣ, HasCentralChar x.rep ω) ∧ ∀ (t m : ℕ) (x : Fin t → IrrGL k) (hd : ∑ a, (x a).1 = m) (ω : Fin t → kˣ →* ℂˣ), (∀ a, HasCentralChar (x a).rep (ω a)) → ∀ (τ : IrrRep (GL (Fin m) k)) (ω' : kˣ →* ℂˣ), IsSubquotient τ.ρ (prodIrr x hd) → HasCentralChar τ.ρ ω' → ω' = ∏ a, ω a := by
  intro k _ _ _ _
  refine ⟨fun y => ?_, fun t m x hd ω hω τ ω' hsub hω' => ?_⟩
  · obtain ⟨f, _, hf⟩ := LocGL.exists_smooth_hasCentralChar y.2.rep.smooth y.2.rep.irr
    exact ⟨f, hf⟩
  · have hcen : HasCentralChar (prodIrr x hd) (∏ a, ω a) :=
      CentralSupport.hasCentralChar_multiProd_prod _ (fun a => (x a).rep) ω hω
    have := Model.nontrivial_of_isIrreducible τ.irr
    obtain ⟨v, hv⟩ := exists_ne (0 : τ.V)
    ext z
    have h1 := Model.scalar_of_isSubquotient hsub (hcen z) v
    rw [hω'] at h1
    exact smul_left_injective ℂ hv h1
end GlobalTheory.GamMul
