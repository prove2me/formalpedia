-- Prove2me | solution 1 for GlobalTheory.ParIndExact.isSubquotient_dichotomy
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:02:43.849157+00:00
-- url     : https://prove2.me/submissions/c3bc122f-d916-4e86-9e38-b589fbe33279

import Mathlib
import Definitions.hex_9b.hex_30.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIwVecTrivial
import Definitions.hex_49.hex_46.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__DepthZeroJacquetInjective_c3bc9a59fdc232f4
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_fe.hex_62.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCuspidalIffCompositions
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_74.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsIrreducibleSubquotientTwoBlockConstituents
import Theorems.hex_67.hex_94.Thm_GlobalTheory_ParIndExact_isSubquotient_of_step
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a1.hex_ac.Thm_GlobalTheory_JHMult_step_dichotomy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.ThetaGL GlobalTheory.TameIwahori ValuativeRel
open GlobalTheory GlobalTheory.ParIndExact
namespace GlobalTheory.ParIndExact
theorem _root_.solution {F G V W V₁ V₂ : Type} [Field F] [Group G] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W] [AddCommGroup V₁] [Module F V₁] [AddCommGroup V₂] [Module F V₂]
    {σ : Representation F G W} {ρ : Representation F G V} {ρ₁ : Representation F G V₁}
    {ρ₂ : Representation F G V₂} (ι : ρ₁.IntertwiningMap ρ) (p : ρ.IntertwiningMap ρ₂)
    (hσ : σ.IsIrreducible) (hex : ∀ v, p v = 0 → ∃ u, ι u = v) (h : IsSubquotient σ ρ) :
    IsSubquotient σ ρ₁ ∨ IsSubquotient σ ρ₂ := by
  obtain ⟨S, f, hf⟩ := h
  obtain ⟨f', hf'⟩ := LinearMap.exists_extend f.toLinearMap
  have hf'v : ∀ v (hv : v ∈ S.toSubmodule), f' v = f ⟨v, hv⟩ := fun v hv =>
    LinearMap.congr_fun hf' ⟨v, hv⟩
  let T : Subrepresentation ρ :=
    ⟨Submodule.map S.toSubmodule.subtype (LinearMap.ker f.toLinearMap), by
      rintro g _ ⟨x, hx, rfl⟩
      refine ⟨S.toRepresentation g x, ?_, rfl⟩
      have hx' : f x = 0 := hx
      show f (S.toRepresentation g x) = 0
      rw [Representation.IntertwiningMap.isIntertwining, hx', map_zero]⟩
  have hTS : T ≤ S := by
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have hstep : GlobalTheory.JHMult.Step σ S T := by
    refine ⟨f', fun w => ?_, fun g v hv => ?_, fun v hv => ?_⟩
    · obtain ⟨x, rfl⟩ := hf w
      exact ⟨x, x.2, hf'v x x.2⟩
    · rw [hf'v v hv, hf'v _ (S.apply_mem_toSubmodule g hv)]
      exact Representation.IntertwiningMap.isIntertwining _ _ f g ⟨v, hv⟩
    · rw [hf'v v hv]
      constructor
      · intro h0
        exact ⟨⟨v, hv⟩, h0, rfl⟩
      · rintro ⟨x, hx, hxv⟩
        have : x = ⟨v, hv⟩ := Subtype.ext hxv
        subst this
        exact hx
  rcases GlobalTheory.JHMult.step_dichotomy ι p hσ hex hTS hstep with h1 | h2
  · exact Or.inl (isSubquotient_of_step h1)
  · exact Or.inr (isSubquotient_of_step h2)
end GlobalTheory.ParIndExact
