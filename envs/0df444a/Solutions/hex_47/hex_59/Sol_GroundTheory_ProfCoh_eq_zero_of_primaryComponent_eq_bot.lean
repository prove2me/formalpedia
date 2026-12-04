-- Prove2me | solution 1 for GroundTheory.ProfCoh.eq_zero_of_primaryComponent_eq_bot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:03:03.705215+00:00
-- url     : https://prove2.me/submissions/62afc822-2e3f-4f33-bf9f-26dc48a93356

import Mathlib
import Definitions.hex_e6.hex_65.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_KummerOpen
import Definitions.hex_8a.hex_39.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Trivial
import Definitions.hex_72.hex_6f.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_FormationThree
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_b4.hex_b8.Def_GroundTheory_ProfiniteCohomology_CartierDual
import Definitions.hex_b7.hex_39.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Vanishing
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_52.hex_ea.Thm_GroundTheory_ProfCoh_primaryComponent_eq_bot_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
namespace GroundTheory.ProfCoh
theorem _root_.solution {M : Type*} [AddCommGroup M] :
    ∀ (n : ℕ), n ≠ 0 → (∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ n → AddCommGroup.primaryComponent M ℓ = ⊥) →
      ∀ x : M, n • x = 0 → x = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro hn h x hx
  rcases eq_or_ne n 1 with rfl | h1
  · rwa [one_nsmul] at hx
  set ℓ := n.minFac
  have hℓ : ℓ.Prime := Nat.minFac_prime h1
  obtain ⟨n', hn'⟩ : ℓ ∣ n := Nat.minFac_dvd n
  have hn'0 : n' ≠ 0 := fun h0 => hn (by rw [hn', h0, mul_zero])
  have hy : n' • x = 0 := by
    refine (primaryComponent_eq_bot_iff.1 (h ℓ hℓ ⟨n', hn'⟩)) (n' • x) ⟨1, ?_⟩
    rw [pow_one, smul_smul, ← hn', hx]
  refine ih n' ?_ hn'0 (fun q hq hqn => h q hq (hqn.trans ⟨ℓ, by rw [hn', mul_comm]⟩)) x hy
  rw [hn']
  exact lt_mul_left (Nat.pos_of_ne_zero hn'0) hℓ.one_lt
end GroundTheory.ProfCoh
