-- Prove2me | solution 1 for Formalism.ExponentWindows.E.LC.lattice_condition_up_down_pair
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:49:26.486797+00:00
-- url     : https://prove2.me/submissions/c5b037fc-458f-4065-a73d-dfbc0c926957

import Mathlib
import Definitions.hex_19.hex_93.Def_Formalism_DistinguishedUnitIdeals_LemmaCFull
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Definitions.hex_b1.hex_dd.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfNoDown
import Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows Formalism.ExponentWindows.E Formalism.ExponentWindows.E.LC
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {r : ℕ}
namespace Formalism.ExponentWindows.E.LC
theorem _root_.solution (ϖ : O) (p : ℕ → PowerSeries O) (H b : ℕ → ℕ) (kind : ℕ → Kind)
    (V : ℕ → Submodule O (Fin r → O)) (ell s₀ s₁ : ℕ) (hk1 : kind s₁ = Kind.up)
    (hk0 : kind s₀ = Kind.down) (hthin : ∀ s < ell, s ≠ s₀ → s ≠ s₁ → kind s = Kind.thin)
    (e : Fin r → O) (he : e ∈ V s₁) :
    NN ϖ p H b kind V ell ((p s₀ ^ b s₀ * LamLess p H ell s₁ (b s₁)) • cst e) := by
  intro s hs
  by_cases h1 : s = s₁
  · subst h1
    rw [hk1]
    refine ⟨0, (p s₀ ^ b s₀ * ∏ t ∈ (Finset.range ell).erase s, p t ^ H t) • cst e, 0,
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨e, he, rfl⟩), ?_⟩
    simp only [pow_zero, map_one, smul_zero, add_zero, smul_smul, LamLess]
    congr 1
    ring
  · have hd : p s ^ H s ∣ LamLess p H ell s₁ (b s₁) :=
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun t => p t ^ H t)
        (Finset.mem_erase.2 ⟨h1, Finset.mem_range.2 hs⟩)) _
    obtain ⟨q, hq⟩ := hd
    by_cases h0 : s = s₀
    · subst h0
      rw [hk0]
      refine ⟨0, 0, q • cst e, zero_mem _, ?_⟩
      rw [hq]
      simp only [pow_zero, map_one, smul_zero, zero_add, smul_smul]
      congr 1
      rw [pow_add]
      ring
    · rw [hthin s hs h0 h1]
      refine ⟨0, (p s₀ ^ b s₀ * q) • cst e, ?_⟩
      rw [hq]
      simp only [pow_zero, map_one, smul_smul]
      congr 1
      ring
end Formalism.ExponentWindows.E.LC
