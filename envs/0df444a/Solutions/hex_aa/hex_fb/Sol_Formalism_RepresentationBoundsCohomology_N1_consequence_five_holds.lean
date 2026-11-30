-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.consequence_five_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T19:15:10.420242+00:00
-- url     : https://prove2.me/submissions/cc845f23-b581-4925-9a16-f85c1ba3b880

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_25.hex_d6.Def_Formalism_WindowSums_AnnihilatorPolynomials_ZpowVal
import Definitions.hex_ff.hex_0b.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_FreeMembershipHeightOne
import Theorems.hex_11.hex_dd.Thm_Formalism_WindowSums_valuation_zpow_sub_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Formalism.CoboundaryTransfers Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : C5 := by
  intro ℓ _ u hℓ2 hv
  have Z := Formalism.WindowSums.valuation_zpow_sub_one ℓ u 1 le_rfl (fun h => absurd h hℓ2) hv
  have hℓ0 : (ℓ : ℤ_[ℓ]) ≠ 0 := by
    exact_mod_cast (Fact.out : ℓ.Prime).ne_zero
  have hdiv : ∀ x : ℤ, (ℓ : ℤ_[ℓ]) ∣ 1 - ((u ^ (-x) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
    intro x
    by_cases hx : x = 0
    · simp [hx]
    · obtain ⟨hne, hval⟩ := Z (-x) (neg_ne_zero.2 hx)
      have h1 : (ℓ : ℤ_[ℓ]) ^ 1 ∣ ((u ^ (-x) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 := by
        rw [← Ideal.mem_span_singleton, PadicInt.mem_span_pow_iff_le_valuation _ hne]
        omega
      rw [pow_one] at h1
      rw [← neg_sub]
      exact (dvd_neg).2 h1
  choose c hc using hdiv
  refine ⟨c, fun x => (hc x).symm, ?_, ?_⟩
  · have h0 := hc 0
    simp at h0
    rcases h0 with h | h
    · exact absurd h (Fact.out : ℓ.Prime).ne_zero
    · exact h
  · intro x y hxy
    obtain ⟨hne, hval⟩ := Z (x - y) (sub_ne_zero.2 hxy)
    have hspec := PadicInt.unitCoeff_spec hne
    rw [hval] at hspec
    obtain ⟨uc, huc⟩ : ∃ uc : ℤ_[ℓ]ˣ, ((u ^ (x - y) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1 =
        (uc : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (1 + padicValInt ℓ (x - y)) := ⟨_, hspec⟩
    have hmul : ((u ^ (-y) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
        ((u ^ (-x) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * ((u ^ (x - y) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by
      rw [← Units.val_mul, ← zpow_add]
      congr 2
      ring
    have h1 : (ℓ : ℤ_[ℓ]) * (c x - c y) = (ℓ : ℤ_[ℓ]) * ((ℓ : ℤ_[ℓ]) ^ padicValInt ℓ (x - y) *
        (((u ^ (-x) : ℤ_[ℓ]ˣ) * uc : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) := by
      rw [mul_sub, ← hc x, ← hc y, Units.val_mul]
      have h2 : ((u ^ (-y) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - ((u ^ (-x) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) =
          ((u ^ (-x) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) * (((u ^ (x - y) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) := by
        rw [hmul]; ring
      have h3 : (1 - ((u ^ (-x) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) - (1 - ((u ^ (-y) : ℤ_[ℓ]ˣ) : ℤ_[ℓ])) =
          ((u ^ (-y) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - ((u ^ (-x) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) := by ring
      rw [h3, h2, huc]
      ring
    exact (Associated.symm ⟨_, (mul_left_cancel₀ hℓ0 h1).symm⟩)
end Formalism.RepresentationBoundsCohomology.N1
