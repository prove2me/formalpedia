-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic.h2_killed_by_tate_duality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T04:41:10.67111+00:00
-- url     : https://prove2.me/submissions/f3be340d-1c98-4bb0-a869-0f8ccb6041ce

import Definitions.hex_e3.hex_99.Def_Formalism_WachLatticeTwists_HodgeTateChains_H2KilledByTateDuality
import Definitions.hex_0f.hex_45.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_TwistKill
import Definitions.hex_ee.hex_ac.Def_Formalism_WachLatticeTwists_HodgeTateChains_HodgeTateFiltrations_H2KilledByTateDuality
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
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
theorem _root_.solution : H2KilledByTateDuality := by
  intro ℓ _ u s hs h2 hu e H2 M0 P _ _ _ _ _ _ pair hinj hM0 x
  obtain ⟨hne, hval⟩ := Formalism.WindowSums.valuation_zpow_sub_one ℓ u s hs h2 hu ((e : ℤ) + 1) (by omega)
  have hv : padicValInt ℓ ((e : ℤ) + 1) = padicValNat ℓ (e + 1) := by
    unfold padicValInt
    congr 1
  rw [hv] at hval
  obtain ⟨c, hc⟩ : ∃ c : ℤ_[ℓ]ˣ, (((u ^ ((e : ℤ) + 1) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1)
      = (c : ℤ_[ℓ]) * (ℓ : ℤ_[ℓ]) ^ (s + padicValNat ℓ (e + 1)) := by
    have h := PadicInt.unitCoeff_spec hne
    rw [hval] at h
    exact ⟨_, h⟩
  have hk : ∀ y : M0, ((ℓ : ℤ_[ℓ]) ^ (s + padicValNat ℓ (e + 1))) • y = 0 := by
    intro y
    have h1 : (((u ^ ((e : ℤ) + 1) : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) - 1) • y = 0 := by
      rw [sub_smul, one_smul, hM0, sub_self]
    rw [hc, mul_smul] at h1
    have h3 := congrArg (fun v => ((c⁻¹ : ℤ_[ℓ]ˣ) : ℤ_[ℓ]) • v) h1
    simpa [smul_smul] using h3
  apply hinj
  rw [map_smul, map_zero]
  ext y
  rw [LinearMap.smul_apply, ← map_smul, hk, map_zero, LinearMap.zero_apply]
end Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic
