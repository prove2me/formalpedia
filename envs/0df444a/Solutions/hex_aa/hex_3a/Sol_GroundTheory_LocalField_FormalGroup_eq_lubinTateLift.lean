-- Prove2me | solution 1 for GroundTheory.LocalField.FormalGroup.eq_lubinTateLift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:22:29.204924+00:00
-- url     : https://prove2.me/submissions/cb0f20c1-199c-4557-9161-c67d68a17eb6

import Mathlib
import Definitions.hex_cc.hex_80.Def_GroundTheory_LocalFields_FormalGroups_Basics
import Definitions.hex_32.hex_9e.Def_GroundTheory_LocalFields_FormalGroups_LubinTate

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.LocalField GroundTheory.LocalField.FormalGroup
open MvPowerSeries
variable {A : Type*} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A] {π : A}
variable [Finite (IsLocalRing.ResidueField A)] (hπ : Irreducible π) {f g : PowerSeries A}
include hπ
variable {σ : Type*} [Fintype σ] (hf : IsLubinTateSeries π f) (hg : IsLubinTateSeries π g)
  (a : σ → A)
namespace GroundTheory.LocalField.FormalGroup
theorem _root_.solution {φ : MvPowerSeries σ A} (h2 : (2 : ℕ∞) ≤ order (φ - sum₂ a))
    (h : PowerSeries.subst φ f = subst (substEach g) φ) : φ = lubinTateLift hπ hf hg a :=
  (existsUnique_subst_eq_linearForm hπ hf hg a).unique ⟨h2, h⟩
    (existsUnique_subst_eq_linearForm hπ hf hg a).exists.choose_spec
end GroundTheory.LocalField.FormalGroup
