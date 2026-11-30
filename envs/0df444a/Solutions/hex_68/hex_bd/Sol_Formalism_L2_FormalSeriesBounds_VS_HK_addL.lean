-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VS.HK_addL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T18:26:35.231653+00:00
-- url     : https://prove2.me/submissions/63faaf26-e7c7-4af4-98b3-2e550206a56d

import Definitions.hex_21.hex_f1.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsE
import Definitions.hex_f6.hex_96.Def_Formalism_SharpRestriction_GrowthBounds_ProofRowTieValsU
import Theorems.hex_da.hex_f5.Thm_Formalism_L2_FormalSeriesBounds_VS_EK_add
import Theorems.hex_22.hex_57.Thm_Formalism_L2_FormalSeriesBounds_VS_gauge_congr_additive_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.IncomingBounds ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ Formalism.L2.Pj
open Formalism.L2.FormalSeriesBounds.VS
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I0 : Orb → Type} [∀ o, Fintype (I0 o)]
variable (Y : FBChart C V O dd) (p : ∀ o, SelfData Y d (I0 o))
namespace Formalism.L2.FormalSeriesBounds.VS
theorem _root_.solution {κ₁ κ₂ κ' : WVO (IS I0) → C} (h₁ : GK Y p κ₁) (h₂ : GK Y p κ₂) (h' : GK Y p κ') :
    Cg V (AA Y p) (HK Y p (κ₁ + κ₂) κ') (HK Y p κ₁ κ' + HK Y p κ₂ κ') := by
  have e := gauge_congr_additive_left (Y := Y) (cc_AA Y p) h₁ h₂ h'
  rw [EK_add] at e
  exact e
end Formalism.L2.FormalSeriesBounds.VS
