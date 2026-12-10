-- Prove2me | solution 1 for GlobalTheory.PolFan.IsFine.comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T09:48:05.155628+00:00
-- url     : https://prove2.me/submissions/ada5ab48-c98c-4770-82e7-4afa867e41a4

import Mathlib
import Definitions.hex_97.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIvDOfDefinite
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EqZeroOfApplySelf
import Definitions.hex_6c.hex_24.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SumMulEqZeroOfSumToReal
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM
open GlobalTheory GlobalTheory.PolFan
variable {X X₁ : Type} [AddCommGroup X] [AddCommGroup X₁] {m m' : ℕ}
variable {N : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
namespace GlobalTheory.PolFan
namespace IsFine
theorem _root_.solution (h : IsFine N γ) (s : Fin m' → Fin m) : IsFine N fun i => γ (s i) :=
  fun y => (h y).imp fun _ h i => h (s i)
end IsFine
end GlobalTheory.PolFan
