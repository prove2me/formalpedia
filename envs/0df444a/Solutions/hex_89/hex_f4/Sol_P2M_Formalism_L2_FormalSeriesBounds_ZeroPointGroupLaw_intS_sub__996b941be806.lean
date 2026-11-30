-- Prove2me | solution 1 for P2M_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_intS_sub__996b941be806
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:04:03.207619+00:00
-- url     : https://prove2.me/submissions/29a2e5f0-3ad8-4b61-8ce7-24029c1789a9

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
variable (G : FGLaw C dd) {A : PS C 1 dd} {c : PS C 2 dd}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution {σ : Type} {f g : MvPowerSeries σ C} (hf : IntS V f) (hg : IntS V g) : IntS V (f - g) := by
  intro μ
  have h1 := hf μ
  have h2 := hg μ
  unfold VF.Ge at h1 h2 ⊢
  rw [map_sub]
  exact le_trans (le_min h1 h2) (V.v.map_sub _ _)
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
