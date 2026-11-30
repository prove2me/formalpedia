-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.eval_two_points_eq_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T03:50:23.798928+00:00
-- url     : https://prove2.me/submissions/87717268-f42b-4493-82ec-ab09a50f0c23

import Definitions.hex_0d.hex_fc.Def_Formalism_LocalToGlobal_CharacterGerms_RowTieValU
import Definitions.hex_87.hex_59.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffTripleSubstitution
import Theorems.hex_77.hex_3e.Thm_Formalism_L2_FormalSeriesBounds_Van_subst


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
open Formalism.L2.FormalSeriesBounds.VP
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {τ : Type}
variable (Y : FBChart C V O dd)
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution {n m : ℕ} (a b : Pt C n dd) (f : PS C 2 dd) (_hm : m = 2) : ev ![a, b] f = MvPowerSeries.subst (P2 a b) f := by
  unfold ev
  congr 1
  funext q
  rcases q with ⟨i, k⟩
  fin_cases i <;> simp [P2]
end Formalism.L2.FormalSeriesBounds.VP
