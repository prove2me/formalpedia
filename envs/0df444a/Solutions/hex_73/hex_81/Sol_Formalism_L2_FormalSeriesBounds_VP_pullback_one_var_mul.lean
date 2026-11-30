-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.VP.pullback_one_var_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-25T08:26:29.456419+00:00
-- url     : https://prove2.me/submissions/256987bd-3e0e-41df-a7fe-d0aed2561636

import Definitions.hex_87.hex_b2.Def_Formalism_LocalToGlobal_CharacterGerms_SubstSubst
import Definitions.hex_9e.hex_5e.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantCoeffSinglePointZero
import Theorems.hex_c3.hex_42.Thm_Formalism_L2_FormalSeriesBounds_VP_cc_pull1Pt
import Theorems.hex_ab.hex_33.Thm_Formalism_L2_FormalSeriesBounds_VP_subst_mul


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
variable {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ} [NeZero d]
  {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
variable (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o))
namespace Formalism.L2.FormalSeriesBounds.VP
theorem _root_.solution (F G : PS C 1 dd) : pull1 Y p (F * G) = pull1 Y p F * pull1 Y p G := by
  unfold pull1
  exact VP.subst_mul (cc_pull1Pt Y p) F G
end Formalism.L2.FormalSeriesBounds.VP
