-- Prove2me | solution 1 for P2M_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_projections__1c5667755d89
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:22:02.741806+00:00
-- url     : https://prove2.me/submissions/92aad349-460f-4ed2-8128-24de892e9443

import Definitions.hex_18.hex_92.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffSubstChainRule
import Definitions.hex_a2.hex_d0.Def_Formalism_LocalToGlobal_CharacterGerms_LinearCoeffExponentialEqIte
import Theorems.hex_18.hex_e9.Thm_Formalism_L2_FormalSeriesBounds_endoLog_holds
import Theorems.hex_94.hex_ba.Thm_Formalism_L2_FormalSeriesBounds_valuation_eq_pair_of_projections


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
namespace Formalism.L2.FormalSeriesBounds
theorem _root_.solution {C : Type} [Field C] [CharZero C] {V : VF C} {O : Type} [CommRing O] [StarRing O] {dd : ℕ} {d : ℕ}
    [NeZero d] {Orb : Type} [Fintype Orb] {I : Orb → Fin 2 → Type} [∀ o g, Fintype (I o g)]
    (Y : FBChart C V O dd) (p : ∀ o, PairData Y d (I o)) (H : ∀ o, (Y.raw (p o)).Hyps V)
    (Ls : LetSys C dd) (n : ℕ) (hK : KillSt Y p) (hP : ∀ o, ProjSt Y (p o))
    (hT : ∀ o, RawChart.TCoordSt (H o).cartH) : ValEqPSt Y p H Ls n :=
  valuation_eq_pair_of_projections Y p H Ls n (endoLog_holds Y) hK hP hT
end Formalism.L2.FormalSeriesBounds
