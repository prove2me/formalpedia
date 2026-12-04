-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.eval_commutes_frobenius_twist
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T00:26:03.383346+00:00
-- url     : https://prove2.me/submissions/aebac780-298a-4e6a-ade4-603625f74b4e

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_46.hex_c7.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_subst_frobTw
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1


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
theorem _root_.solution {a : Pt C 2 dd} (ha0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0)
    (ha : ∀ i, IntS V (a i)) {f : PS C 1 dd} (hf : IntS V f) :
    MMS V (ev (n := 2) ![a] (frobTw V.l f) - frobTw V.l (ev (n := 2) ![a] f)) := by
  have hI : ∀ p : Fin 1 × Fin dd, IntS V ((![a] : Fin 1 → Pt C 2 dd) p.1 p.2) := by
    intro p
    obtain ⟨k, i⟩ := p
    fin_cases k
    exact ha i
  exact mms_subst_frobTw (a := fun p : Fin 1 × Fin dd => (![a] : Fin 1 → Pt C 2 dd) p.1 p.2)
    (fun p => (z0_1 a ha0) p.1 p.2) hI hf
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
