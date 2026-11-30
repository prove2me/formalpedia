-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.maximal_eval_second_constant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:22:28.770273+00:00
-- url     : https://prove2.me/submissions/18e2bbb6-b9c7-4609-a4ed-61385c321977

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_6e.hex_ae.Thm_Formalism_L2_FormalSeriesBounds_ZeroPointGroupLaw_constant_zero_first_then_zero
import Theorems.hex_1e.hex_f9.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_X
import Theorems.hex_0f.hex_34.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_ev_ev
import Theorems.hex_fc.hex_84.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_1
import Theorems.hex_55.hex_91.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_z0_pt
import Theorems.hex_54.hex_1a.Thm_Formalism_L2_FormalSeriesBounds_mm_zero
import Theorems.hex_fc.hex_3a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_succ_alt
import Theorems.hex_84.hex_ad.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_succ_zero_alt
import Theorems.hex_21.hex_1a.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_succ_alt
import Theorems.hex_9a.hex_bf.Thm_ReciprocityTheory_PGsh_Up_Smith_blockOne_zero_zero_alt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_succ_zero_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_succ_alt
attribute [local simp] ReciprocityTheory.PGsh.Up.Smith.blockOne_zero_zero_alt



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Classical
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ PartialDerivEval MaximalIdealCongruence
variable {C : Type} [Field C] [CharZero C] {V : VF C} {dd : ℕ}
namespace Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
theorem _root_.solution {g : PS C 1 dd} (hg : V.MM (MvPowerSeries.constantCoeff g)) :
    MMS V (ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) (ev (n := 2) ![pt C dd 1] g)) := by
  rw [ev_ev (z0_1 _ (z0_pt 1)) constant_zero_first_then_zero]
  have e : (fun k i => ev (n := 1) (![pt C dd 0, 0] : Fin 2 → Pt C 1 dd) ((![pt C dd 1] : Fin 1 → Pt C 2 dd) k i)) =
      fun _ _ => 0 := by
    funext k i
    fin_cases k
    exact ev_X constant_zero_first_then_zero 1 i
  rw [e]
  unfold ev
  rw [show (fun p : Fin 1 × Fin dd => (fun (_ : Fin 1) (_ : Fin dd) => (0 : PS C 1 dd)) p.1 p.2) =
    (0 : Fin 1 × Fin dd → PS C 1 dd) from rfl, MvPowerSeries.subst_zero_eq_C_constantCoeff]
  intro μ
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_C]
  split_ifs
  · simpa using hg
  · simpa using (mm_zero : V.MM (0 : C))
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
