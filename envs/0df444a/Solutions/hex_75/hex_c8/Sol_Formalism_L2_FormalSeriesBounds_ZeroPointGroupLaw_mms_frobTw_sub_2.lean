-- Prove2me | solution 2 for Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw.mms_frobTw_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T15:20:37.352078+00:00
-- url     : https://prove2.me/submissions/d912002d-bd08-4280-a8af-bb2329329cc1

import Definitions.hex_b7.hex_ee.Def_Formalism_LocalToGlobal_CharacterGerms_MaximalOfValuationGeOne
import Definitions.hex_c2.hex_56.Def_Formalism_LocalToGlobal_CharacterGerms_ConstantZeroFirstThenZero
import Theorems.hex_44.hex_5e.Thm_Formalism_BaseCaseIdentities_OrdGE_add
import Theorems.hex_cd.hex_14.Thm_Formalism_L2_FormalSeriesBounds_Agr_add
import Theorems.hex_56.hex_d1.Thm_Formalism_L2_FormalSeriesBounds_InL_add
import Theorems.hex_35.hex_df.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_MMS_add
import Theorems.hex_cb.hex_f1.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_frobTw_add
import Theorems.hex_b5.hex_7b.Thm_Formalism_L2_FormalSeriesBounds_MaximalIdealCongruence_mms_frobTw_neg
import Theorems.hex_a6.hex_52.Thm_Formalism_L2_FormalSeriesBounds_PartialDerivEval_intS_neg
import Theorems.hex_6f.hex_4e.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_add
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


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
theorem _root_.solution {σ : Type} {f g : MvPowerSeries σ C} (hf : IntS V f) (hg : IntS V g) :
    MMS V (frobTw V.l (f - g) - (frobTw V.l f - frobTw V.l g)) := by
  have h1 := mms_frobTw_add hf (intS_neg hg)
  have h2 := mms_frobTw_neg hg
  rw [← sub_eq_add_neg] at h1
  have e : frobTw V.l (f - g) - (frobTw V.l f - frobTw V.l g) =
      (frobTw V.l (f - g) - (frobTw V.l f + frobTw V.l (-g))) + (frobTw V.l (-g) + frobTw V.l g) := by ring
  rw [e]
  exact h1.add h2
end Formalism.L2.FormalSeriesBounds.ZeroPointGroupLaw
