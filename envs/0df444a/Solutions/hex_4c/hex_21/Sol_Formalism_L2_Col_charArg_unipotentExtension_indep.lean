-- Prove2me | solution 1 for Formalism.L2.Col.charArg_unipotentExtension_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T17:37:18.207207+00:00
-- url     : https://prove2.me/submissions/e7059de0-e86a-480b-9d4c-2bcd5ecd2dc2

import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Definitions.hex_03.hex_67.Def_Formalism_LocalToGlobal_Columns_ChainTwAn
import Theorems.hex_61.hex_80.Thm_Formalism_L2_Col_columns_twAn_fact
import Theorems.hex_94.hex_26.Thm_Formalism_L2_Col_basisVec_eq_single


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)}
namespace Formalism.L2.Col
theorem _root_.solution {n' c' n c : ℕ} (xj xj' : (Fin n' → E) →ₗ[E] (Fin n → E)) (t : Loc.FC n' c' n c → E) :
    Loc.chArg (Loc.xx1 xj t) = Loc.chArg (Loc.xx1 xj' t) := by
  unfold Loc.chArg
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : n' + i + 1 < n' + c'
  · rw [basisVec_eq_single h]
    unfold Loc.atN
    split_ifs with hl
    · exact columns_twAn_fact xj xj' t _ (by show n' ≤ n' + i + 1; omega) _
    · rfl
  · have e : Loc.eN E (n' + c') (n' + i + 1) = 0 := by
      funext l
      unfold Loc.eN
      rw [if_neg (by omega)]
      rfl
    rw [e, map_zero, map_zero]
end Formalism.L2.Col
