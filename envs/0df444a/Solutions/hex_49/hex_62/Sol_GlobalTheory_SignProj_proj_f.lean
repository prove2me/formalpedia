-- Prove2me | solution 1 for GlobalTheory.SignProj.proj_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:46:45.987045+00:00
-- url     : https://prove2.me/submissions/74a564c8-07a8-4c0a-a8db-36bb7e3e1ba9

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_7c.hex_08.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitInclMemExtSubIff
import Definitions.hex_f8.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplitting
import Theorems.hex_ad.hex_2b.Thm_GlobalTheory_SignProj_proj_apply
import Theorems.hex_38.hex_4c.Thm_GlobalTheory_SignProj_hD_f_e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SignProj
open Formalism.BasicNotions GlobalTheory.Cusp GlobalTheory.TruncKer GlobalTheory.Chamber
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (perp IsIsotropic)
variable {E : Type} [Field E] [NumberField E] [StarRing E] {V : HSpace E}
variable (Φ : WittFrame V) (u : SV (wittIndex V))
namespace GlobalTheory.SignProj
theorem _root_.solution {i : Fin (wittIndex V)} (hi : u i = -1) : proj Φ u (Φ.f i) = Φ.f i := by
  rw [proj_apply, Finset.sum_eq_single i]
  · rw [if_neg (by rw [hi]; decide), if_pos hi, hD_f_e, if_pos rfl, one_smul]
  · intro j _ hj
    split_ifs
    · rw [Φ.ff, zero_smul]
    · rw [hD_f_e, if_neg (Ne.symm hj), zero_smul]
    · rfl
  · intro h; exact absurd (Finset.mem_univ i) h
end GlobalTheory.SignProj
