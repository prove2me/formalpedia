-- Prove2me | solution 1 for GlobalTheory.GluedExp.finsum_lifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:09:32.802098+00:00
-- url     : https://prove2.me/submissions/9eac3e07-1c8a-4bf4-b67f-d67f126f4bc1

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactQLat
import Definitions.hex_93.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeFiniteExpansionsLocalField
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_db.hex_94.Thm_GlobalTheory_LastSteps_cosetInd_eq
import Theorems.hex_9c.hex_92.Thm_GlobalTheory_LastSteps_datum_eq
import Theorems.hex_53.hex_d1.Thm_GlobalTheory_LastSteps_dual_ext
import Theorems.hex_cc.hex_39.Thm_GlobalTheory_LastSteps_exists_dual
import Theorems.hex_1b.hex_17.Thm_GlobalTheory_LastSteps_exists_lifts
import Theorems.hex_c0.hex_ae.Thm_GlobalTheory_LastSteps_finsum_ofDual
import Theorems.hex_56.hex_a1.Thm_GlobalTheory_LastSteps_finsum_split
import Theorems.hex_df.hex_c3.Thm_GlobalTheory_LastSteps_inDual_of_lifts
import Theorems.hex_5b.hex_d7.Thm_GlobalTheory_LastSteps_lastPair_hasVal
import Theorems.hex_ce.hex_0c.Thm_GlobalTheory_LastSteps_lifts_unique
import Theorems.hex_f8.hex_84.Thm_GlobalTheory_LastSteps_term_ne_zero
import Theorems.hex_b8.hex_72.Thm_GlobalTheory_LastSteps_term_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.FinPl GlobalTheory.LatPair GlobalTheory.SplitWeil GlobalTheory.IndefiniteRowSideFullHecke.AppendedVectorData ValuativeRel IsLocalRing Matrix
open GlobalTheory.LastSteps (exists_dual dual_ext finsum_split finsum_ofDual exists_lifts lifts_unique cosetInd_eq
  inDual_of_lifts term_ne_zero term_zero datum_eq lastPair_hasVal)
noncomputable section
open GlobalTheory GlobalTheory.GluedExp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n n' : Type}
  [Fintype n] [Fintype n']
omit [Fintype n']
open Classical
namespace GlobalTheory.GluedExp
theorem _root_.solution (q : Unif k) (L : Submodule 𝒪[k] (n → k)) (η : n → k) (A : Module.Dual 𝓀[k] (Red L) → ℂ) :
    ∑ᶠ f : Module.Dual 𝓀[k] (Red L), A f * (if Lifts L (q.1 • η) f then 1 else 0) =
      if h : InDual L (q.1 • η) then A (exists_lifts h).choose else 0 := by
  split_ifs with h
  · rw [finsum_eq_single _ (exists_lifts h).choose fun f hf => by
      rw [if_neg fun h' => hf (lifts_unique h' (exists_lifts h).choose_spec), mul_zero],
      if_pos (exists_lifts h).choose_spec, mul_one]
  · exact finsum_eq_zero_of_forall_eq_zero fun f => by
      rw [if_neg fun h' => h (inDual_of_lifts h'), mul_zero]
end GlobalTheory.GluedExp
