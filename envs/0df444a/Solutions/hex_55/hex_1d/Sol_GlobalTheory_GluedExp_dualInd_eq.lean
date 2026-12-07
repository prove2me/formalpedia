-- Prove2me | solution 1 for GlobalTheory.GluedExp.dualInd_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-07T21:09:31.578085+00:00
-- url     : https://prove2.me/submissions/bdcaa66b-5a6f-4462-9818-74ea938426dd

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_2a.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsClopenIsCompactQLat
import Definitions.hex_93.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_GluedLatticeFiniteExpansionsLocalField
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_07.hex_0b.Thm_GlobalTheory_AutFunCompare_exists_dual
import Theorems.hex_87.hex_08.Thm_GlobalTheory_BesselCompare_exists_dual
import Theorems.hex_b9.hex_f6.Thm_GlobalTheory_LFun_Converges_ne_zero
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
theorem _root_.solution (q : Unif k) (L : Submodule 𝒪[k] (n → k)) (η : n → k) :
    dualInd L η = if Lifts L (q.1 • η) 0 then 1 else 0 := by
  refine if_congr ⟨fun h y => ⟨q.1 * ⟨_, h y y.2⟩, ?_, ?_⟩, fun h y hy => ?_⟩ rfl rfl
  · rw [smul_dotProduct]
    rfl
  · rw [map_mul, (residue_eq_zero_iff _).2 q.mem_max, zero_mul, LinearMap.zero_apply]
  · obtain ⟨s, hs, hr⟩ := h ⟨y, hy⟩
    rw [LinearMap.zero_apply] at hr
    obtain ⟨t, rfl⟩ := q.mem_max_iff.1 ((residue_eq_zero_iff s).1 hr)
    rw [smul_dotProduct] at hs
    have : ((t : 𝒪[k]) : k) = η ⬝ᵥ y := mul_left_cancel₀ q.ne_zero hs
    exact this ▸ t.2
end GlobalTheory.GluedExp
