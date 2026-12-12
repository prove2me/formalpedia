-- Prove2me | solution 1 for Formalism.MainNotions.NormalSetCounting.mlOf_lab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:12:43.534985+00:00
-- url     : https://prove2.me/submissions/afc451e5-2c83-4c77-b0fc-a0487328c2fc

import Definitions.hex_ac.hex_4e.Def_Formalism_SharpRestriction_GrowthBounds_AevalValuation_RestSpec
import Definitions.hex_55.hex_9d.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_LowestWeightNonposOffSet
import Definitions.hex_47.hex_bb.Def_Formalism_SharpRestriction_GrowthBounds_PolynomialLevels_FrRevInj
import Theorems.hex_96.hex_dc.Thm_Formalism_MainNotions_NormalSetCounting_fr_rev_inj
import Theorems.hex_85.hex_8e.Thm_Formalism_MainNotions_NormalSetCounting_ll_between
import Theorems.hex_ad.hex_d6.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_congr
import Theorems.hex_86.hex_05.Thm_Formalism_MainNotions_Proposition5Numerics_dg_fr_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.NormalSetCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
open Formalism.MainNotions.TraceSpectra
variable {n' r : ℕ} [NeZero n'] [NeZero r] {Fr : Frames n' r} {L₁ N₁ : ℕ} {J : ℕ} [NeZero J] {nL : ZMod J → ℕ}
namespace Formalism.MainNotions.NormalSetCounting
theorem _root_.solution (hV : Fr.Valid L₁ N₁) (hnL : ∀ j, nL j = (Fr.LLset (segZ j)).card) (j : ZMod J) (m : Fin r) :
    mlOf Fr nL j (Fr.fr (segZ j) (r - 1 - m.val)) = ML.lab j m := by
  have hm := m.isLt
  have h1 : ¬ ∃ l : Fin (nL j), Fr.fr (segZ j) (r - 1 - m.val) = llPos Fr (segZ j) l.val := by
    rintro ⟨l, hl⟩
    have h2 := (ll_between hnL j l).2
    have h3 := dg_fr_le hV (segZ j) (Nat.zero_le (r - 1 - m.val)) (by omega)
    omega
  have h : ∃ m' : Fin r, Fr.fr (segZ j) (r - 1 - m.val) = Fr.fr (segZ j) (r - 1 - m'.val) := ⟨m, rfl⟩
  unfold mlOf
  rw [dif_neg h1, dif_pos h]
  congr 1
  exact (fr_rev_inj hV _ h.choose_spec).symm
end Formalism.MainNotions.NormalSetCounting
