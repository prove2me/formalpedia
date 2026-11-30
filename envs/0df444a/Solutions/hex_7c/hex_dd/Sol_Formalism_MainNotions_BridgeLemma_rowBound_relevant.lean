-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.rowBound_relevant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:41:45.3823+00:00
-- url     : https://prove2.me/submissions/ae898563-f9e3-4856-adc2-26d3dd83e852

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_07.hex_6e.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AmplitudeAndVolumeBounds
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_46.hex_07.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_DetMulEqSumProdMulDetSubmatrix
import Definitions.hex_57.hex_58.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_ExponentInequalityNondegenerateMid
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Theorems.hex_e0.hex_a4.Thm_Formalism_MainNotions_BridgeLemma_aT_irr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
open Classical
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution {Q : D.s.Pair u u' → Prop}
    (hQ : ∀ p, Q p → D.s.Gterm (D.s.pfst p) ≠ 0 ∧ D.s.Gterm (D.s.psnd p) ≠ 0) {B : ℝ}
    (h : RowBound X Y (fun p => Q p ∧ D.s.relevant (D.s.pfst p) ∧ D.s.relevant (D.s.psnd p)) B) :
    RowBound X Y Q B := by
  intro S hS
  have e : ∑ p ∈ S.filter (fun p => D.s.relevant (D.s.pfst p) ∧ D.s.relevant (D.s.psnd p)), wP X p =
      ∑ p ∈ S, wP X p := by
    refine Finset.sum_filter_of_ne fun p hp hne => ?_
    by_contra hn
    apply hne
    unfold wP
    by_cases h1 : D.s.relevant (D.s.pfst p)
    · have h2 : ¬ D.s.relevant (D.s.psnd p) := fun h2 => hn ⟨h1, h2⟩
      rw [aT_irr Y _ (hQ p (hS p hp)).2 h2]; ring
    · rw [aT_irr Y _ (hQ p (hS p hp)).1 h1]; ring
  rw [← e]
  exact h _ fun p hp => ⟨hS p (Finset.mem_filter.1 hp).1, (Finset.mem_filter.1 hp).2⟩
end Formalism.MainNotions.BridgeLemma
