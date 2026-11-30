-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__small_term_of_corank_one_pair_4a58d5a0259d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:52:42.004954+00:00
-- url     : https://prove2.me/submissions/f813c307-e9b9-42ea-97fa-4781b1e84e4f

import Definitions.hex_1d.hex_d8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneC
import Definitions.hex_a0.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsOneD
import Theorems.hex_e6.hex_ec.Thm_Formalism_MainNotions_BridgeLemma_d_rdE_pos
import Theorems.hex_49.hex_89.Thm_Formalism_MainNotions_LatticeGluingRadicals_theorem_B_section
import Theorems.hex_13.hex_17.Thm_Formalism_MainNotions_VanishingOnXAndXPlus_primeHyp_of_stand
import Theorems.hex_22.hex_14.Thm_P2M_Formalism_MainNotions_BridgeLemma__rowsT_small_f12880786a6f
import Theorems.hex_82.hex_8f.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_isTermF_e8d194d58e81


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
variable {C' Cl Cg cb Cu cT CT C0 A c Cpr Ca C2 Ch δ δm : ℝ} {q : ℕ}
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (hH : Cnt.Hyp D large₂ u u' C' Cl Cg cb Cu cT CT C0 A) (p : D.s.Pair u u') (hp : clsOne p)
    (hr1 : D.s.relevant (D.s.pfst p)) (hr2 : D.s.relevant (D.s.psnd p)) :
    IsSmallTerm Y (D.s.pfst p) ∨ IsSmallTerm Y (D.s.psnd p) := by
  obtain ⟨hG1, hG2, hg1, hg2, hs, hns⟩ := hp
  have hSt := hH.2.1
  have t1 := (rows_isTermF Y (D.s.pfst p) hG1).1
  have t2 := (rows_isTermF Y (D.s.psnd p) hG2).1
  rw [← X.pLam p] at t2
  rw [← Y.fl_eq (D.s.pfst p)] at t1 t2
  have gen1 := (X.gen_iff _).1 hg1
  have gen2 := (X.gen_iff _).1 hg2
  rw [← X.pLam p, ← X.pfl p] at gen2
  have hB := Formalism.MainNotions.LatticeGluingRadicals.theorem_B_section D u (Tu D u') _ _ _ _ _ (X.fixed _) (VanishingOnXAndXPlus.primeHyp_of_stand D u u' hSt) t1 t2
    (X.isPair p) (by rw [← X.s0_eq p]; exact hs) gen1 gen2
  rcases hB with hsc | hB
  · exact absurd ((X.scal_iff p hs).2 hsc) hns
  · exact rowsT_small Y hSt (d_rdE_pos hH.1) _ _ hG1 hr1 hG2 hr2 hB
end Formalism.MainNotions.BridgeLemma₂
