-- Prove2me | solution 1 for GlobalTheory.BigTop.Fun.Model.square_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:18:51.208101+00:00
-- url     : https://prove2.me/submissions/7b886bc1-9ea4-464a-bcf6-63327c73e280

import Mathlib
import Definitions.hex_b7.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TwistedPlaceChoiceLiesOverPair
import Definitions.hex_cd.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotLeafMMZero
import Theorems.hex_f6.hex_8a.Thm_GlobalTheory_BigTop_Fun_Model_N_eq
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_0f.hex_2e.Thm_GlobalTheory_BesselCompare_N_eq
import Theorems.hex_1c.hex_8c.Thm_GlobalTheory_ChiGrid_even_rankV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D} {hT : GatTies D} {Gi : Formalism.MainNotions.G.Inst D L} {Gl : Formalism.MainNotions.G.LatInst D} {Kc : Formalism.MainNotions.G.Consts} {Y : DivX D} {cX : ExtraC} {ex : Extra D L hT Gi Gl Kc Y cX} {Csz : ℝ}
variable {p : PtAt ex Csz} {CF : ℝ} (d : FunIn p CF)
namespace GlobalTheory.BigTop.Fun.Model
theorem _root_.solution (C b : ℝ) : (∀ ij, d.O.dd ij = 2 * d.O.hd ij) ∧ (∀ ij, d.O.dd ij ≤ 2 * d.O.N) ∧
    (∀ ij, d.O.yy ij + 1 ≤ d.O.m) ∧ ∀ q ∈ d.O.S0, d.O.cc q ≤ d.O.ee C b q := by
  refine ⟨fun ij => ?_, fun ij => ?_, fun ij => ?_, fun q _ => ?_⟩
  · show sqRank D ij = 2 * (sqRank D ij / 2)
    have : Even (sqRank D ij) := by
      unfold sqRank
      rw [Nat.even_add, GlobalTheory.ChiGrid.even_rankV, GlobalTheory.ChiGrid.even_rankV]
      have : (ij.1 : ℕ) + (ij.2 + 1) = ij.1 + 1 + ij.2 := by ring
      rw [this]
    obtain ⟨a, ha⟩ := this
    omega
  · rw [N_eq]
    show sqRank D ij ≤ _
    unfold sqRank GlobalTheory.ChiGrid.rankV GlobalTheory.ChiGrid.bigN
    have h1 : (ij.1 : ℕ) + 1 ≤ D.R.m := ij.1.2
    have h2 : (ij.2 : ℕ) + 1 ≤ D.R.m := ij.2.2
    have h3 : D.R.r ≤ D.R.k + D.R.m := by unfold Ranks.r; omega
    nlinarith [Nat.mul_le_mul_right D.R.t h2, Nat.mul_le_mul_right (GlobalTheory.ChiGrid.sLen D) h1]
  · have := D.R.two_le_m
    show D.R.m - 1 - ij.2 + 1 ≤ D.R.m
    omega
  · unfold FunData.ee
    by_cases hv : q = d.O.sv0
    · rw [if_pos hv]
      have : d.O.cc q = 1 := if_pos hv
      omega
    · rw [if_neg hv]
      exact le_of_eq (if_neg hv)
end GlobalTheory.BigTop.Fun.Model
