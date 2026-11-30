-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.one_le_s_zero_of_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:31:09.325655+00:00
-- url     : https://prove2.me/submissions/dbee6a12-5ae3-4225-8d9b-94c3a883f383

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_7d.hex_52.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PairTermsOfFlagRigidity
import Theorems.hex_b2.hex_c8.Thm_Formalism_MainNotions_BridgeLemma_r_Gval_ne
import Theorems.hex_a0.hex_46.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_rankHp_k
import Theorems.hex_03.hex_06.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_rankV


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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S NumberField
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Lat Module
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {C' Cl Cg cb Cu cT CT C0 : ℝ}
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X : TermTie D) {u u' : D.what₂.Word} (p : D.s.Pair u u') (h1 : D.s.Gterm (D.s.pfst p) ≠ 0) :
    1 ≤ D.s.s0 p := by
  rw [X.s0_eq p]
  unfold Lat.s0
  have hr := LatticeGluingRadicals.a_rankHp_k (X.abelian₂ (D.s.pfst p)) (X.fixed (D.s.pfst p)).1 (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p))
    (X.fixed (D.s.pfst p)).2.2.1.2 (X.lift' (D.s.pfst p)).2 (r_Gval_ne _ h1) D.R.k (LatticeGluingRadicals.p_rankV D)
  have hle : Th (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) (X.fl' (D.s.psnd p)) (X.beta p) ≤
      Hp (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) := by
    rintro x hx
    obtain ⟨pr, hpr, rfl⟩ := Submodule.mem_map.1 hx
    exact hpr.1.1.1
  have h2 := Submodule.finrank_mono hle
  have h3 := D.R.m_add_three_le_k
  omega
end Formalism.MainNotions.BridgeLemma
