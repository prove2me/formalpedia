-- Prove2me | solution 1 for GlobalTheory.CovTop.Model.exists_core_good_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:59:49.831409+00:00
-- url     : https://prove2.me/submissions/c2270027-3781-40f0-befc-40220c1fb939

import Mathlib
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_15.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCorePb
import Definitions.hex_27.hex_68.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_AdelEqZeroOfOffDom
import Definitions.hex_fd.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsCoreGoodMatch
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_cb.hex_ff.Thm_GlobalTheory_CovTop_Inhab_exists_good_match
import Theorems.hex_e2.hex_62.Thm_GlobalTheory_CovTop_Inhab_exists_root
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_CovTop_Inhab_not_pull_one_zero
import Theorems.hex_d0.hex_d5.Thm_GlobalTheory_CovTop_Inhab_rank_pos
import Theorems.hex_9f.hex_ae.Thm_GlobalTheory_Ex_Specialise_exists_root
import Theorems.hex_5e.hex_42.Thm_GlobalTheory_IntDiv_exists_root
import Theorems.hex_71.hex_4c.Thm_GlobalTheory_IntegralJets_exists_root
import Theorems.hex_1a.hex_d4.Thm_GlobalTheory_Member_CoreExist_exists_core
import Theorems.hex_82.hex_8b.Thm_GlobalTheory_SplitLevel_exists_root
import Theorems.hex_6d.hex_30.Thm_GlobalTheory_TameKummer_exists_root
import Theorems.hex_09.hex_69.Thm_GlobalTheory_TorsCoord_exists_root
import Theorems.hex_17.hex_8b.Thm_GlobalTheory_TwistTranslate_exists_root
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop
open GlobalTheory GlobalTheory.CovTop GlobalTheory.CovTop.Model
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.CovTop.Model
theorem _root_.solution (hO : OFull D) (hZ : OZeta D) (hV : VolTieG D) (h : 5 ≤ D.host.splitBound)
    (h15 : Nat.Coprime 15 (D.host.g 0 * D.host.g 1)) :
    ∃ T : CoreJ D, LawsJ T ∧ ∀ j, InR D j → ∀ e, ∃ (Y : Deep T.toCore j) (o : ℝ), Y.Good e o ∧ Y.Match ∧
      Y.d.l₂.M = D.host.g 0 * D.host.g 1 * 15 ^ e ∧ ¬ Y.Pull 1 0 := by
  obtain ⟨T, hT, -⟩ := (GlobalTheory.Member.CoreExist.exists_core D hO hZ hV).1
  obtain ⟨s, hs⟩ := Inhab.exists_root h
  refine ⟨T, hT, fun j hj e => ?_⟩
  obtain ⟨Y, o, h1, h2⟩ := Inhab.exists_good_match T hT j hj s hs h15 e
  exact ⟨Y, o, h1, h2, by rw [h1.lev.1.2.1, h1.pd, hT.pins.2.1.1],
    Inhab.not_pull_one_zero Y h1 (Inhab.rank_pos T.toCore hT.pins j hj)⟩
end GlobalTheory.CovTop.Model
