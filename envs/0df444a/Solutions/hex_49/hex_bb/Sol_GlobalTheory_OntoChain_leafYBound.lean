-- Prove2me | solution 1 for GlobalTheory.OntoChain.leafYBound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:08:05.392564+00:00
-- url     : https://prove2.me/submissions/056097ae-251a-491c-b351-554ebd8a39c9

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_ce.hex_7c.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ONLeaves
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_64.hex_09.Def_Formalism_LocalRingCardinality_DataParams
import Definitions.hex_e9.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LiftWeightComplexPointEqTwist
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Module
open GlobalTheory GlobalTheory.OntoChain
open Formalism.BasicNotions Formalism.DivisionValues Formalism.EigenvalueLevelCeiling Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Cx
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] (R : RealDat D A Ks) (F : Face D A)
variable (c : OnConst) (a : ChainArgs D.what₂.LL (Fin D.R.m) R.nW)
variable {R F}
variable {s : ℕ}
namespace GlobalTheory.OntoChain
theorem _root_.solution {L : SizeData₂ D} (Q : ParameterChoice' D L) : LeafYBound (onOf R F c a) := by
  show 2 * (D.R.f : ℝ) / (((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) - 1) ≤ 1 / (4 * ((D.R.f : ℝ) * D.R.k) ^ 3)
  obtain ⟨Y, hY, -, -, hg⟩ := Q.g_Y
  have hb : (2 : ℝ) ≤ L.sc.b := by
    have h1 : (1 : ℝ) ≤ L.sc.L := Real.one_le_rpow L.sc.one_lt_alt.le L.sc.eps_pos.le
    have h2 := Real.add_one_le_exp L.sc.L
    unfold Scale.b
    linarith
  have hfk : (D.R.f : ℝ) ≤ D.R.k := by exact_mod_cast D.R.f_le_k
  have hf : (1 : ℝ) ≤ D.R.f := by
    have : 0 < D.R.f := by unfold Ranks.f Ranks.n; positivity
    exact_mod_cast this
  have hk : (1 : ℝ) ≤ D.R.k := hf.trans hfk
  have hmin : Y ≤ ((min (D.host.g 0) (D.host.g 1) : ℕ) : ℝ) := by
    rw [Nat.cast_min]
    exact le_min (hg 0).1 (hg 1).1
  have h1 : ((D.R.k : ℝ) * 2) ^ 8 ≤ ((D.R.k : ℝ) * L.sc.b) ^ 8 := by gcongr
  have h2 : (D.R.f : ℝ) ^ 4 * (D.R.k : ℝ) ^ 3 ≤ (D.R.k : ℝ) ^ 8 := by
    calc (D.R.f : ℝ) ^ 4 * (D.R.k : ℝ) ^ 3 ≤ (D.R.k : ℝ) ^ 4 * (D.R.k : ℝ) ^ 4 := by gcongr; norm_num
      _ = _ := by ring
  have h3 : (1 : ℝ) ≤ (D.R.k : ℝ) ^ 8 := one_le_pow₀ hk
  rw [div_le_div_iff₀ (by nlinarith) (by positivity)]
  nlinarith
end GlobalTheory.OntoChain
