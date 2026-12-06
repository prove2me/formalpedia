-- Prove2me | solution 1 for GlobalTheory.ExpDef.exists_exp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:36:45.350853+00:00
-- url     : https://prove2.me/submissions/88b60ad0-354f-4302-aaf0-ea506a54af75

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_89.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormUnitPowSubOne
import Definitions.hex_42.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFontaineThetaOnAinfStatement
import Definitions.hex_2a.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamFilQuotientXiPowerAinfStatement
import Definitions.hex_e0.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TateInvariantsCyclotomicTwistStatement
import Definitions.hex_8d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicTwistCocycleCoboundaryStatement
import Definitions.hex_42.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H1BallCocycleLogCyclotomicStatement
import Definitions.hex_fe.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyThetaOnBdRPlusPeriodDataStatement
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DualExponentialExistsUniqueCyclotomicLevel
import Theorems.hex_fa.hex_15.Thm_GlobalTheory_ExpDef_H1_spanned_by_log_cyclotomic
import Theorems.hex_7a.hex_20.Thm_GlobalTheory_ExpDef_act_mem
import Theorems.hex_74.hex_cd.Thm_GlobalTheory_ExpDef_descend
import Theorems.hex_98.hex_e5.Thm_GlobalTheory_ExpDef_fl_anti
import Theorems.hex_6c.hex_63.Thm_GlobalTheory_ExpDef_fl_pow
import Theorems.hex_31.hex_2d.Thm_GlobalTheory_ExpDef_fl_succ
import Theorems.hex_ee.hex_90.Thm_GlobalTheory_ExpDef_graded
import Theorems.hex_c3.hex_77.Thm_GlobalTheory_ExpDef_mul_mem_deRhamPeriodFiltration_of_mem_zero
import Theorems.hex_21.hex_a2.Thm_GlobalTheory_ExpDef_om_mem
import Theorems.hex_b9.hex_6f.Thm_GlobalTheory_ExpDef_q_mem
import Theorems.hex_72.hex_b2.Thm_GlobalTheory_ExpDef_th_q
import Theorems.hex_d3.hex_9e.Thm_GlobalTheory_ExpDef_th_sub
import Theorems.hex_a7.hex_91.Thm_GlobalTheory_ExpDef_tw_act
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExpDef
open Formalism Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation GlobalTheory.Cyc Filter Topology
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l}
variable {AI : LocAinf l P} (T : LocTied l P AI) (J : ThetaL P AI) (K : FinExt l) {s : ℕ} (hs : Lev l s)
include T J hs
theorem solution {e : ℕ} {z : GQ l → ℚ_[l]}
    (hz : CocOn (Gj K s) (fun σ y => ((P.χQ σ ^ (-(e : ℤ)) : ℚ_[l]ˣ) : ℚ_[l]) * y) Set.univ z) :
    ∃ α ∈ Ks K s, ∃ b ∈ Fl P 0, ∀ σ ∈ Gj K s,
      qB P (z σ) - qB P (logZl l (P.χQ σ)) * (algebraMap (Om l) P.R.BdR α * tt P ^ e) -
        (cB P (-(e : ℤ)) σ * P.actQdR σ b - b) ∈ Fl P ((e : ℤ) + 1) := by
  obtain ⟨b, hb, h⟩ := descend T J K hs hz e le_rfl
  obtain ⟨y, hy, hc⟩ := graded T J K hz e hb h
  obtain ⟨α, hα, β, hβ⟩ := H1_spanned_by_log_cyclotomic ⟨AI.actC_ext, AI.actC_norm⟩ P.χQ_cyc K hs (by simpa [chiC] using hc)
  obtain ⟨x, hx, rfl⟩ := J.θ_onto β
  refine ⟨α, hα, b + tt P ^ e * x, add_mem hb (fl_anti e ((fl_pow J 0 e _).2 ⟨x, hx, rfl⟩)),
    fun σ hσ => ?_⟩
  have h1 := act_mem σ hx
  have h3 := mul_mem_deRhamPeriodFiltration_of_mem_zero (q_mem (logZl l (P.χQ σ))) (om_mem (P := P) α)
  have h2 := (fl_succ J e (sub_mem (sub_mem (hy σ hσ).1 h3) (sub_mem h1 hx))).2 (by
    rw [th_sub J (sub_mem (hy σ hσ).1 h3) (sub_mem h1 hx), th_sub J h1 hx, th_sub J (hy σ hσ).1 h3,
      th_q J _ (om_mem α), J.θ_Om, J.θ_act σ x hx, hβ σ hσ]
    ring)
  convert h2 using 1
  rw [map_add, mul_add, tw_act, mul_sub, mul_sub, ← (hy σ hσ).2, sub_self]
  simp only [cB, zpow_zero, Units.val_one, map_one]
  ring
