-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PairMult.COU.genCOU2
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:52.845921+00:00
-- url     : https://prove2.me/submissions/7d6ca24b-1113-461e-aba2-f05118f9c908

import Mathlib
import Definitions.hex_35.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InjectiveWedgeHighestCoefficient
import Definitions.hex_55.hex_51.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AnnEqZeroOfDegreeZero
import Definitions.hex_49.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CreAnnApply
import Definitions.hex_ae.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BracketLeviModuleBoundaryPart
import Definitions.hex_65.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairMultiplicityGenericUnitary
import Theorems.hex_1a.hex_77.Thm_GlobalTheory_CompanionTheory_PairMult_COU_genCOU2_of
import Theorems.hex_85.hex_1d.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_lFq_bd
import Theorems.hex_b0.hex_20.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_lFq_rel
import Theorems.hex_ca.hex_88.Thm_GlobalTheory_CompanionTheory_PairMult_LeviQ_lFq_supp_deg
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open Finset
namespace GlobalTheory.CompanionTheory.PairMult
open GlobalTheory.CompanionTheory.PairMult.LeviQ
theorem leviRel : LeviRel := by
  intro n lev V _ _ E1 E2 hm hP x hx
  refine ⟨fun s p q hpq => ?_, fun p q r v hpq hrv => ?_⟩
  · obtain ⟨a, b⟩ := lFq_supp_deg (E1 := E1) (E2 := E2) hx s hpq
    exact ⟨a, b, lFq_bd hP hm hx s hpq⟩
  · have R := fun s t => lFq_rel hP hm hx s t hpq hrv
    have tt := R true true
    have tf := R true false
    have ft := R false true
    have ff := R false false
    simp only [beq_self_eq_true, Bool.true_beq, Bool.false_beq, Bool.not_true, Bool.not_false,
      beq_iff_eq] at tt tf ft ff
    simp only [c1, c2, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply, map_smul, map_add, map_sub]
    refine ⟨?_, ?_, ?_⟩
    · split_ifs at tt tf ft ff ⊢ <;>
        linear_combination (norm := module) (1 / 4 : ℂ) • tt + (1 / 4 : ℂ) • tf + (1 / 4 : ℂ) • ft + (1 / 4 : ℂ) • ff
    · split_ifs at tt tf ft ff ⊢ <;>
        linear_combination (norm := module) (1 / 4 : ℂ) • tt - (1 / 4 : ℂ) • tf - (1 / 4 : ℂ) • ft + (1 / 4 : ℂ) • ff
    · split_ifs at tt tf ft ff <;>
        linear_combination (norm := module) (1 / 4 : ℂ) • tt - (1 / 4 : ℂ) • tf + (1 / 4 : ℂ) • ft - (1 / 4 : ℂ) • ff
end GlobalTheory.CompanionTheory.PairMult
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairMult GlobalTheory.CompanionTheory.PairMult.COU
open GlobalTheory.CompanionTheory.PairMult
open CompanionTheory.D.LK (Pos key)
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
theorem solution : GenCOU2 := by
  exact genCOU2_of GlobalTheory.CompanionTheory.PairMult.leviRel
