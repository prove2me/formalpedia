-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.R.csR_flip
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T13:06:35.647282+00:00
-- url     : https://prove2.me/submissions/bfa0c361-6170-40de-9b52-cab4b5b4d11c

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_7c.hex_c8.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_bounds
import Theorems.hex_56.hex_09.Thm_Formalism_FourierDecayAlt_P_MAx3_R_psR_bounds
import Theorems.hex_27.hex_1b.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_congr
import Theorems.hex_ef.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_congr
import Theorems.hex_66.hex_57.Thm_Formalism_FourierDecayAlt_P_MAx3_R_csR_pos
import Theorems.hex_b7.hex_11.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phR_flip
import Theorems.hex_8d.hex_34.Thm_Formalism_FourierDecayAlt_P_MAx3_R_phi_bounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.R
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.Wd
noncomputable section
variable {S : Type} [Fintype S] [DecidableEq S]
namespace Formalism.FourierDecayAlt.P.MAx3.R
theorem _root_.solution (x0R q0R : ℝ → ℝ) (L : ℝ) (hL : 2 ≤ L) (la : Letter ℂ S) (e e' : Ix S)
    (he : ∀ x, x ≠ la.intersection_update_fsHerm_neg_one → e x = e' x) (hea : e la.intersection_update_fsHerm_neg_one = 0) (he'a : e' la.intersection_update_fsHerm_neg_one ≠ 0) :
    ∀ (v : List (Letter ℂ S)), (v.map Letter.intersection_update_fsHerm_neg_one).Nodup → la ∈ v →
    v.Pairwise (fun b c => L ≤ b.pt.re - c.pt.re) →
    (∀ b ∈ v, 0 < x0R b.pt.re ∧ 0 < x0R (b.pt.re + 1) ∧ 0 < q0R b.pt.re) →
    csR x0R q0R v e ≤ csR x0R q0R v e' * (q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1))) *
      ((1 + 2 / L) * (1 + 1 / L)) ^ v.length
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | b :: v, hnd, h, hp, hpos => by
    have hnd' := hnd
    rw [List.map_cons, List.nodup_cons] at hnd'
    have hp' := hp
    rw [List.pairwise_cons] at hp'
    have hposv : ∀ c ∈ v, 0 < x0R c.pt.re ∧ 0 < x0R (c.pt.re + 1) ∧ 0 < q0R c.pt.re :=
      fun c hc => hpos c (List.mem_cons_of_mem _ hc)
    have hK1 : 1 ≤ (1 + 2 / L) * (1 + 1 / L) := by
      have : 0 ≤ 2 / L := by positivity
      have : 0 ≤ 1 / L := by positivity
      nlinarith
    have hKpos : 0 < (1 + 2 / L) * (1 + 1 / L) := by linarith
    have hcs' := csR_pos x0R q0R L hL v e' hp'.2 hposv
    obtain ⟨hb1, hb2, hb3⟩ := hpos b List.mem_cons_self
    simp only [csR, List.length_cons]
    rcases List.mem_cons.1 h with rfl | h'
    · have hv : ∀ c ∈ v, e c.intersection_update_fsHerm_neg_one = e' c.intersection_update_fsHerm_neg_one := fun c hc => he _ (fun e0 => hnd'.1 (e0 ▸ List.mem_map_of_mem hc))
      rw [csR_congr x0R q0R v e e' hv, if_pos hea, if_neg he'a]
      simp only [xsR, qwR]
      rw [phR_congr v e e' hv]
      have hph0 := (phR_bounds L hL v e' la.pt.re fun c hc => hp'.1 c hc)
      have hph1 := (phR_bounds L hL v e' (la.pt.re + 1) fun c hc => by have := hp'.1 c hc; linarith)
      have hps := (psR_bounds L hL v la.pt.re fun c hc => hp'.1 c hc)
      have hKn : (1 + 1 / L) ^ v.length ≤ ((1 + 2 / L) * (1 + 1 / L)) ^ (v.length + 1) := by
        calc (1 + 1 / L) ^ v.length ≤ ((1 + 2 / L) * (1 + 1 / L)) ^ v.length := by
              apply pow_le_pow_left₀ (by positivity)
              have : 0 ≤ 2 / L := by positivity
              have : 0 ≤ 1 / L := by positivity
              nlinarith
          _ ≤ ((1 + 2 / L) * (1 + 1 / L)) ^ (v.length + 1) := pow_le_pow_right₀ hK1 (Nat.le_succ _)
      have key : psR v la.pt.re / phR v e' (la.pt.re + 1) ≤
          phR v e' la.pt.re * ((1 + 2 / L) * (1 + 1 / L)) ^ (v.length + 1) := by
        calc psR v la.pt.re / phR v e' (la.pt.re + 1) ≤ psR v la.pt.re := div_le_self (by linarith [hps.1]) hph1.1
          _ ≤ ((1 + 2 / L) * (1 + 1 / L)) ^ (v.length + 1) := hps.2.trans hKn
          _ ≤ phR v e' la.pt.re * ((1 + 2 / L) * (1 + 1 / L)) ^ (v.length + 1) :=
              le_mul_of_one_le_left (by positivity) hph0.1
      have e1 : csR x0R q0R v e' * (q0R la.pt.re * psR v la.pt.re / (x0R (la.pt.re + 1) * phR v e' (la.pt.re + 1))) =
          csR x0R q0R v e' * (q0R la.pt.re / x0R (la.pt.re + 1)) * (psR v la.pt.re / phR v e' (la.pt.re + 1)) := by
        field_simp
      have e2 : csR x0R q0R v e' * (x0R la.pt.re * phR v e' la.pt.re) * (q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1))) *
          ((1 + 2 / L) * (1 + 1 / L)) ^ (v.length + 1) =
          csR x0R q0R v e' * (q0R la.pt.re / x0R (la.pt.re + 1)) *
            (phR v e' la.pt.re * ((1 + 2 / L) * (1 + 1 / L)) ^ (v.length + 1)) := by
        field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_left key (by positivity)
    · have hb : b.intersection_update_fsHerm_neg_one ≠ la.intersection_update_fsHerm_neg_one := fun e0 => hnd'.1 (e0 ▸ List.mem_map_of_mem h')
      have ih := solution x0R q0R L hL la e e' he hea he'a v hnd'.2 h' hp'.2 hposv
      have hba : L ≤ b.pt.re - la.pt.re := hp'.1 la h'
      have hφ0 := phi_bounds L (b.pt.re - la.pt.re) hL hba
      have hφ1 := phi_bounds L (b.pt.re + 1 - la.pt.re) hL (by linarith)
      have hflip0 := phR_flip la e e' he hea he'a b.pt.re v hnd'.2 h'
      have hflip1 := phR_flip la e e' he hea he'a (b.pt.re + 1) v hnd'.2 h'
      have hph0 := (phR_bounds L hL v e' b.pt.re fun c hc => hp'.1 c hc)
      have hph1 := (phR_bounds L hL v e' (b.pt.re + 1) fun c hc => by have := hp'.1 c hc; linarith)
      have hps := (psR_bounds L hL v b.pt.re fun c hc => hp'.1 c hc)
      rw [he _ hb]
      have hcse : 0 ≤ csR x0R q0R v e := (csR_pos x0R q0R L hL v e hp'.2 hposv).le
      have hF : (if e' b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0R v e (b.pt.re + 1) else xsR x0R v e b.pt.re) ≤
          (if e' b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0R v e' (b.pt.re + 1) else xsR x0R v e' b.pt.re) *
            ((1 + 2 / L) * (1 + 1 / L)) := by
        simp only [xsR, qwR]
        rw [hflip0, hflip1]
        split_ifs
        · have hA : 0 < q0R b.pt.re * psR v b.pt.re := mul_pos hb3 (by linarith [hps.1])
          have hB : 0 < x0R (b.pt.re + 1) * phR v e' (b.pt.re + 1) := mul_pos hb2 (by linarith [hph1.1])
          calc q0R b.pt.re * psR v b.pt.re / (x0R (b.pt.re + 1) * (phR v e' (b.pt.re + 1) *
                ((b.pt.re + 1 - la.pt.re) / (b.pt.re + 1 - la.pt.re - 1))))
              ≤ q0R b.pt.re * psR v b.pt.re / (x0R (b.pt.re + 1) * phR v e' (b.pt.re + 1)) := by
                rw [← mul_assoc]
                apply div_le_div_of_nonneg_left hA.le hB
                exact le_mul_of_one_le_right hB.le hφ1.1
            _ ≤ q0R b.pt.re * psR v b.pt.re / (x0R (b.pt.re + 1) * phR v e' (b.pt.re + 1)) *
                ((1 + 2 / L) * (1 + 1 / L)) := le_mul_of_one_le_right (by positivity) hK1
        · have hA : 0 < x0R b.pt.re * phR v e' b.pt.re := mul_pos hb1 (by linarith [hph0.1])
          have : (1 + 2 / L) ≤ (1 + 2 / L) * (1 + 1 / L) := by
            have : 0 ≤ 1 / L := by positivity
            have : 0 ≤ 2 / L := by positivity
            nlinarith
          calc x0R b.pt.re * (phR v e' b.pt.re * ((b.pt.re - la.pt.re) / (b.pt.re - la.pt.re - 1)))
              = x0R b.pt.re * phR v e' b.pt.re * ((b.pt.re - la.pt.re) / (b.pt.re - la.pt.re - 1)) := by ring
            _ ≤ x0R b.pt.re * phR v e' b.pt.re * ((1 + 2 / L) * (1 + 1 / L)) :=
                mul_le_mul_of_nonneg_left (hφ0.2.trans this) hA.le
      have hFnn : 0 ≤ (if e' b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0R v e (b.pt.re + 1) else xsR x0R v e b.pt.re) := by
        simp only [xsR, qwR]
        rw [hflip0, hflip1]
        split_ifs
        · apply div_nonneg (mul_nonneg hb3.le (by linarith [hps.1]))
          exact mul_nonneg hb2.le (mul_nonneg (by linarith [hph1.1]) (by linarith [hφ1.1]))
        · exact mul_nonneg hb1.le (mul_nonneg (by linarith [hph0.1]) (by linarith [hφ0.1]))
      calc csR x0R q0R v e * (if e' b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0R v e (b.pt.re + 1) else xsR x0R v e b.pt.re)
          ≤ (csR x0R q0R v e' * (q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1))) *
              ((1 + 2 / L) * (1 + 1 / L)) ^ v.length) *
            ((if e' b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0R v e' (b.pt.re + 1) else xsR x0R v e' b.pt.re) *
              ((1 + 2 / L) * (1 + 1 / L))) := mul_le_mul ih hF hFnn (by
                have hla := hpos la (List.mem_cons_of_mem _ h')
                have : 0 < q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1)) :=
                  div_pos hla.2.2 (mul_pos hla.1 hla.2.1)
                positivity)
        _ = csR x0R q0R v e' * (if e' b.intersection_update_fsHerm_neg_one = 0 then qwR q0R v b.pt.re / xsR x0R v e' (b.pt.re + 1)
              else xsR x0R v e' b.pt.re) * (q0R la.pt.re / (x0R la.pt.re * x0R (la.pt.re + 1))) *
              ((1 + 2 / L) * (1 + 1 / L)) ^ (v.length + 1) := by ring
end Formalism.FourierDecayAlt.P.MAx3.R
