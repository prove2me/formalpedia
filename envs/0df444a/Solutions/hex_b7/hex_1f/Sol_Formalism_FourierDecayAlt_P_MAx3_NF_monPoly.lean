-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.NF.monPoly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:02:49.46185+00:00
-- url     : https://prove2.me/submissions/c4649d6a-f5a2-4a04-89f1-748791c6d2a8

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
import Theorems.hex_65.hex_90.Thm_Formalism_FourierDecayAlt_P_MAx3_G_apply_matrix_smooth
import Theorems.hex_64.hex_13.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_apply_matrix_linear
import Theorems.hex_14.hex_67.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_monL_congr
import Theorems.hex_69.hex_54.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_cast_pair
import Theorems.hex_b1.hex_12.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_apply_matrix_cast
import Theorems.hex_00.hex_4e.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_la_poly
import Theorems.hex_a8.hex_87.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_lb_poly
import Theorems.hex_57.hex_ff.Thm_Formalism_FourierDecayAlt_P_MAx3_NF_apply_matrix_polynomial
import Theorems.hex_63.hex_71.Thm_Formalism_FourierDecayAlt_P_MAx1_D5_Lead_succ
import Theorems.hex_6b.hex_ce.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_succ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.NF
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.MAx1.An Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable (P : M.Par) (l : ℕ) (L : LevelData (A P (DQ P)) P.r)
namespace Formalism.FourierDecayAlt.P.MAx3.NF
theorem _root_.solution (u : Qp P.r P.TT → M.Ty P → ℂ) (hu : ∀ π, (fun q => u q π) ∈ smSub P.r P.TT) :
    ∀ N : ℕ, ∃ c : (Fin N → Fin (P.r + 1 + 1)) → Qp P.r P.TT → Iota P N → ℂ,
      (∀ κ i, (fun q => c κ q i) ∈ smSub P.r P.TT) ∧
      ∀ (y : Fin N → ℝ) (q : Qp P.r P.TT) (i : Iota P N),
        monL P L u 0 (List.ofFn y) q (cast (iota_len P N y) i) =
          ∑ κ : Fin N → Fin (P.r + 1 + 1), ((∏ a, (y a) ^ (κ a : ℕ) : ℝ) : ℂ) * c κ q i
  | 0 => by
    refine ⟨fun _ => u, fun _ i => hu i, fun y q i => ?_⟩
    have e : List.ofFn y = [] := List.ofFn_zero
    rw [monL_congr P L u 0 e (iota_len P 0 y) rfl q i]
    show u q i = _
    rw [Fintype.sum_unique]
    simp
  | N + 1 => by
    obtain ⟨c', hc'm, hc'⟩ := solution u hu N
    obtain ⟨α, hα⟩ := la_poly P L
    obtain ⟨β, hβ⟩ := lb_poly P L
    let γ : Bool → ℕ → A P (DQ P) := fun b k => if b then β k else α k
    refine ⟨fun κ q bi => wordModuleApply P (io (γ bi.1 (κ 0 : ℕ))) (c' (Fin.tail κ)) q bi.2,
      fun κ bi => G.apply_matrix_smooth P _ _ _, fun y q i => ?_⟩
    have e : List.ofFn y = y 0 :: List.ofFn (fun a => y a.succ) := List.ofFn_succ
    have hlen : N = (List.ofFn (fun a => y a.succ)).length := (List.length_ofFn).symm
    have h2 : Iota P (N + 1) = Iota P (y 0 :: List.ofFn (fun a => y a.succ)).length :=
      congrArg (Iota P) (congrArg (· + 1) hlen)
    have h' : Iota P N = Iota P (List.ofFn fun a => y a.succ).length := iota_len P N (fun a => y a.succ)
    rw [monL_congr P L u 0 e (iota_len P (N + 1) y) h2 q i, cast_pair P hlen h2 h' i]
    show wordModuleApply P (io (if i.1 then lb L ((y 0 : ℂ) + ((0 : ℝ) : ℂ)) else la L ((y 0 : ℂ) + ((0 : ℝ) : ℂ))))
      (monL P L u 0 (List.ofFn fun a => y a.succ)) q (cast h' i.2) = _
    rw [← apply_matrix_cast P hlen _ _ h' q i.2]
    rw [show (fun q k => monL P L u 0 (List.ofFn fun a => y a.succ) q (cast h' k)) =
        fun q k => ∑ κ' : Fin N → Fin (P.r + 1 + 1), ((∏ a, (y a.succ) ^ (κ' a : ℕ) : ℝ) : ℂ) * c' κ' q k from
      funext fun q => funext fun k => hc' (fun a => y a.succ) q k]
    rw [apply_matrix_linear P Finset.univ _ _ c' hc'm q i.2]
    rcases i with ⟨b, i1⟩
    dsimp only
    have hx : (if b then lb L ((y 0 : ℂ) + ((0 : ℝ) : ℂ)) else la L ((y 0 : ℂ) + ((0 : ℝ) : ℂ))) =
        ∑ k ∈ Finset.range (P.r + 1 + 1), ((y 0 : ℝ) : ℂ) ^ k • γ b k := by
      cases b
      · simp only [Bool.false_eq_true, if_false, γ, Complex.ofReal_zero, add_zero]; exact hα _
      · simp only [if_true, γ, Complex.ofReal_zero, add_zero]; exact hβ _
    rw [hx]
    simp only [apply_matrix_polynomial]
    simp only [Finset.sum_range]
    conv_rhs => rw [← (Fin.consEquiv (fun _ => Fin (P.r + 1 + 1))).sum_comp]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun κ' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hc0 : (Fin.consEquiv (fun _ => Fin (P.r + 1 + 1))) (m, κ') = Fin.cons m κ' := rfl
    rw [hc0, Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ, Fin.tail_cons]
    push_cast
    ring
end Formalism.FourierDecayAlt.P.MAx3.NF
