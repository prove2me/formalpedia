-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Topx1.vecw_ty_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:15:14.127753+00:00
-- url     : https://prove2.me/submissions/1d89107e-1e79-4a9a-b90b-c21e29e763d1

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_76.hex_77.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_rho_succ
import Theorems.hex_65.hex_eb.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_for_u_prime_ok
import Theorems.hex_2d.hex_0d.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_prime_for_u_ok
import Theorems.hex_d5.hex_2c.Thm_Formalism_FourierDecayAlt_P_Topx1_vecw_rho_bounds
import Theorems.hex_37.hex_a3.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_for_u_prime_lower
import Theorems.hex_4c.hex_c1.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_for_u_prime_upper
import Theorems.hex_e9.hex_bd.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_prime_for_u_lower
import Theorems.hex_12.hex_3d.Thm_Formalism_FourierDecayAlt_P_Topx1_parameters_u_prime_for_u_upper
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_ad.hex_e3.Thm_PI_StabSplit_UnipW_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
open Finset
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution {P : M.Par} (h : P.OK) (τ : M.Ty (parametersUForUPrime P)) (σ : M.Ty (parametersUPrimeForU P))
    (he : ∀ i ∈ Icc 1 (P.k - 1), M.rho (parametersUForUPrime P) τ i = M.rho (parametersUPrimeForU P) σ i) :
    ∃ ρ : M.Ty P, ∀ i ∈ Icc 1 (P.k - 1), M.rho P ρ i = M.rho (parametersUForUPrime P) τ i := by
  have key : ∀ j : Fin (P.k - 1), ∃ n : Fin (P.wid ((j : ℕ) + 1) + 1),
      P.lo ((j : ℕ) + 1) + ((n : ℕ) : ℝ) = M.rho (parametersUForUPrime P) τ ((j : ℕ) + 1) := by
    intro j
    have hj := j.isLt
    have hmem : (j : ℕ) + 1 ∈ Finset.Icc 1 (P.k - 1) := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have e1 := he _ hmem
    have t1 := typ_rho_succ (parametersUForUPrime P) τ j
    have t2 := typ_rho_succ (parametersUPrimeForU P) σ j
    have b1 := vecw_rho_bounds (parameters_u_for_u_prime_ok h) τ hmem
    have b2 := vecw_rho_bounds (parameters_u_prime_for_u_ok h) σ hmem
    have hlo1 : (parametersUForUPrime P).lo ((j : ℕ) + 1) = P.u ((j : ℕ) + 1 + 1) + 1 / 2 := parameters_u_for_u_prime_lower P _
    have hlo2 : (parametersUPrimeForU P).lo ((j : ℕ) + 1) = P.u' ((j : ℕ) + 1 + 1) + 1 / 2 := parameters_u_prime_for_u_lower P _
    have hhi1 : (parametersUForUPrime P).hi ((j : ℕ) + 1) = P.u ((j : ℕ) + 1) - 1 / 2 := parameters_u_for_u_prime_upper P _
    have hhi2 : (parametersUPrimeForU P).hi ((j : ℕ) + 1) = P.u' ((j : ℕ) + 1) - 1 / 2 := parameters_u_prime_for_u_upper P _
    have hPlo : P.lo ((j : ℕ) + 1) = max (P.u ((j : ℕ) + 1 + 1)) (P.u' ((j : ℕ) + 1 + 1)) + 1 / 2 := rfl
    have hPhi : P.hi ((j : ℕ) + 1) = min (P.u ((j : ℕ) + 1)) (P.u' ((j : ℕ) + 1)) - 1 / 2 := rfl
    have hx : M.rho (parametersUForUPrime P) τ ((j : ℕ) + 1) ≤ P.hi ((j : ℕ) + 1) := by
      rw [hPhi]
      rcases min_choice (P.u ((j : ℕ) + 1)) (P.u' ((j : ℕ) + 1)) with hm | hm <;> rw [hm] <;>
        linarith [b1.2, b2.2, e1, hhi1, hhi2]
    rcases le_total (P.u' ((j : ℕ) + 1 + 1)) (P.u ((j : ℕ) + 1 + 1)) with hc | hc
    · have hm : max (P.u ((j : ℕ) + 1 + 1)) (P.u' ((j : ℕ) + 1 + 1)) = P.u ((j : ℕ) + 1 + 1) := max_eq_left hc
      have ht : M.rho (parametersUForUPrime P) τ ((j : ℕ) + 1) = P.u ((j : ℕ) + 1 + 1) + 1 / 2 + ((τ j : ℕ) : ℝ) := by
        rw [t1, hlo1]
      refine ⟨⟨(τ j : ℕ), ?_⟩, ?_⟩
      · have hw : ((τ j : ℕ) : ℝ) ≤ P.hi ((j : ℕ) + 1) - P.lo ((j : ℕ) + 1) := by
          rw [hPlo, hm]
          linarith
        have hn : (τ j : ℕ) ≤ P.wid ((j : ℕ) + 1) := by
          first
          | exact Nat.le_floor hw
          | (unfold M.Par.wid; exact Nat.le_floor hw)
        omega
      · show P.lo ((j : ℕ) + 1) + ((τ j : ℕ) : ℝ) = _
        rw [hPlo, hm, ht]
    · have hm : max (P.u ((j : ℕ) + 1 + 1)) (P.u' ((j : ℕ) + 1 + 1)) = P.u' ((j : ℕ) + 1 + 1) := max_eq_right hc
      have ht : M.rho (parametersUPrimeForU P) σ ((j : ℕ) + 1) = P.u' ((j : ℕ) + 1 + 1) + 1 / 2 + ((σ j : ℕ) : ℝ) := by
        rw [t2, hlo2]
      refine ⟨⟨(σ j : ℕ), ?_⟩, ?_⟩
      · have hw : ((σ j : ℕ) : ℝ) ≤ P.hi ((j : ℕ) + 1) - P.lo ((j : ℕ) + 1) := by
          rw [hPlo, hm]
          linarith
        have hn : (σ j : ℕ) ≤ P.wid ((j : ℕ) + 1) := by
          first
          | exact Nat.le_floor hw
          | (unfold M.Par.wid; exact Nat.le_floor hw)
        omega
      · show P.lo ((j : ℕ) + 1) + ((σ j : ℕ) : ℝ) = _
        rw [hPlo, hm, e1, ht]
  choose f hf using key
  refine ⟨f, fun i hi => ?_⟩
  have hi' := Finset.mem_Icc.mp hi
  obtain ⟨j, rfl⟩ : ∃ j : Fin (P.k - 1), (j : ℕ) + 1 = i := ⟨⟨i - 1, by omega⟩, by show i - 1 + 1 = i; omega⟩
  rw [typ_rho_succ P f j, hf j]
end Formalism.FourierDecayAlt.P.Topx1
