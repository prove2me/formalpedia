-- Prove2me | solution 1 for Formalism.L2.Col.level_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T12:10:54.450104+00:00
-- url     : https://prove2.me/submissions/5108ac2e-5995-4025-90d2-0f5f42cd23d1

import Mathlib
import Definitions.hex_4a.hex_f4.Def_Formalism_LocalToGlobal_Columns_ColFormsLemmas
import Definitions.hex_16.hex_90.Def_Formalism_LocalToGlobal_Columns_LevGCount
import Definitions.hex_eb.hex_6b.Def_Formalism_LocalToGlobal_Columns_AlgebraMapMemMaximalIdealPowIff
import Definitions.hex_c0.hex_d7.Def_Formalism_LocalToGlobal_Columns_Inputs
import Definitions.hex_e3.hex_ba.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_DimensionMassJointBound
import Definitions.hex_df.hex_fe.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_OneAddInvPowLeExpOne
import Definitions.hex_cf.hex_07.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_FactorialProductRearrangement
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_87.hex_76.Def_Formalism_HermitianLattices_FinalMass
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Theorems.hex_3f.hex_00.Thm_Formalism_L2_Col_dstarC_pos__3f00d8
import Theorems.hex_ac.hex_cc.Thm_Formalism_L2_Col_finrank_MfV_eq
import Theorems.hex_45.hex_e9.Thm_Formalism_HermitianLattices_GenusMassVolumes_mass_corollary
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
open Finset Formalism.LogVandermondeBounds.StandardLattice
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hbig : 2 * X.f * R.k < Pr.g 0 - 1) (hfk : X.f ≤ R.k) (u : Pr.Word)
    (Xu Γ Dstar lo hi : ℝ) (hXu : 0 < Xu) (hΓ : 1 ≤ Γ) (hD : 0 < Dstar)
    (hXD : Xu ^ (X.f * R.k) = Dstar / dstarC W Ch u)
    (hT1 : Xu * Γ ^ (-(2 : ℝ) / ((X.f : ℝ) * R.k)) ≤ Pr.T u)
    (hT2 : (Pr.T u : ℝ) ≤ Xu * Γ ^ (-(2 : ℝ) / ((X.f : ℝ) * R.k)) * (1 + 1 / ((X.f : ℝ) * R.k)))
    (hlo : lo ≤ Real.log Xu) (hhi : Real.log Xu ≤ hi) :
    Dstar * (Γ⁻¹) ^ 2 / 2 ≤ (finrank X.K (MfV W Ch u) : ℝ) ∧
      (finrank X.K (MfV W Ch u) : ℝ) ≤ Real.exp 1 * (Dstar * (Γ⁻¹) ^ 2) ∧
      Real.log (Pr.T u) ≤ hi + Real.log 2 ∧ lo - 2 * Real.log Γ / ((X.f : ℝ) * R.k) ≤ Real.log (Pr.T u) := by
  have hf : 1 ≤ X.f := by
    rw [Fields.f, hX.card_Tau]
    exact Module.finrank_pos
  have hk : 1 ≤ R.k := le_trans hf hfk
  have h2 : 2 * X.f ≤ 2 ^ R.k := by
    obtain ⟨j, hj⟩ : ∃ j, R.k = j + 1 := ⟨R.k - 1, by omega⟩
    have := Nat.lt_two_pow_self (n := j)
    rw [hj, pow_succ]
    omega
  exact Formalism.HermitianLattices.GenusMassVolumes.mass_corollary X.f R.k (Pr.T u) Xu Γ Dstar (dstarC W Ch u) _ lo hi hf hk h2
    (by exact_mod_cast (hPr.T_prime u).two_le) hXu hΓ hD (dstarC_pos W Ch hX u) hXD hT1 hT2
    (finrank_MfV_eq W Ch hX hPr hbig u) hlo hhi
end Formalism.L2.Col
