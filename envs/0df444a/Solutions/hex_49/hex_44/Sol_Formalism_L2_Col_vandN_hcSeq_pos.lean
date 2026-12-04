-- Prove2me | solution 1 for Formalism.L2.Col.vandN_hcSeq_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:14:14.434839+00:00
-- url     : https://prove2.me/submissions/cc705c7e-7393-47e6-8f32-83351cfedfdd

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
import Theorems.hex_c7.hex_c7.Thm_Formalism_L2_Col_dimC_pos
import Theorems.hex_3e.hex_b6.Thm_Formalism_L2_Col_dimC_eq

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
theorem _root_.solution (u : Pr.Word) (τ : X.Tau) (hw : WeylDim (W.lamTrue u 0 τ)) : 0 < vandN (hcSeq W u τ) R.k := by
  have h1 : 0 < dimC W u τ := by
    by_contra h0
    have h2 := dimC_pos W u
    rw [prod_eq_zero (mem_univ τ) (Nat.eq_zero_of_not_pos h0)] at h2
    exact lt_irrefl _ h2
  have h2 : (0 : ℝ) < dimVN (hcSeq W u τ) R.k := by
    rw [← dimC_eq W u τ hw]
    exact_mod_cast h1
  unfold dimVN at h2
  have h3 : (0 : ℝ) < ∏ i ∈ range R.k, ((i.factorial : ℕ) : ℝ) :=
    prod_pos fun i _ => by exact_mod_cast i.factorial_pos
  exact (div_pos_iff_of_pos_right h3).mp h2
end Formalism.L2.Col
