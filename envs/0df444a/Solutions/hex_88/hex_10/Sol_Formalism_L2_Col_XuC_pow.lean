-- Prove2me | solution 1 for Formalism.L2.Col.XuC_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:04:22.248968+00:00
-- url     : https://prove2.me/submissions/5a3791c6-3493-4de7-a537-68e863c5567a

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
import Theorems.hex_bb.hex_d1.Thm_Formalism_L2_Col_DstarC_pos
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
variable {X : Fields} {Pr : Primes X} {R : Ranks}
variable (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) {dsig : X.Tau → ℝ} (hd : ∀ τ, 0 < dsig τ) (u : Pr.Word) :
    XuC W Ch dsig u ^ (X.f * R.k) = DstarC Pr R dsig / dstarC W Ch u := by
  have hf : (X.f : ℝ) ≠ 0 := by
    have : 0 < X.f := by
      rw [Fields.f, hX.card_Tau]
      exact Module.finrank_pos
    exact_mod_cast this.ne'
  have hk : (R.k : ℝ) ≠ 0 := by
    have := R.m_add_three_le_k
    exact_mod_cast (show R.k ≠ 0 by omega)
  have hx := (div_pos (DstarC_pos (Pr := Pr) (R := R) hX hd) (dstarC_pos W Ch hX u)).le
  unfold XuC
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  have : (1 : ℝ) / ((X.f : ℝ) * R.k) * ((X.f * R.k : ℕ) : ℝ) = 1 := by
    push_cast
    field_simp
  rw [this, Real.rpow_one]
end Formalism.L2.Col
