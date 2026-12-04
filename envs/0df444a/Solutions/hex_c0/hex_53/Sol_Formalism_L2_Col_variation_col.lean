-- Prove2me | solution 1 for Formalism.L2.Col.variation_col
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:21:42.166147+00:00
-- url     : https://prove2.me/submissions/387433bb-c253-446a-b0e3-deb441778046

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
import Theorems.hex_6e.hex_f9.Thm_Formalism_L2_Col_massk_pos
import Theorems.hex_7b.hex_ca.Thm_Formalism_L2_Col_IpiC_pos
import Theorems.hex_77.hex_dd.Thm_Formalism_L2_Col_dstarC_eq
import Theorems.hex_49.hex_44.Thm_Formalism_L2_Col_vandN_hcSeq_pos
import Theorems.hex_3c.hex_1b.Thm_Formalism_HermitianLattices_GenusMassVolumes_joint_variation_bound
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
theorem _root_.solution (hX : X.Ok) (hk : 1 ≤ R.k) (u u' : Pr.Word) (hw : ∀ τ, WeylDim (W.lamTrue u 0 τ))
    (hw' : ∀ τ, WeylDim (W.lamTrue u' 0 τ)) (Dstar V : ℝ) (hD : 0 < Dstar)
    (hV : ∀ τ, |Real.log (vandN (hcSeq W u τ) R.k) - Real.log (vandN (hcSeq W u' τ) R.k)| ≤ V) :
    |(1 / ((X.f : ℝ) * R.k)) * Real.log (Dstar / dstarC W Ch u) -
      (1 / ((X.f : ℝ) * R.k)) * Real.log (Dstar / dstarC W Ch u')| ≤ V / R.k := by
  have hf : 1 ≤ X.f := by
    rw [Fields.f, hX.card_Tau]
    exact Module.finrank_pos
  let e : X.Tau ≃ Fin X.f := Fintype.equivFin X.Tau
  rw [dstarC_eq W Ch u hw e, dstarC_eq W Ch u' hw' e]
  refine Formalism.HermitianLattices.GenusMassVolumes.joint_variation_bound X.f R.k Dstar (massk X R) (IpiC Ch) V _ _ hf hk hD (massk_pos hX)
    (by exact_mod_cast IpiC_pos Ch) ?_
  intro ρ hρ
  unfold enumSeq
  rw [dif_pos hρ, dif_pos hρ]
  exact ⟨vandN_hcSeq_pos W u _ (hw _), vandN_hcSeq_pos W u' _ (hw' _), hV _⟩
end Formalism.L2.Col
