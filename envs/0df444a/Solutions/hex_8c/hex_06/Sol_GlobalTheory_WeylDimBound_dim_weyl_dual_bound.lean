-- Prove2me | solution 1 for GlobalTheory.WeylDimBound.dim_weyl_dual_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:40.251478+00:00
-- url     : https://prove2.me/submissions/106c12cc-0bc6-4368-80fa-5f5d999a2790

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_12.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBound
import Theorems.hex_44.hex_96.Thm_GlobalTheory_WeylDimBound_dim_eq_weylDim
import Theorems.hex_43.hex_50.Thm_GlobalTheory_WeylDimBound_dim_dual
import Theorems.hex_5f.hex_8e.Thm_GlobalTheory_WeylDimBound_weylDim_le
import Theorems.hex_63.hex_81.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_HStrip_rev
import Theorems.hex_f5.hex_cd.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_Interl_rev


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.DefPt MvPolynomial
open scoped Matrix
open GlobalTheory GlobalTheory.WeylDimBound
namespace GlobalTheory.WeylDimBound
theorem _root_.solution : ∀ (n : ℕ) (la : Fin n → ℕ), Antitone la →
    (dim la : ℚ) = Formalism.CountingSumsFrames.weylDim n (fun i => (la i : ℤ)) ∧
      (∀ s : ℕ, (∀ i, la i ≤ s) → dim (fun i => s - la (Fin.rev i)) = dim la) ∧
      ∀ w : ℤ, (dim la : ℝ) ≤ ((∑ i, |((la i : ℤ) : ℝ) - w|) + 1) ^ n.choose 2 := by
  intro n la hla
  refine ⟨dim_eq_weylDim n la hla, fun s hs => dim_dual n la hla s hs, fun w => ?_⟩
  have h : (dim la : ℝ) = ((dim la : ℚ) : ℝ) := (Rat.cast_natCast _).symm
  rw [h, dim_eq_weylDim n la hla]
  exact weylDim_le n la hla w
end GlobalTheory.WeylDimBound
