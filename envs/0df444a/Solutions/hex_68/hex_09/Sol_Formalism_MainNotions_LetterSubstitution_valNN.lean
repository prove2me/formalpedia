-- Prove2me | solution 1 for Formalism.MainNotions.LetterSubstitution.valNN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T09:48:15.070474+00:00
-- url     : https://prove2.me/submissions/2d039171-a01e-4cf7-9744-689a1c931bb9

import Definitions.hex_4e.hex_bc.Def_Formalism_SharpRestriction_GrowthBounds_PlaneCoefficients_RestPlOf
import Definitions.hex_44.hex_ac.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_LowestWeightCNonpos
import Definitions.hex_a4.hex_98.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_ValuationBoundDetPowerFactor
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_c5.hex_b5.Def_Formalism_SharpRestriction_GrowthBounds_MonomialSupport_GeZSum
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ba.hex_74.Thm_Formalism_MainNotions_G_GLWeightTheory_flt_valS_mul_ge
import Theorems.hex_ee.hex_90.Thm_Formalism_MainNotions_G_GLWeightTheory_mul_valS_add
import Theorems.hex_e4.hex_cf.Thm_Formalism_MainNotions_G_Joints_HomD_add
import Theorems.hex_fa.hex_5b.Thm_Formalism_MainNotions_G_Joints_StandardMonomialSpace_SuppIn_add
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_e7.hex_a4.Thm_Formalism_MainNotions_Proposition5Numerics_valS_C_nnR
import Theorems.hex_b4.hex_33.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G1_flt_valS_mul_ge
import Theorems.hex_7a.hex_f2.Thm_Formalism_MainNotions_TestSideWords_TwistedFiltration_G2_valS_X_mul_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.LetterSubstitution
open Formalism.MainNotions.G Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideWords Formalism.MainNotions.Proposition5Numerics Formalism.MainNotions.PairMembershipBlocks
namespace Formalism.MainNotions.LetterSubstitution
theorem _root_.solution : ValNN := by
  intro R _ _ ι n _ LL S F hF
  let Good : Set (ι × Fin n) := {v | v.1 ∈ S → LL.vec v.1 = true}
  have hmem : F ∈ supported R Good := by
    rw [mem_supported]
    intro v hv
    exact hF v (Finset.mem_coe.1 hv)
  clear hF
  rw [supported_eq_adjoin_X] at hmem
  induction hmem using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨v, hv, rfl⟩ := hx
    have h1 := Formalism.MainNotions.TestSideWords.TwistedFiltration.G2.valS_X_mul_of LL S (1 : MvPolynomial (ι × Fin n) R) v hv
    rw [mul_one] at h1
    refine le_trans ?_ h1
    have := valS_C_nnR (n := n) LL S (1 : R)
    rwa [C_1] at this
  | algebraMap c =>
    exact valS_C_nnR LL S c
  | add x y _ _ hx hy =>
    exact le_trans (le_min hx hy) (Formalism.MainNotions.G.GLWeightTheory.mul_valS_add LL S x y)
  | mul x y _ _ hx hy =>
    exact le_trans (add_nonneg hx hy) (Formalism.MainNotions.G.GLWeightTheory.flt_valS_mul_ge LL S x y)
end Formalism.MainNotions.LetterSubstitution
