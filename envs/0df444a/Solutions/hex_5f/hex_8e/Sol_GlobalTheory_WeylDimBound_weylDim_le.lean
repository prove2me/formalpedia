-- Prove2me | solution 1 for GlobalTheory.WeylDimBound.weylDim_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:59:59.920075+00:00
-- url     : https://prove2.me/submissions/4ed201fe-5842-4071-802c-999b20526462

import Mathlib
import Definitions.hex_f3.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsAdelicOne
import Definitions.hex_07.hex_07.Def_Formalism_LocalToGlobal_CMDeterminantIdeals_StatementG
import Definitions.hex_be.hex_bc.Def_Formalism_PolynomialDimension_WeylDim
import Definitions.hex_3f.hex_c3.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_PbSmithLam
import Definitions.hex_52.hex_c6.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_WeylDimShift
import Definitions.hex_12.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DualWeylDimFormulaDualityBound
import Theorems.hex_41.hex_44.Thm_GlobalTheory_WeylDimBound_prod_ite_lt
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution (n : ℕ) (la : Fin n → ℕ) (hla : Antitone la) (w : ℤ) :
    ((Formalism.CountingSumsFrames.weylDim n (fun i => (la i : ℤ)) : ℚ) : ℝ) ≤ ((∑ i, |((la i : ℤ) : ℝ) - w|) + 1) ^ n.choose 2 := by
  set S := ∑ i, |((la i : ℤ) : ℝ) - w| with hS
  have hcast : ((Formalism.CountingSumsFrames.weylDim n (fun i => (la i : ℤ)) : ℚ) : ℝ) = ∏ i : Fin n, ∏ j : Fin n,
      (if i < j then (((la i : ℝ) - la j) + ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) / (((j : ℕ) : ℝ) - ((i : ℕ) : ℝ)) else 1) := by
    unfold Formalism.CountingSumsFrames.weylDim
    rw [Rat.cast_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [Rat.cast_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    split_ifs <;> push_cast <;> ring
  have hpair : ∀ i j : Fin n, i ≠ j → |((la i : ℤ) : ℝ) - w| + |((la j : ℤ) : ℝ) - w| ≤ S := by
    intro i j hij
    rw [← Finset.sum_pair (f := fun k => |((la k : ℤ) : ℝ) - w|) hij]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => abs_nonneg _
  rw [hcast, ← prod_ite_lt]
  refine Finset.prod_le_prod (fun i _ => Finset.prod_nonneg fun j _ => ?_)
    fun i _ => Finset.prod_le_prod (fun j _ => ?_) fun j _ => ?_
  · split_ifs with hij
    · have hd : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (Fin.lt_def.mp hij)
      have ha : (la j : ℝ) ≤ la i := by exact_mod_cast hla hij.le
      exact div_nonneg (by linarith) (by linarith)
    · exact zero_le_one
  · split_ifs with hij
    · have hd : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (Fin.lt_def.mp hij)
      have ha : (la j : ℝ) ≤ la i := by exact_mod_cast hla hij.le
      exact div_nonneg (by linarith) (by linarith)
    · exact zero_le_one
  · split_ifs with hij
    · have hd : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast (Fin.lt_def.mp hij)
      have ha : (la j : ℝ) ≤ la i := by exact_mod_cast hla hij.le
      have hp := hpair i j hij.ne
      have h1 := le_abs_self (((la i : ℤ) : ℝ) - w)
      have h2 := neg_abs_le (((la j : ℤ) : ℝ) - w)
      push_cast at hp h1 h2
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    · exact le_rfl
end GlobalTheory.WeylDimBound
