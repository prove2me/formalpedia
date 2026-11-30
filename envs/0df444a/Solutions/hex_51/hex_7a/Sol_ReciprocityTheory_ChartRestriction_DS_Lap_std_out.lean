-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.std_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:05:11.626375+00:00
-- url     : https://prove2.me/submissions/ae8a8ef5-6273-446d-85e1-7821f806642a

import Definitions.hex_66.hex_46.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_BesselIntegralSquareIntegrable
import Definitions.hex_77.hex_ab.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_UHMulInv
import Definitions.hex_bf.hex_4e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulVecFixOfSupp
import Definitions.hex_a9.hex_cf.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_SpectralGap_ContinuousBlkWConj
import Theorems.hex_67.hex_6e.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_Lap_mulVec_bvec_apply__37cad3b0d4ca
import Theorems.hex_f2.hex_e6.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_col_std
import Theorems.hex_ca.hex_d1.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_mulVec_fix_of_supp
import Theorems.hex_e7.hex_cd.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_Hpk_apply_blk_out
import Theorems.hex_93.hex_b2.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_StepA_Hpk_mulVec_mulVec
import Theorems.hex_0b.hex_52.Thm_UpperTheory_Reformulated_B_Qi20_mulVec_fix_of_supp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap
namespace ReciprocityTheory.ChartRestriction.DS.Lap
theorem _root_.solution {k r : ℕ} {y : Mat k r} (hy : y ∈ Formalism.QuantumDeterminants.UH (Formalism.QuantumDeterminants.Hpk k r))
    (hfix : ∀ j : Fin (2 * r + k + 1), ¬(r ≤ j.val ∧ j.val < r + k) → y *ᵥ Formalism.QuantumDeterminants.bvec j = Formalism.QuantumDeterminants.bvec j) :
    (∀ j : Fin (2 * r + k + 1), ¬(r ≤ j.val ∧ j.val < r + k) → ∀ i, y i j = if i = j then 1 else 0) ∧
      ∀ i : Fin (2 * r + k + 1), ¬(r ≤ i.val ∧ i.val < r + k) → ∀ j, y i j = if i = j then 1 else 0 := by
  have hcol : ∀ j : Fin (2 * r + k + 1), ¬(r ≤ j.val ∧ j.val < r + k) → ∀ i, y i j = if i = j then 1 else 0 :=
    fun j hj i => col_std (hfix j hj) i
  refine ⟨hcol, ?_⟩
  intro i hi j
  have hy' : yᴴ * Formalism.QuantumDeterminants.Hpk k r * y = Formalism.QuantumDeterminants.Hpk k r := hy
  set v := Formalism.QuantumDeterminants.Hpk k r *ᵥ Formalism.QuantumDeterminants.bvec i with hv
  have hyv : y *ᵥ v = v := by
    refine mulVec_fix_of_supp y v fun m hm => hcol m ?_
    intro hmB
    apply hm
    rw [hv, mulVec_bvec_apply']
    exact Hpk_apply_blk_out hmB hi
  have h2 : yᴴ *ᵥ (Formalism.QuantumDeterminants.Hpk k r *ᵥ v) = Formalism.QuantumDeterminants.Hpk k r *ᵥ v := by
    calc yᴴ *ᵥ (Formalism.QuantumDeterminants.Hpk k r *ᵥ v) = yᴴ *ᵥ (Formalism.QuantumDeterminants.Hpk k r *ᵥ (y *ᵥ v)) := by rw [hyv]
      _ = (yᴴ * Formalism.QuantumDeterminants.Hpk k r * y) *ᵥ v := by rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
      _ = _ := by rw [hy']
  have hHH : Formalism.QuantumDeterminants.Hpk k r *ᵥ v = Formalism.QuantumDeterminants.bvec i := by
    rw [hv]
    exact ReciprocityTheory.ChartRestriction.DS.Xi.StepA.Hpk_mulVec_mulVec k r _
  rw [hHH] at h2
  have h3 := col_std h2 j
  rw [Matrix.conjTranspose_apply] at h3
  have h4 := congrArg star h3
  rw [star_star] at h4
  rw [h4]
  by_cases hij : i = j
  · rw [if_pos hij.symm, if_pos hij, star_one]
  · rw [if_neg (Ne.symm hij), if_neg hij, star_zero]
end ReciprocityTheory.ChartRestriction.DS.Lap
