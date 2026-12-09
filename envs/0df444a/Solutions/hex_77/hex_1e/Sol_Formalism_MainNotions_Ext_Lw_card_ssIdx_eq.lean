-- Prove2me | solution 1 for Formalism.MainNotions.Ext.Lw.card_ssIdx_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-09T20:37:58.664349+00:00
-- url     : https://prove2.me/submissions/0c53900a-eeab-47bd-8bab-6b3cf2b82370

import Definitions.hex_de.hex_d2.Def_Formalism_LocalToGlobal_GroupLattices_Joint0
import Definitions.hex_51.hex_4d.Def_Formalism_LocalToGlobal_HermitianForms_FormsTied
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_98.hex_3b.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_PairingNondegenerateHolds
import Definitions.hex_ac.hex_bd.Def_Formalism_LocalToGlobal_Columns_InputsWeyl
import Definitions.hex_bc.hex_1b.Def_Formalism_LocalToGlobal_Columns_CmUnramifiedOfFieldConditions
import Definitions.hex_d9.hex_25.Def_Formalism_SharpRestriction_GlobalSchurBounds_ThickPlacesCorollaryOfAnyTranslate
import Definitions.hex_86.hex_a0.Def_Formalism_SharpRestriction_GlobalSchurBounds_TheoremThreeFamilyOfFormalDegreeInput
import Definitions.hex_e4.hex_37.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwRankTies
import Definitions.hex_b8.hex_68.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LwAdmWeyl
import Definitions.hex_85.hex_e9.Def_Formalism_SharpRestriction_GlobalSchurBounds_LinkTied
import Definitions.hex_ff.hex_28.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RankConditionsOfLayerTwo
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_07.hex_a4.Thm_Formalism_InvariantFactorPaths_BranchingDimensions_TTyp_key
import Theorems.hex_4b.hex_04.Thm_Formalism_L2_Col_rankN_zero
import Theorems.hex_7c.hex_32.Thm_Formalism_L2_Col_vandN_congr
import Theorems.hex_d4.hex_1f.Thm_Formalism_L2_Col_weylDim_holds
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_be.hex_8f.Thm_Formalism_LogVandermondeBounds_StandardLattice_vandN_congr
import Theorems.hex_a7.hex_3e.Thm_Formalism_MainNotions_StandardLattice_column_param_eq_fun
import Theorems.hex_59.hex_9d.Thm_Formalism_MainNotions_StandardLattice_dim_weyl_fin_eq_nat
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_e2.hex_ed.Thm_Formalism_MainNotions_product_first_zeroth_parts_FreeT_key
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Ext Formalism.MainNotions.Ext.Lw
open NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.Forms Formalism.BasicNotions
open scoped TensorProduct
namespace Formalism.MainNotions.Ext.Lw
theorem _root_.solution {D : D7} (u : D.what₂.Word) (τ : D.what₂.Tau) :
    (Nat.card (Formalism.GradedWeylDivisibility.ssIdx (D.R.N 0) (D.R.N 0) ((D.fm u).lam 0 τ).natW) : ℝ) = StandardLattice.dimV (StandardLattice.uColR D u τ) := by
  have hw : (Nat.card (Formalism.GradedWeylDivisibility.ssIdx (D.R.N 0) (D.R.N 0) ((D.fm u).lam 0 τ).natW) : ℝ) =
      Formalism.LogVandermondeBounds.StandardLattice.dimVN (Formalism.L2.Col.wSeq ((D.fm u).lam 0 τ)) (D.R.N 0) := Formalism.L2.Col.weylDim_holds _
  rw [hw, StandardLattice.column_param_eq_fun, StandardLattice.dim_weyl_fin_eq_nat]
  have key : ∀ (x : ℕ → ℝ) (N : ℕ), N = D.R.k →
      (∀ i, i < D.R.k → x i = StandardLattice.uN D u τ i - ((D.R.k : ℝ) - 1) / 2) →
      Formalism.LogVandermondeBounds.StandardLattice.dimVN x N = Formalism.LogVandermondeBounds.StandardLattice.dimVN (StandardLattice.uN D u τ) D.R.k := by
    intro x N hN hx
    subst hN
    unfold Formalism.LogVandermondeBounds.StandardLattice.dimVN
    rw [Formalism.L2.Col.vandN_congr (y := StandardLattice.uN D u τ) fun i j hi hj => by rw [hx i hi, hx j hj]; ring]
  refine key _ _ (Formalism.L2.Col.rankN_zero D.R) fun i hi => ?_
  have hi0 : i < D.R.N 0 := by rw [Formalism.L2.Col.rankN_zero]; exact hi
  have h := (D.fm u).lam_eq 0 (Nat.zero_le _) τ ⟨i, hi0⟩
  rw [dif_pos hi] at h
  unfold hcToWeightQ rhoVec at h
  have h' : ((((D.fm u).lam 0 τ).w ⟨i, hi0⟩ : ℤ) : ℝ) =
      (((D.hcW u τ).u ⟨i, hi⟩ : ℚ) : ℝ) - (((D.R.k : ℝ) - 1) / 2 - (i : ℝ)) := by
    have h2 := congrArg (fun q : ℚ => (q : ℝ)) h
    push_cast at h2
    exact h2
  unfold Formalism.L2.Col.wSeq StandardLattice.uN
  rw [dif_pos hi0, dif_pos hi, h']
  ring
end Formalism.MainNotions.Ext.Lw
