-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue.xProd_pow_smul_mem_range_res_iter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T23:37:02.028069+00:00
-- url     : https://prove2.me/submissions/d798a1b2-c093-4754-9e62-7daf0970286c

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Definitions.hex_8c.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmulEqZeroOfMem
import Definitions.hex_34.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomogeneousFamilySaturating
import Definitions.hex_c4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CubeComplexGradedModuleExactAtOfLargeDegree
import Definitions.hex_da.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsGradedMapGlueD
import Definitions.hex_e7.hex_08.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_XProdPowSmulMemRangeResIter
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_AffineThickening_Lifts_res
import Theorems.hex_e1.hex_dc.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_map_of
import Theorems.hex_b2.hex_d7.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_TowerAx_resTot_of
import Theorems.hex_35.hex_0c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_coord_secMulOn
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps.map_of
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.TowerAx.resTot_of
attribute [local simp] GlobalTheory.CompanionTheory.FormalAlg.Lift.coord_secMulOn
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
open GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
theorem _root_.solution : ∀ (ι : Type) [LinearOrder ι] (A : Type) [CommRing A] (P : Finset ι → Type) [∀ S, AddCommGroup (P S)] [∀ S, Module (MvPolynomial ι A) (P S)] (res : ∀ S S' : Finset ι, S ⊆ S' → P S →ₗ[MvPolynomial ι A] P S'), (∀ S (h : S ⊆ S) a, res S S h a = a) → (∀ S S' S'' (h : S ⊆ S') (h' : S' ⊆ S'') a, res S' S'' h' (res S S' h a) = res S S'' (h.trans h') a) → (∀ (S : Finset ι) (j : ι) (b : P (insert j S)), S.Nonempty → ∃ k : ℕ, (MvPolynomial.X j : MvPolynomial ι A) ^ k • b ∈ LinearMap.range (res S (insert j S) (Finset.subset_insert j S))) → (∀ (T S : Finset ι) (b : P (S ∪ T)), S.Nonempty → ∃ l : ℕ, xProd A T ^ l • b ∈ LinearMap.range (res S (S ∪ T) Finset.subset_union_left)) := by
  intro ι _ A _ P _ _ res hid hcomp hstep
  have hA : ∀ (S0 U : Finset ι) (h : S0 ⊆ U) (j : ι), U ⊆ insert j S0 → ∀ b : P U, S0.Nonempty →
      ∃ k : ℕ, (MvPolynomial.X j : MvPolynomial ι A) ^ k • b ∈ LinearMap.range (res S0 U h) := by
    intro S0 U h j hU b hS0
    by_cases hj : j ∈ U
    · obtain rfl : U = insert j S0 := subset_antisymm hU (Finset.insert_subset hj h)
      exact hstep S0 j b hS0
    · have hUS : U ⊆ S0 := by
        intro x hx
        rcases Finset.mem_insert.mp (hU hx) with hx' | hx'
        · subst hx'
          exact absurd hx hj
        · exact hx'
      obtain rfl : U = S0 := subset_antisymm hUS h
      exact ⟨0, LinearMap.mem_range.mpr ⟨b, by rw [hid, pow_zero, one_smul]⟩⟩
  have hQ : ∀ T : Finset ι, ∀ (S U : Finset ι) (h : S ⊆ U), U ⊆ S ∪ T → ∀ b : P U, S.Nonempty →
      ∃ l : ℕ, xProd A T ^ l • b ∈ LinearMap.range (res S U h) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro S U h hU b hS
      obtain rfl : U = S := subset_antisymm (by simpa using hU) h
      exact ⟨0, LinearMap.mem_range.mpr ⟨b, by rw [hid, pow_zero, one_smul]⟩⟩
    | insert j T hj ih =>
      intro S U h hU b hS
      have hSV : S ⊆ S ∪ U.erase j := Finset.subset_union_left
      have hVU : S ∪ U.erase j ⊆ U := Finset.union_subset h (Finset.erase_subset j U)
      have hUV : U ⊆ insert j (S ∪ U.erase j) := by
        intro x hx
        by_cases hxj : x = j
        · subst hxj
          exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hxj, hx⟩))
      have hVT : S ∪ U.erase j ⊆ S ∪ T := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx | hx
        · exact Finset.mem_union_left _ hx
        · obtain ⟨hxj, hxU⟩ := Finset.mem_erase.mp hx
          rcases Finset.mem_union.mp (hU hxU) with h1 | h1
          · exact Finset.mem_union_left _ h1
          · rcases Finset.mem_insert.mp h1 with h2 | h2
            · exact absurd h2 hxj
            · exact Finset.mem_union_right _ h2
      have hVne : (S ∪ U.erase j).Nonempty := hS.mono hSV
      obtain ⟨k, hk⟩ := hA (S ∪ U.erase j) U hVU j hUV b hVne
      obtain ⟨c, hc⟩ := LinearMap.mem_range.mp hk
      obtain ⟨l, hl⟩ := ih S (S ∪ U.erase j) hSV hVT c hS
      obtain ⟨d, hd⟩ := LinearMap.mem_range.mp hl
      refine ⟨k + l, ?_⟩
      have hmem : xProd A T ^ l • (MvPolynomial.X j : MvPolynomial ι A) ^ k • b ∈
          LinearMap.range (res S U h) := by
        refine LinearMap.mem_range.mpr ⟨d, ?_⟩
        rw [← hc, ← (res (S ∪ U.erase j) U hVU).map_smul, ← hd, hcomp]
      have heq : xProd A (insert j T) ^ (k + l) • b =
          ((MvPolynomial.X j : MvPolynomial ι A) ^ l * xProd A T ^ k) •
            (xProd A T ^ l • (MvPolynomial.X j : MvPolynomial ι A) ^ k • b) := by
        rw [smul_smul, smul_smul]
        congr 1
        simp only [GlobalTheory.xProd, Finset.prod_insert hj]
        ring
      rw [heq]
      exact Submodule.smul_mem _ _ hmem
  intro T S b hS
  exact hQ T S (S ∪ T) Finset.subset_union_left (Finset.Subset.refl _) b hS
end GlobalTheory.CompanionTheory.FormalAlg.Lift.Glue
