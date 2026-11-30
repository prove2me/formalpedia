-- Prove2me | solution 1 for GlobalTheory.Mean4O.Deg.degrees
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:24:41.058401+00:00
-- url     : https://prove2.me/submissions/9373cf71-90ab-4897-81ec-4a893174556c

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FirstChernLeviEqConstant
import Definitions.hex_c7.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MIntEqOfLeviEq
import Definitions.hex_89.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PotentialChartContDiffAtTwo
import Theorems.hex_5a.hex_f1.Thm_GlobalTheory_Mean4O_Deg_leviAt_add
import Theorems.hex_5d.hex_43.Thm_GlobalTheory_Mean4O_Deg_leviAt_rsmul
import Theorems.hex_f3.hex_2f.Thm_GlobalTheory_Mean4O_Deg_one
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4 GlobalTheory.Mean4O
noncomputable section
open GlobalTheory GlobalTheory.Mean4O GlobalTheory.Mean4O.Deg
namespace GlobalTheory.Mean4O.Deg
theorem _root_.solution (D : D7) (Y : ShimX D.what₂.Tau) (T : Real0 Y) (A : SlopeTestRemainingChoices Y) (_hS : ∀ c, (T.F c).FamS)
    (hN : ∀ c, (T.F c).NefAn) (hQ : ∀ c, (T.F c).QPol A.dir) (hP : ∀ c, (T.F c).Prop4 (A.w c))
    (hv : Y.vol = ∑ c, A.w c) (hM : TieM T A) : Degrees A := by
  have hsh : ∀ (u : Wt Y) (s : ℝ), A.sh u s = u - s • A.dir := fun u s => by
    funext τ i; simp [SlopeTestRemainingChoices.sh]
  have key : ∀ c σ (u : Wt Y),
      (∀ s : ℝ, 0 ≤ s → Dom u → Dom (A.sh u s) →
        0 ≤ mInt ((T.M c).A σ) (fun _ => (T.F c).form (A.sh u s) s 0 σ) (fun _ => 1) ∧
        mInt ((T.M c).A σ) (fun _ => (T.F c).form (A.sh u s) s 0 σ) (fun _ => 1) ≤
          mInt ((T.M c).A σ) (fun _ => (T.F c).th u σ) fun _ => 1) ∧
      Tendsto (fun s : ℝ => mInt ((T.M c).A σ) (fun _ => (T.F c).form (A.sh u s) s 0 σ) fun _ => 1) (𝓝 0)
        (𝓝 (mInt ((T.M c).A σ) (fun _ => (T.F c).th u σ) fun _ => 1)) := by
    intro c σ u
    obtain ⟨hap, k, g, L, sc, n, m, Z, hk, hg, hL, hs, hZ, hl⟩ := hQ c σ
    simp only [hsh]
    refine one ((T.M c).A σ) (fun u => (T.F c).th u σ) ((T.F c).a σ) ((T.M c).Om σ) (fun u => T.th_pot c u σ)
      (T.a_pot c σ) ((T.M c).bd σ).2.2.1 ?_ ?_ Dom (fun u hu ε hε => hN c u hu ε hε σ) hap A.dir k g L sc n m Z
      hk hg hL hs hZ hl u
    · intro v w j y hy z
      rw [← T.c1_L 2 c _ σ j y hy, map_add, (T.K 2 c).isOneCochain_add _ _ σ j y hy,
        leviAt_add _ ((T.K 2 c).firstChern_isPotential _ σ) ((T.K 2 c).firstChern_isPotential _ σ) j hy,
        leviAt_add _ (T.th_pot c _ σ) (T.th_pot c _ σ) j hy, T.c1_L 2 c _ σ j y hy, T.c1_L 2 c _ σ j y hy]
    · intro t v j y hy z
      rw [← T.c1_L 2 c _ σ j y hy, map_smul, (T.K 2 c).firstChern_smul_leviEq _ _ σ j y hy, leviAt_rsmul, leviAt_rsmul,
        T.c1_L 2 c _ σ j y hy]
  refine ⟨fun c => (hP c).1, hv, fun Λ => ⟨1, one_pos, fun B hB u s hr _ hs _ hu hu' c => ?_⟩, fun B hB u hr c => ?_⟩
  · have hs' : (0 : ℝ) ≤ s := by exact_mod_cast hs.le
    rw [(hM B hB u s hr hs).1 c, ← (hP c).2 u]
    unfold Man.int
    exact ⟨mul_nonneg (T.M c).κ_pos.le (Finset.sum_nonneg fun σ _ => ((key c σ u).1 s hs' hu hu').1),
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => ((key c σ u).1 s hs' hu hu').2) (T.M c).κ_pos.le⟩
  · rw [← (hP c).2 u]
    have hc : Tendsto (fun s : ℚ => (s : ℝ)) (𝓝[>] 0) (𝓝 0) := by
      have := (Rat.continuous_coe_real.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
      simpa using this
    have h := ((tendsto_finset_sum Finset.univ fun σ _ => (key c σ u).2).const_mul (T.M c).κ).comp hc
    refine h.congr' (eventually_nhdsWithin_of_forall fun s hs => ?_)
    exact ((hM B hB u s hr hs).1 c).symm
end GlobalTheory.Mean4O.Deg
