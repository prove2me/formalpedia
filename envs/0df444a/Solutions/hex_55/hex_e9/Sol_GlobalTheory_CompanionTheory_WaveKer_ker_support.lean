-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveKer.ker_support
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:23:52.449832+00:00
-- url     : https://prove2.me/submissions/66e3716a-1601-47d4-bb19-02493b776a1b

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_06.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelExistence
import Theorems.hex_0c.hex_a4.Thm_GlobalTheory_CompanionTheory_WaveKer_zOp_germ
import Theorems.hex_42.hex_4a.Thm_GlobalTheory_CompanionTheory_WaveKer_one_mem_GLs
import Theorems.hex_82.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveKer_mul_mem_GLs
import Theorems.hex_31.hex_6d.Thm_GlobalTheory_CompanionTheory_WaveKer_unitary_mem_GLs
import Theorems.hex_a0.hex_0e.Thm_GlobalTheory_CompanionTheory_WaveKer_val_mem_GLs
import Theorems.hex_10.hex_57.Thm_GlobalTheory_CompanionTheory_WaveKer_isOpen_GLs
import Theorems.hex_3f.hex_26.Thm_GlobalTheory_CompanionTheory_WaveKer_lg_one_nonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
noncomputable section
open MeasureTheory Matrix Filter Topology
open scoped ContDiff ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveKer
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace GlobalTheory.CompanionTheory.WaveKer
theorem _root_.solution (hL : LgFacts) (hE : WaveEx) (hU : KerUniq) {n : ℕ}
    [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure] (E : KMod n)
    (c₀ : ℝ)
    (hc : ∀ (E : KMod n) (u : ℝ → Mat n → E.V), IsWave E u → ∀ (t : ℝ), ∀ x ∈ GLs n,
      (∀ y ∈ GLs n, lg y ≤ c₀ * (1 + |t|) → u 0 (x * y) = 0) → u t x = 0)
    {w : List (Bool × ℕ)} {g : ℝ → ℝ} {T : ℝ} {k : Mat n → (E.V →L[ℂ] E.V)} (hT : 0 ≤ T)
    (hg : IsBump g T) (hk : IsKer μ E w g k) {y : Mat n} (hy : y ∈ GLs n)
    (hlt : (max c₀ 0 + lg (1 : Mat n) + 1) * (1 + T) < lg y) : k y = 0 := by
  obtain ⟨hsub, -, hinv, hsm, -, -, -⟩ := hL n
  have hL0 := lg_one_nonneg hL n
  have hM0 : 0 ≤ max c₀ 0 := le_max_right _ _
  have hGo := isOpen_GLs n
  set A : ℝ := (max c₀ 0 + lg (1 : Mat n) + 1) * (1 + T) with hA
  have hUo : IsOpen (GLs n ∩ lg ⁻¹' Set.Ioi A) :=
    hsm.continuousOn.isOpen_inter_preimage hGo isOpen_Ioi
  refine hU n μ E k (GLs n ∩ lg ⁻¹' Set.Ioi A) hUo Set.inter_subset_left ?_
    hk.1.continuousOn ?_ ?_ y ⟨hy, hlt⟩
  · intro z hz k₂
    refine ⟨mul_mem_GLs hz.1 (unitary_mem_GLs k₂), ?_⟩
    have h := hinv z hz.1 1 k₂
    simp only [OneMemClass.coe_one, one_mul] at h
    simpa [h] using hz.2
  · intro z hz k₂
    have h := hk.2.2.1 z hz 1 k₂
    simpa using h
  · intro f hf _ hoff
    obtain ⟨u, hu, hu0⟩ := hE n E f hf
    have hact : act μ E k f 1 = act μ E k (u 0) 1 := by
      simp only [act]
      congr 1
      funext z
      rw [one_mul, hu0 _ (val_mem_GLs z)]
    have hzero : ∀ x ∈ GLs n, lg x < lg (1 : Mat n) + 1 → ∀ t, |t| ≤ T → u t x = 0 := by
      intro x hx hlx t ht
      refine hc E u hu t x hx fun z hz hlz => ?_
      rw [hu0 _ (mul_mem_GLs hx hz)]
      refine hoff _ (mul_mem_GLs hx hz) ?_
      rintro ⟨-, hbig⟩
      have hbig' : A < lg (x * z) := hbig
      have h0 := hsub x hx z hz
      have h1 : c₀ * (1 + |t|) ≤ max c₀ 0 * (1 + |t|) :=
        mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      have h2 : max c₀ 0 * (1 + |t|) ≤ max c₀ 0 * (1 + T) :=
        mul_le_mul_of_nonneg_left (by linarith) hM0
      have h3 : lg (1 : Mat n) + 1 ≤ (lg (1 : Mat n) + 1) * (1 + T) := by nlinarith
      have h4 : A = max c₀ 0 * (1 + T) + (lg (1 : Mat n) + 1) * (1 + T) := by rw [hA]; ring
      linarith
    have hF : (fun x' => ∫ t, (g t : ℂ) • u t x') =ᶠ[𝓝 (1 : Mat n)] 0 := by
      have hN : GLs n ∩ lg ⁻¹' Set.Iio (lg (1 : Mat n) + 1) ∈ 𝓝 (1 : Mat n) :=
        (hsm.continuousOn.isOpen_inter_preimage hGo isOpen_Iio).mem_nhds
          ⟨one_mem_GLs n, Set.mem_preimage.2 (Set.mem_Iio.2 (lt_add_one _))⟩
      filter_upwards [hN] with x hx
      have h0 : ∀ t, (g t : ℂ) • u t x = 0 := by
        intro t
        by_cases ht : |t| ≤ T
        · rw [hzero x hx.1 hx.2 t ht, smul_zero]
        · rw [hg.2.2 t (not_le.1 ht)]
          simp
      simp [h0]
    rw [hact, hk.2.2.2 u hu 1 (one_mem_GLs n)]
    exact (zOp_germ w hF).self_of_nhds
end GlobalTheory.CompanionTheory.WaveKer
