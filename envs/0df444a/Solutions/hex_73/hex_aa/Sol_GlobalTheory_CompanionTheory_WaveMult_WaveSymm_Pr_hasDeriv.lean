-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.WaveSymm.Pr_hasDeriv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:44:22.533604+00:00
-- url     : https://prove2.me/submissions/831cc5a0-2536-46d2-9964-3ca3fbd5f8e0

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_ab.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorAdjointStatement
import Definitions.hex_f5.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveCptBoundedTime
import Definitions.hex_50.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WavePairingTimeSymmetry
import Theorems.hex_a6.hex_b4.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_hasDerivAt_integral
import Theorems.hex_cc.hex_55.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_hasDerivAt_dt
import Theorems.hex_37.hex_77.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_sm_dt
import Theorems.hex_bc.hex_98.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_sm_at
import Theorems.hex_34.hex_db.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_contOn_shift
import Theorems.hex_8d.hex_16.Thm_GlobalTheory_CompanionTheory_WaveMult_WaveSymm_integrable_inner
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.WaveSymm
variable {n : ℕ}
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
variable [MeasurableSpace (G n)] [BorelSpace (G n)] (μ : Measure (G n)) [μ.IsHaarMeasure]
namespace GlobalTheory.CompanionTheory.WaveMult.WaveSymm
theorem _root_.solution (hL : LgFacts) {a b : ℝ → Mat n → V} (ha : Sm a) (hb : Sm b) (hsa : Sp a) (hsb : Sp b)
    (t s α β r : ℝ) :
    HasDerivAt (fun r => Pr μ a b (t + α * r) (s + β * r))
      ((α : ℂ) * Pr μ (dt a) b (t + α * r) (s + β * r) + (β : ℂ) * Pr μ a (dt b) (t + α * r) (s + β * r)) r := by
  have c1 : ContinuousOn (fun p : ℝ × Mat n => ⟪a (t + α * p.1) p.2, b (s + β * p.1) p.2⟫_ℂ) (Set.univ ×ˢ GLs n) :=
    (contOn_shift ha t α).inner (contOn_shift hb s β)
  have c2 : ContinuousOn (fun p : ℝ × Mat n => (α : ℂ) * ⟪dt a (t + α * p.1) p.2, b (s + β * p.1) p.2⟫_ℂ +
      (β : ℂ) * ⟪a (t + α * p.1) p.2, dt b (s + β * p.1) p.2⟫_ℂ) (Set.univ ×ˢ GLs n) :=
    (continuousOn_const.mul ((contOn_shift (sm_dt ha) t α).inner (contOn_shift hb s β))).add
      (continuousOn_const.mul ((contOn_shift ha t α).inner (contOn_shift (sm_dt hb) s β)))
  have key := hasDerivAt_integral μ hL (fun r y => ⟪a (t + α * r) y, b (s + β * r) y⟫_ℂ)
    (fun r y => (α : ℂ) * ⟪dt a (t + α * r) y, b (s + β * r) y⟫_ℂ + (β : ℂ) * ⟪a (t + α * r) y, dt b (s + β * r) y⟫_ℂ)
    c1 c2 ?_ ?_ r
  · have e : ∫ y : G n, ((α : ℂ) * ⟪dt a (t + α * r) y.val, b (s + β * r) y.val⟫_ℂ +
        (β : ℂ) * ⟪a (t + α * r) y.val, dt b (s + β * r) y.val⟫_ℂ) ∂μ =
        (α : ℂ) * Pr μ (dt a) b (t + α * r) (s + β * r) + (β : ℂ) * Pr μ a (dt b) (t + α * r) (s + β * r) := by
      obtain ⟨Ra, hRa⟩ := hsa |t + α * r|
      obtain ⟨Rb, hRb⟩ := hsb |s + β * r|
      have i1 := integrable_inner μ hL (sm_at (sm_dt ha) (t + α * r)).continuousOn (sm_at hb (s + β * r)).continuousOn Rb
        (fun y hy hl => by rw [hRb _ le_rfl y hy hl, inner_zero_right])
      have i2 := integrable_inner μ hL (sm_at ha (t + α * r)).continuousOn (sm_at (sm_dt hb) (s + β * r)).continuousOn Ra
        (fun y hy hl => by rw [hRa _ le_rfl y hy hl, inner_zero_left])
      rw [integral_add (i1.const_mul _) (i2.const_mul _), integral_const_mul, integral_const_mul]
      rfl
    rw [← e]
    exact key
  · intro r y hy
    have l1 : HasDerivAt (fun r : ℝ => t + α * r) α r := by
      simpa using ((hasDerivAt_id r).const_mul α).const_add t
    have l2 : HasDerivAt (fun r : ℝ => s + β * r) β r := by
      simpa using ((hasDerivAt_id r).const_mul β).const_add s
    have da0 : HasDerivAt (fun τ => a τ y) (dt a (t + α * r) y) ((fun r : ℝ => t + α * r) r) :=
      hasDerivAt_dt ha (t + α * r) hy
    have db0 : HasDerivAt (fun τ => b τ y) (dt b (s + β * r) y) ((fun r : ℝ => s + β * r) r) :=
      hasDerivAt_dt hb (s + β * r) hy
    have da : HasDerivAt (fun r => a (t + α * r) y) (α • dt a (t + α * r) y) r :=
      HasDerivAt.scomp (g₁ := fun τ => a τ y) (h := fun r : ℝ => t + α * r) r da0 l1
    have db : HasDerivAt (fun r => b (s + β * r) y) (β • dt b (s + β * r) y) r :=
      HasDerivAt.scomp (g₁ := fun τ => b τ y) (h := fun r : ℝ => s + β * r) r db0 l2
    refine (da.inner ℂ db).congr_deriv ?_
    rw [← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    ring
  · intro B
    obtain ⟨Ra, hRa⟩ := hsa (|t| + |α| * |B|)
    obtain ⟨Rb, hRb⟩ := hsb (|s| + |β| * |B|)
    refine ⟨max Ra Rb, fun r hr y hy hl => ?_⟩
    have hrB : |r| ≤ |B| := hr.trans (le_abs_self B)
    have b1 : |t + α * r| ≤ |t| + |α| * |B| := by
      calc |t + α * r| ≤ |t| + |α * r| := abs_add_le _ _
        _ = |t| + |α| * |r| := by rw [abs_mul]
        _ ≤ _ := by gcongr
    have b2 : |s + β * r| ≤ |s| + |β| * |B| := by
      calc |s + β * r| ≤ |s| + |β * r| := abs_add_le _ _
        _ = |s| + |β| * |r| := by rw [abs_mul]
        _ ≤ _ := by gcongr
    have z1 := hRa _ b1 y hy (lt_of_le_of_lt (le_max_left _ _) hl)
    have z2 := hRb _ b2 y hy (lt_of_le_of_lt (le_max_right _ _) hl)
    simp [z1, z2]
end GlobalTheory.CompanionTheory.WaveMult.WaveSymm
