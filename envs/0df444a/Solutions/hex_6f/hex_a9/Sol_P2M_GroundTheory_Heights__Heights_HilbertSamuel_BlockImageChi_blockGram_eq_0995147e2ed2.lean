-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockGram_eq_0995147e2ed2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T11:43:49.103137+00:00
-- url     : https://prove2.me/submissions/57309756-e9d4-476a-b305-b6033bba3796

import Mathlib
import Definitions.hex_fb.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsBlockImageChi
import Definitions.hex_64.hex_b6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageTop
import Definitions.hex_e5.hex_e2.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PResChiIndex
import Definitions.hex_56.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PBlockImageChi
import Theorems.hex_5c.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_fwdQ_map_e695b0bd410b
import Theorems.hex_10.hex_78.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_isHomogeneous_fwd_d572d9f448ef
import Theorems.hex_6b.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_eval_fwd_a6c2db1fe7dc
import Theorems.hex_eb.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_conjPt_mem_mcPts_faa544869d7e
import Theorems.hex_23.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_BlockImageChi_blockMapC_conjPt_ad57bcb02243
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_10.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_CP_continuous_conj_d9f653ebea3f
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_7c.hex_66.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_ne_zero_ed7464b45544
import Theorems.hex_b5.hex_76.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_conjPt_smul_9c6b139c94ba
import Theorems.hex_55.hex_72.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_continuousOn_gramFun_26152b7f37be
import Theorems.hex_49.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_gramFun_smul_d9b70ec9ce8f
import Theorems.hex_2b.hex_20.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ResSym_pairVal_eq_conj_95d107edde49
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_7b.hex_57.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_Fib_coe_dehK
import Theorems.hex_83.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_secFun_map_int
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.Fib.coe_dehK



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MeasureTheory
open scoped ComplexOrder
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
variable {D : ℕ} {Ω : Type} [Field Ω] [CharZero Ω]
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {r : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
theorem _root_.solution (d₀ : HSMBlockDatum D K ι Ω) (M : Matrix (Ix (Fin r)) (ι d₀.k₀) ℤ)
    (N : Matrix (ι d₀.k₀) (Ix (Fin r)) ℤ) (d' : HSMDatum D Ω (Fin r)) (hIm : IsBlockImage d₀.y d₀.k₀ M N d'.x)
    (hmet : ∀ z ∈ mcPts (mCoordIdeal d₀.y), d₀.A.h z = d'.m.ρ (blockMapC d₀.k₀ M z))
    (hint : ∀ g : (Ix (Fin r) → ℂ) → ℂ, ContinuousOn g {0}ᶜ → (∀ (c : ℂ) z, c ≠ 0 → g (c • z) = g z) →
      ∫ a, g (resPt d' a) ∂d'.dV = ∫ a, g (blockMapC d₀.k₀ M (blockPt d₀ a)) ∂d₀.dV)
    (n : ℕ) {s : ℕ} (b : Fin s → MvPolynomial (Σ k, ι k) ℚ)
    (hb : ∀ j, ∃ f : MRing ι, IsMultiHomog f (blockDeg d₀.k₀ n) ∧ b j = map (Int.castRingHom ℚ) f) :
    blockGram d₀ n b = resGram d' n fun j => fwdQ d₀.k₀ N (b j) := by
  set bt : Fin s → MvPolynomial (Ix (Fin r)) ℚ := fun j => fwdQ d₀.k₀ N (b j) with hbt_def
  have hbt : ∀ j, ∃ f : MvPolynomial (Ix (Fin r)) ℤ, f.IsHomogeneous n ∧ bt j = map (Int.castRingHom ℚ) f := by
    intro j
    obtain ⟨f, hf, hbf⟩ := hb j
    exact ⟨fwd d₀.k₀ N f, isHomogeneous_fwd d₀.k₀ N hf, by rw [hbt_def]; simp only; rw [hbf, fwdQ_map]⟩
  have hval : ∀ j, ∀ z ∈ mcPts (mCoordIdeal d₀.y),
      eval (blockMapC d₀.k₀ M z) (map (algebraMap ℚ ℂ) (bt j)) = eval z (map (algebraMap ℚ ℂ) (b j)) := by
    intro j z hz
    obtain ⟨f, hf, hbf⟩ := hb j
    have e1 := secFun_map_int (fwd d₀.k₀ N f) (blockMapC d₀.k₀ M z)
    have e2 := secFun_map_int f z
    unfold secFun at e1 e2
    rw [hbt_def]
    simp only
    rw [hbf, fwdQ_map, e1, e2]
    exact eval_fwd hIm hf hz
  have hpt : ∀ z ∈ mcPts (mCoordIdeal d₀.y), ∀ k l,
      pairValH d₀.A n (b k) (b l) z = pairVal d'.m n (bt k) (bt l) (blockMapC d₀.k₀ M z) := by
    intro z hz k l
    simp only [pairValH, pairVal]
    rw [hval k z hz, hval l z hz, hmet z hz]
  have hpv : ∀ k l, pairVal d'.m n (bt k) (bt l) = fun w =>
      starRingEnd ℂ (starRingEnd ℂ (secFun (bt k) w) * secFun (bt l) w * (wgt d'.m n w : ℂ)) :=
    fun k l => funext (ResSym.pairVal_eq_conj d'.m n (bt k) (bt l))
  have hcont : ∀ k l, ContinuousOn (pairVal d'.m n (bt k) (bt l)) {0}ᶜ := fun k l => by
    rw [hpv]
    exact Complex.continuous_conj.comp_continuousOn (ResSym.continuousOn_gramFun d'.smooth n (bt k) (bt l))
  have hdeg : ∀ k l, ∀ (c : ℂ) w, c ≠ 0 →
      pairVal d'.m n (bt k) (bt l) (c • w) = pairVal d'.m n (bt k) (bt l) w := fun k l c w hc => by
    rw [hpv]
    simp only
    rw [ResSym.gramFun_smul (hbt k) (hbt l) c w hc]
  have hcont' : ∀ k l, ContinuousOn (fun w => pairVal d'.m n (bt k) (bt l) (conjPt w)) {0}ᶜ := fun k l =>
    (hcont k l).comp continuous_conjPt.continuousOn fun w hw => ResSym.conjPt_ne_zero hw
  have hdeg' : ∀ k l, ∀ (c : ℂ) w, c ≠ 0 →
      pairVal d'.m n (bt k) (bt l) (conjPt (c • w)) = pairVal d'.m n (bt k) (bt l) (conjPt w) :=
    fun k l c w hc => by
      rw [ResSym.conjPt_smul]
      exact hdeg k l _ _ ((map_ne_zero _).mpr hc)
  have hmem : ∀ a, blockPt d₀ a ∈ mcPts (mCoordIdeal d₀.y) := fun a => d₀.R.mem a a (d₀.R.mem_U a)
  ext k l
  have h1 : ∫ a, pairVal d'.m n (bt k) (bt l) (resPt d' a) ∂d'.dV =
      ∫ a, pairValH d₀.A n (b k) (b l) (blockPt d₀ a) ∂d₀.dV := by
    refine (hint _ (hcont k l) (hdeg k l)).trans ?_
    exact integral_congr_ae (Filter.Eventually.of_forall fun a => (hpt _ (hmem a) k l).symm)
  have h2 : ∫ a, pairVal d'.m n (bt k) (bt l) (conjPt (resPt d' a)) ∂d'.dV =
      ∫ a, pairValH d₀.A n (b k) (b l) (conjPt (blockPt d₀ a)) ∂d₀.dV := by
    refine (hint (fun w => pairVal d'.m n (bt k) (bt l) (conjPt w)) (hcont' k l) (hdeg' k l)).trans ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    simp only
    rw [← blockMapC_conjPt]
    exact (hpt _ (conjPt_mem_mcPts (hmem a)) k l).symm
  simp only [blockGram, resGram]
  rw [h1, h2]
end GroundTheory.Heights₂.Heights.HilbertSamuel.BlockImageChi
