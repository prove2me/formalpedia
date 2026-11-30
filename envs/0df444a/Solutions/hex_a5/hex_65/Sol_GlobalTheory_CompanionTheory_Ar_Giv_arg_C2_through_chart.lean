-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.arg_C2_through_chart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:35:45.514224+00:00
-- url     : https://prove2.me/submissions/9e5ca180-2e8a-42e2-ae93-b76c76415620

import Mathlib
import Definitions.hex_96.hex_92.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FlagIndices
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_be.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRes
import Definitions.hex_d6.hex_3c.Def_ReciprocityTheory_AnalyticForms_LeviForms_RegGlue
import Definitions.hex_25.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_NormIteratedFDerivCompLeOfIsOpen
import Definitions.hex_00.hex_58.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PPropertyF
import Definitions.hex_ad.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_PGlueRegularised
import Definitions.hex_27.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RegularizedWeightTendstoC2
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3f.hex_59.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceLemmas_exists_bound_iteratedFDeriv_a8446911247a
import Theorems.hex_d8.hex_41.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceLemmas_molli_contDiffAt_433d4d156768
import Theorems.hex_04.hex_00.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceLemmas_norm_iteratedFDeriv_comp_le_of_isOpen_6d6ecdc7201c
import Theorems.hex_6f.hex_96.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceLemmas_norm_iteratedFDeriv_sub_eq_db13c53b8c02
import Theorems.hex_33.hex_67.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ArgumentConvergenceLemmas_tendstoUniformlyOn_of_norm_le_1e802fc55f8c
import Theorems.hex_e0.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TendstoC2On_congr_open_2dadd8314720
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_15.hex_29.Thm_ReciprocityTheory_AnForm_A_PshMean_isOpen_inter_preimage
import Theorems.hex_89.hex_9f.Thm_ReciprocityTheory_AnForm_A_isOpen_shrink
import Theorems.hex_c2.hex_eb.Thm_ReciprocityTheory_AnForm_A_molli_congr
import Theorems.hex_5d.hex_4f.Thm_ReciprocityTheory_AnForm_A_molli_contDiffAt
import Theorems.hex_01.hex_5b.Thm_ReciprocityTheory_AnForm_A_mollification_second_order
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open Metric Set
open scoped ContDiff
open ReciprocityTheory.AnForm.A (Mollifier molli shrink regMax coordDiv limsupExt)
open GroundTheory.Heights₂.Heights.AnalyticLimit
open GroundTheory.Heights₂.Heights.Regular (RegChartData PotentialCharts)
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution {D : ℕ} (ρ : Mollifier D) {O P L : Set (Fin D → ℂ)}
    (hO : IsOpen O) (hP : IsOpen P) (hL : IsCompact L) (hLO : L ⊆ O)
    {T : (Fin D → ℂ) → Fin D → ℂ} (hTO : ContDiffOn ℝ ∞ T O) (hTP : MapsTo T O P)
    {u f g H : (Fin D → ℂ) → ℝ} (hu : ContDiffOn ℝ ∞ u P)
    (hf : ContDiffOn ℝ ∞ f O) (hg : ContDiffOn ℝ ∞ g O) (hH : ContDiffOn ℝ ∞ H O)
    (hfeq : ∀ y ∈ O, f y = u (T y) - g y)
    {w : ℝ → (Fin D → ℂ) → ℝ}
    (hw : ∀ Q ⊆ P, IsCompact Q → ∀ᶠ t in 𝓝[>] (0 : ℝ), EqOn (w t) u Q)
    {e : ℝ → ℝ} (he : Tendsto e (𝓝[>] 0) (𝓝 0)) (het : ∀ t, 0 < t → t ≤ e t) :
    ∃ U : Set (Fin D → ℂ), IsOpen U ∧ L ⊆ U ∧ ContDiffOn ℝ 2 f U ∧
      (∀ᶠ t in 𝓝[>] (0 : ℝ),
        ContDiffOn ℝ 2 (fun y => molli ρ t (w t) (T y) - g y + 4 * e t * H y) U) ∧
      TendstoC2On (fun t y => molli ρ t (w t) (T y) - g y + 4 * e t * H y) f L ∧
      ∃ M : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ L,
        ‖fderiv ℝ (fun y' => molli ρ t (w t) (T y') - g y' + 4 * e t * H y') y - fderiv ℝ f y‖ ≤
          M * (t + e t) := by
  have hTc : ContinuousOn T O := hTO.continuousOn
  obtain ⟨δ, hδ, hδO⟩ := hL.exists_cthickening_subset_open hO hLO
  have hKc : IsCompact (cthickening (δ / 2) L) := hL.cthickening
  have hKcO : cthickening (δ / 2) L ⊆ O := (cthickening_mono (by linarith) L).trans hδO
  have hLU : L ⊆ thickening (δ / 2) L := self_subset_thickening (by linarith) L
  have hUK : thickening (δ / 2) L ⊆ cthickening (δ / 2) L := thickening_subset_cthickening _ _
  have hK' : IsCompact (T '' cthickening (δ / 2) L) := hKc.image_of_continuousOn (hTc.mono hKcO)
  have hK'P : T '' cthickening (δ / 2) L ⊆ P := by
    rintro _ ⟨y, hy, rfl⟩
    exact hTP (hKcO hy)
  obtain ⟨δ', hδ', hδ'P⟩ := hK'.exists_cthickening_subset_open hP hK'P
  obtain ⟨Q, hQ_def⟩ : ∃ Q, Q = cthickening δ' (T '' cthickening (δ / 2) L) := ⟨_, rfl⟩
  obtain ⟨P', hP'_def⟩ : ∃ P', P' = thickening δ' (T '' cthickening (δ / 2) L) := ⟨_, rfl⟩
  have hQc : IsCompact Q := hQ_def ▸ hK'.cthickening
  have hQP : Q ⊆ P := hQ_def ▸ hδ'P
  have hP' : IsOpen P' := hP'_def ▸ isOpen_thickening
  have hP'Q : P' ⊆ Q := by
    rw [hP'_def, hQ_def]
    exact thickening_subset_cthickening _ _
  have hK'P' : T '' cthickening (δ / 2) L ⊆ P' := hP'_def ▸ self_subset_thickening hδ' _
  have hu' : ContDiffOn ℝ ∞ u P' := hu.mono (hP'Q.trans hQP)
  have hle : ∀ m : ℕ, (m : WithTop ℕ∞) ≤ ∞ := fun m => by exact_mod_cast le_top
  have h3 : (3 : WithTop ℕ∞) ≤ ∞ := hle 3
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := hle 2
  obtain ⟨C₀, ε₀, hε₀, hmol⟩ := ReciprocityTheory.AnForm.A.mollification_second_order D ρ P' (T '' cthickening (δ / 2) L)
    u hP' (hu'.of_le h3) hK' hK'P'
  obtain ⟨BT, hBT⟩ := ArgumentConvergenceLemmas.exists_bound_iteratedFDeriv hO (hTO.of_le h2) hL hLO
  obtain ⟨BH, hBH⟩ := ArgumentConvergenceLemmas.exists_bound_iteratedFDeriv hO (hH.of_le h2) hL hLO
  obtain ⟨d, hd_def⟩ : ∃ d : ℝ, d = max 1 BT := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := hd_def ▸ le_max_left _ _
  have hdBT : BT ≤ d := hd_def ▸ le_max_right _ _
  obtain ⟨C₁, hC₁_def⟩ : ∃ C₁ : ℝ, C₁ = max C₀ 0 := ⟨_, rfl⟩
  have hC₁ : 0 ≤ C₁ := hC₁_def ▸ le_max_right _ _
  have hC₀₁ : C₀ ≤ C₁ := hC₁_def ▸ le_max_left _ _
  obtain ⟨B₁, hB₁_def⟩ : ∃ B₁ : ℝ, B₁ = max BH 0 := ⟨_, rfl⟩
  have hB₁ : 0 ≤ B₁ := hB₁_def ▸ le_max_right _ _
  have hBH₁ : BH ≤ B₁ := hB₁_def ▸ le_max_left _ _
  obtain ⟨M, hM_def⟩ : ∃ M : ℝ, M = 2 * C₁ * d ^ 2 + 4 * B₁ := ⟨_, rfl⟩

  obtain ⟨Fm, hFm⟩ : ∃ Fm : ℝ → (Fin D → ℂ) → ℝ,
      Fm = fun t y => molli ρ t u (T y) - g y + 4 * e t * H y := ⟨_, rfl⟩
  have key : ∀ t ∈ Ioo 0 ε₀, ContDiffOn ℝ 2 (Fm t) (thickening (δ / 2) L) ∧
      ∀ y ∈ L, ∀ n : ℕ, n ≤ 2 → ‖iteratedFDeriv ℝ n (fun y => Fm t y - f y) y‖ ≤ M * (t + e t) := by
    rintro t ⟨ht0, htε⟩
    have he1 : 0 < e t := ht0.trans_le (het t ht0)
    have hShr : IsOpen (shrink P' t) := ReciprocityTheory.AnForm.A.isOpen_shrink hP' ht0
    have hShrP : shrink P' t ⊆ P' := fun z hz => hz (mem_closedBall_self ht0.le)
    have hm : ContDiffOn ℝ ∞ (molli ρ t u) (shrink P' t) := fun z hz =>
      (ArgumentConvergenceLemmas.molli_contDiffAt ρ hP' hu'.continuousOn ht0 hz).contDiffWithinAt
    have hK'S : ∀ y ∈ cthickening (δ / 2) L, T y ∈ shrink P' t := fun y hy =>
      (hmol t ht0 htε (T y) ⟨y, hy, rfl⟩).1
    obtain ⟨s, hs_def⟩ : ∃ s, s = O ∩ T ⁻¹' shrink P' t := ⟨_, rfl⟩
    have hs : IsOpen s := hs_def ▸ hTc.isOpen_inter_preimage hO hShr
    have hsO : s ⊆ O := hs_def ▸ inter_subset_left
    have hsT : MapsTo T s (shrink P' t) := by
      rw [hs_def]
      exact fun y hy => hy.2
    have hKs : cthickening (δ / 2) L ⊆ s := fun y hy => by
      rw [hs_def]
      exact ⟨hKcO hy, hK'S y hy⟩
    have hTs : ContDiffOn ℝ ∞ T s := hTO.mono hsO
    have hmT : ContDiffOn ℝ ∞ (fun y => molli ρ t u (T y)) s := hm.comp hTs hsT
    have hFs : ContDiffOn ℝ ∞ (Fm t) s := by
      rw [hFm]
      exact (hmT.sub (hg.mono hsO)).add (contDiffOn_const.mul (hH.mono hsO))
    refine ⟨(hFs.of_le h2).mono (hUK.trans hKs), ?_⟩
    intro y hyL n hn
    have hyO : y ∈ O := hLO hyL
    have hyK : y ∈ cthickening (δ / 2) L := self_subset_cthickening L hyL
    have hys : y ∈ s := hKs hyK
    obtain ⟨G, hG_def⟩ : ∃ G : (Fin D → ℂ) → ℝ, G = fun z => molli ρ t u z - u z := ⟨_, rfl⟩
    have hGs : ContDiffOn ℝ ∞ G (shrink P' t) := by
      rw [hG_def]
      exact hm.sub (hu'.mono hShrP)
    have heq : (fun y => Fm t y - f y) =ᶠ[𝓝 y] (G ∘ T) + (4 * e t) • H := by
      filter_upwards [hO.mem_nhds hyO] with y' hy'
      simp only [Pi.add_apply, Function.comp, Pi.smul_apply, smul_eq_mul, hG_def, hFm]
      rw [hfeq y' hy']
      ring
    have hn' : (n : WithTop ℕ∞) ≤ ∞ := by exact_mod_cast le_top
    have hGT : ContDiffAt ℝ n (G ∘ T) y :=
      ((hGs.comp hTs hsT).contDiffAt (hs.mem_nhds hys)).of_le hn'
    have hHy : ContDiffAt ℝ n H y := (hH.contDiffAt (hO.mem_nhds hyO)).of_le hn'
    have hcH : ContDiffAt ℝ n ((4 * e t) • H) y := hHy.const_smul (4 * e t)
    rw [(heq.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_add_apply hGT hcH,
      iteratedFDeriv_const_smul_apply hHy]

    have hmb := hmol t ht0 htε (T y) ⟨y, hyK, rfl⟩
    have hGC : ∀ i : ℕ, i ≤ 2 → ‖iteratedFDeriv ℝ i G (T y)‖ ≤ C₁ * t := by
      have hCt : C₀ * t ≤ C₁ * t := mul_le_mul_of_nonneg_right hC₀₁ ht0.le
      have hGe : G = fun z => molli ρ t u z - u z := hG_def
      obtain ⟨e0, e1, e2⟩ := ArgumentConvergenceLemmas.norm_iteratedFDeriv_sub_eq hShr (hm.of_le h2)
        ((hu'.mono hShrP).of_le h2) (hK'S y hyK)
      rw [← hGe] at e0 e1 e2
      intro i hi
      interval_cases i
      · rw [e0, Real.norm_eq_abs]
        exact hmb.2.1.trans hCt
      · rw [e1]
        exact hmb.2.2.1.trans hCt
      · rw [e2]
        exact hmb.2.2.2.trans hCt
    have hTd : ∀ i : ℕ, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i T y‖ ≤ d ^ i := by
      intro i hi1 hi2
      interval_cases i
      · rw [pow_one]
        exact (hBT 1 (by norm_num) y hyL).trans hdBT
      · exact (hBT 2 le_rfl y hyL).trans (hdBT.trans (le_self_pow₀ hd1 (by norm_num)))
    have hGb : ‖iteratedFDeriv ℝ n (G ∘ T) y‖ ≤ n.factorial * (C₁ * t) * d ^ n :=
      ArgumentConvergenceLemmas.norm_iteratedFDeriv_comp_le_of_isOpen hs hShr (hGs.of_le h2) (hTs.of_le h2)
        hsT hys hn hGC hTd
    have hfac : (n.factorial : ℝ) ≤ 2 := by
      interval_cases n <;> norm_num [Nat.factorial]
    have hpow : d ^ n ≤ d ^ 2 := pow_le_pow_right₀ hd1 hn
    have hGb' : ‖iteratedFDeriv ℝ n (G ∘ T) y‖ ≤ 2 * C₁ * d ^ 2 * t := by
      have hCt0 : 0 ≤ C₁ * t := mul_nonneg hC₁ ht0.le
      calc ‖iteratedFDeriv ℝ n (G ∘ T) y‖ ≤ n.factorial * (C₁ * t) * d ^ n := hGb
        _ ≤ 2 * (C₁ * t) * d ^ 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_right hfac hCt0) hpow (by positivity) (by positivity)
        _ = 2 * C₁ * d ^ 2 * t := by ring

    have hHb : ‖(4 * e t) • iteratedFDeriv ℝ n H y‖ ≤ 4 * B₁ * e t := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
      have := (hBH n hn y hyL).trans hBH₁
      nlinarith
    have hsum := norm_add_le (iteratedFDeriv ℝ n (G ∘ T) y) ((4 * e t) • iteratedFDeriv ℝ n H y)
    have hx1 : 0 ≤ 2 * C₁ * d ^ 2 * e t := by positivity
    have hx2 : 0 ≤ 4 * B₁ * t := by positivity
    have hexp : M * (t + e t) = 2 * C₁ * d ^ 2 * t + 2 * C₁ * d ^ 2 * e t +
        4 * B₁ * t + 4 * B₁ * e t := by
      rw [hM_def]; ring
    linarith
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 ε₀ := Ioo_mem_nhdsGT hε₀
  have hβ : Tendsto (fun t => M * (t + e t)) (𝓝[>] 0) (𝓝 0) := by
    have h := ((tendsto_id.mono_left nhdsWithin_le_nhds).add he).const_mul M
    simpa using h
  have hfU : ContDiffOn ℝ 2 f (thickening (δ / 2) L) := (hf.of_le h2).mono (hUK.trans hKcO)
  have three : ∀ t ∈ Ioo 0 ε₀, ∀ y ∈ L,
      ‖Fm t y - f y‖ ≤ M * (t + e t) ∧ ‖fderiv ℝ (Fm t) y - fderiv ℝ f y‖ ≤ M * (t + e t) ∧
      ‖fderiv ℝ (fderiv ℝ (Fm t)) y - fderiv ℝ (fderiv ℝ f) y‖ ≤ M * (t + e t) := by
    intro t ht y hy
    obtain ⟨e0, e1, e2⟩ := ArgumentConvergenceLemmas.norm_iteratedFDeriv_sub_eq isOpen_thickening (key t ht).1 hfU
      (hLU hy)
    refine ⟨?_, ?_, ?_⟩
    · rw [← e0]; exact (key t ht).2 y hy 0 (by norm_num)
    · rw [← e1]; exact (key t ht).2 y hy 1 (by norm_num)
    · rw [← e2]; exact (key t ht).2 y hy 2 le_rfl
  have hmodel : TendstoC2On Fm f L := by
    refine ⟨?_, ?_, ?_⟩
    · refine ArgumentConvergenceLemmas.tendstoUniformlyOn_of_norm_le hβ ?_
      filter_upwards [hev] with t ht y hy using (three t ht y hy).1
    · refine ArgumentConvergenceLemmas.tendstoUniformlyOn_of_norm_le (α := (Fin D → ℂ) →L[ℝ] ℝ) hβ ?_
      filter_upwards [hev] with t ht y hy using (three t ht y hy).2.1
    · refine ArgumentConvergenceLemmas.tendstoUniformlyOn_of_norm_le
        (α := (Fin D → ℂ) →L[ℝ] (Fin D → ℂ) →L[ℝ] ℝ) hβ ?_
      filter_upwards [hev] with t ht y hy using (three t ht y hy).2.2

  have hagree : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ y ∈ thickening (δ / 2) L,
      molli ρ t (w t) (T y) - g y + 4 * e t * H y = Fm t y := by
    filter_upwards [hev, hw Q hQP hQc] with t ht hwt y hy
    have hsub : closedBall (T y) t ⊆ P' := (hmol t ht.1 ht.2 (T y) ⟨y, hUK hy, rfl⟩).1
    have hc : molli ρ t (w t) (T y) = molli ρ t u (T y) :=
      ReciprocityTheory.AnForm.A.molli_congr ρ ht.1 (U := Q) (hsub.trans hP'Q) hwt
    rw [hFm]
    simp only [hc]
  refine ⟨thickening (δ / 2) L, isOpen_thickening, hLU, hfU, ?_, ?_, M, ?_⟩
  · filter_upwards [hev, hagree] with t ht ha
    exact (key t ht).1.congr fun y hy => ha y hy
  · exact TendstoC2On.congr_open isOpen_thickening hLU hagree hmodel
  · filter_upwards [hev, hagree] with t ht ha y hy
    have hE : (fun y' => molli ρ t (w t) (T y') - g y' + 4 * e t * H y') =ᶠ[𝓝 y] Fm t :=
      Filter.eventually_of_mem (isOpen_thickening.mem_nhds (hLU hy)) ha
    rw [hE.fderiv_eq]
    exact (three t ht y hy).2.1
end GlobalTheory.CompanionTheory.Ar.Giv
