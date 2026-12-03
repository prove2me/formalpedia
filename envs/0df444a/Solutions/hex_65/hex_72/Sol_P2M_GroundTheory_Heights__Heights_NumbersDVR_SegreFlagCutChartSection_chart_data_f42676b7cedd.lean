-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chart_data_f42676b7cedd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T02:32:24.754827+00:00
-- url     : https://prove2.me/submissions/e411d1bd-f6f2-4b45-83dc-abe5d773bf67

import Mathlib
import Definitions.hex_ab.hex_2f.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionTools
import Definitions.hex_60.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PSegreFlagCutChartSectionChart
import Theorems.hex_4b.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_chartMonoZ_add_c55c5371dabc
import Theorems.hex_e3.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutChartSection_repr_eq_sum_f41338becd72
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_cb.hex_66.Thm_GroundTheory_Arith_Toric_LowerBound_sum
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_5c.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_add_24c459fd04ad
import Theorems.hex_dc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_natCast_864f6fcab797
import Theorems.hex_ae.hex_ad.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_chartPow_ne_zero_53c4f1e3f5a9
import Theorems.hex_66.hex_47.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_exists_flag_dual_ed946381b07c
import Theorems.hex_23.hex_02.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_FlagBundleSectionForms_segreVec_pow_851cfbba86d7
import Theorems.hex_95.hex_79.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_aeval_chartMonoZ_7388c339ad0d
import Theorems.hex_88.hex_b9.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_chartMonoZ_homog_94b18e153b90
import Theorems.hex_ef.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_chart_forms_uniform_bdb7ff8351a1
import Theorems.hex_5e.hex_ba.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GenericProjClosureDivisor_express_forms_e96e5190c062
import Theorems.hex_a4.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_exists_flag_dual_e37895370f52
import Theorems.hex_84.hex_8a.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_SegreFlagCutForms_genVal_flag_efeff923c292
import Theorems.hex_99.hex_0c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_flagLineCoord_flag_810cfc39ee3e
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GenericProjClosureDivisor
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
open FlagBundleSectionForms (chartPow chartPow_ne_zero)
variable {O : Type} [CommRing O] {Ω : Type} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {N M M' : ℕ} {E : Type} [AddCommGroup E] [Module Ω E]
  {Φ : Type} [Field Φ] [Algebra Ω Φ] [Algebra O Φ] [IsScalarTower O Ω Φ]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
theorem _root_.solution (y : (Σ k, ι k) → Ω) (B₁ : ChartBundle O (segreVec y) N E)
    (w w₁ e : Module.Basis (Fin N) Ω E) (x₁ : Fin N → K → ℤ) (hfl₁ : IsFlagFrame y B₁ w₁ x₁)
    (hsame : ∀ i j : Fin N, i < j → w.repr (w₁ i) j = 0) (a₁ : K → ℤ) {L : ℕ}
    (ψ : Fin L → Module.Dual Ω E) (hψ : IsTwistedDualGens y B₁ a₁ ψ)
    (φ : Fin M → Module.Dual Ω E) (φ' : Fin M' → Module.Dual Ω E) (t : Fin N → Φ) (k : ℕ) (hk : k < N)
    (c : ∀ k, ι k) (hc : segreVec y c ≠ 0) (b : Option (Option K))
    (Xv : Fin L → MRing (bundleIdx (bundleIdx ι M) M') O)
    (hXv : ∀ l, IsWeightedHomogeneous (blockWeight (bundleIdx (bundleIdx ι M) M')) (Xv l) (Pi.single b 1))
    (hXval : ∀ l, aeval (flagClosurePt y w e φ φ' t (k + 1)) (Xv l) =
      genVal w (flagCoord w e t (k + 1)) (ψ l)) :
    ∃ (β δ : K → ℕ) (lam : MRing (bundleIdx (bundleIdx ι M) M') O)
      (Y : Fin L → MRing (bundleIdx (bundleIdx ι M) M') O) (c'' : Fin N → Φ),
      (∀ j, 0 ≤ (β j : ℤ) + (x₁ ⟨k, hk⟩ j - a₁ j)) ∧
      _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog lam (Pi.single b 1 + vdeg (fun j => (β j + (x₁ ⟨k, hk⟩ j - a₁ j)).toNat)) ∧
      aeval (flagClosurePt y w e φ φ' t (k + 1)) lam =
        flagLineCoord w₁ w e t (k + 1) ⟨k, hk⟩ *
          aeval (flagClosurePt y w e φ φ' t (k + 1)) (chartMonoZ O M M' c β) ∧
      (∀ l, IsWeightedHomogeneous (blockWeight (bundleIdx (bundleIdx ι M) M')) (Y l)
        (Pi.single b 1 + vdeg δ)) ∧
      (∀ l, chartMonoZ O M M' c δ * Xv l - Y l ∈ Ideal.span {lam}) ∧
      (∀ l, aeval (flagClosurePt y w e φ φ' t (k + 1)) (Y l) = genVal w c'' (ψ l)) ∧
      (∀ i : Fin N, k ≤ (i : ℕ) → c'' i = 0) := by
  classical
  unfold flagClosurePt at hXval ⊢
  have hY : ∀ j, y ⟨j, c j⟩ ≠ 0 := fun j => (Finset.prod_ne_zero_iff.1 hc) j (Finset.mem_univ _)
  have hp := chartPow_ne_zero hY (x₁ ⟨k, hk⟩)

  obtain ⟨ψd, hψint, hψlow, hψk⟩ := SegreFlagCutForms.exists_flag_dual y B₁ w₁ x₁ hfl₁ c hc ⟨k, hk⟩
  obtain ⟨uu, huu, hψd⟩ := hψ.generate c hc ψd hψint
  have hexpr : algebraMap O Ω 1 ^ 0 • (chartPow y c (x₁ ⟨k, hk⟩) • ψd) =
      ∑ l, (uu l * ∏ j, y ⟨j, c j⟩ ^ (x₁ ⟨k, hk⟩ j - a₁ j)) • ψ l := by
    rw [pow_zero, one_smul, hψd, Finset.smul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [smul_smul]
    congr 1
    have hsplit : ∏ j, y ⟨j, c j⟩ ^ (x₁ ⟨k, hk⟩ j - a₁ j) =
        chartPow y c (x₁ ⟨k, hk⟩) * ∏ j, y ⟨j, c j⟩ ^ (-a₁ j) := by
      unfold chartPow
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j _ => ?_
      rw [sub_eq_add_neg, zpow_add₀ (hY j)]
    rw [hsplit]
    ring
  obtain ⟨bG, bH, G, hG, hdeg, hval⟩ := express_forms (M := M) (M' := M') y w φ φ'
    (flagCoord w e t (k + 1)) c hc (1 : O) ψ (chartPow y c (x₁ ⟨k, hk⟩) • ψd) a₁ (x₁ ⟨k, hk⟩) 0 uu huu hexpr
  have hgen : genVal w (flagCoord w e t (k + 1)) (chartPow y c (x₁ ⟨k, hk⟩) • ψd) =
      flagLineCoord w₁ w e t (k + 1) ⟨k, hk⟩ := by
    refine SegreFlagCutForms.genVal_flag w w₁ e hsame t k hk _ (fun j hj => ?_) ?_
    · rw [LinearMap.smul_apply, hψlow j hj, smul_zero]
    · rw [LinearMap.smul_apply, hψk, smul_eq_mul, mul_inv_cancel₀ hp]
  rw [hgen] at hval
  simp only [pow_zero, map_one, one_mul] at hval
  let ρ : K → ℕ := fun j => (a₁ j - x₁ ⟨k, hk⟩ j).toNat
  let β : K → ℕ := bH + ρ
  obtain ⟨lam, hlam⟩ : ∃ lam : MRing (bundleIdx (bundleIdx ι M) M') O,
      lam = (∑ l, Xv l * G l) * chartMonoZ O M M' c ρ := ⟨_, rfl⟩
  have hβ0 : ∀ j, 0 ≤ (β j : ℤ) + (x₁ ⟨k, hk⟩ j - a₁ j) := by
    intro j
    simp only [β, ρ, Pi.add_apply]
    push_cast
    omega
  have hlamh : _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog lam (Pi.single b 1 + vdeg (fun j => (β j + (x₁ ⟨k, hk⟩ j - a₁ j)).toNat)) := by
    have h1 : IsWeightedHomogeneous (blockWeight (bundleIdx (bundleIdx ι M) M')) (∑ l, Xv l * G l)
        (Pi.single b 1 + vdeg bG) :=
      IsWeightedHomogeneous.sum _ _ _ fun l _ => (hXv l).mul (hG l)
    have h2 := h1.mul (chartMonoZ_homog (O := O) (M := M) (M' := M') c ρ)
    have hd : (Pi.single b 1 + vdeg (fun j => (β j + (x₁ ⟨k, hk⟩ j - a₁ j)).toNat) :
        Option (Option K) → ℕ) = Pi.single b 1 + vdeg bG + vdeg ρ := by
      funext o
      rcases o with _ | _ | j
      · simp [vdeg]
      · simp [vdeg]
      · have h3 := hdeg j
        simp only [Pi.add_apply, vdeg, β, ρ]
        omega
    rw [hlam]
    unfold _root_.GroundTheory.Heights₂.Heights.NumbersDVR.IsMultiHomog
    rw [hd]
    exact h2
  have hlamv : aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) lam =
      flagLineCoord w₁ w e t (k + 1) ⟨k, hk⟩ *
        aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (chartMonoZ O M M' c β) := by
    have hs : aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (∑ l, Xv l * G l) =
        ∑ l, aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (G l) *
          genVal w (flagCoord w e t (k + 1)) (ψ l) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ => by rw [map_mul, hXval l, mul_comm]
    rw [hlam, show β = bH + ρ from rfl, chartMonoZ_add, map_mul, map_mul, hs, ← hval]
    ring

  obtain ⟨v₁, hv₁L, hv₁T, hv₁D⟩ : ∃ v ∈ B₁.lat c, (∀ j, (⟨k, hk⟩ : Fin N) < j → w₁.repr v j = 0) ∧
      w₁.repr v ⟨k, hk⟩ = chartPow y c (x₁ ⟨k, hk⟩) := by
    have h := hfl₁.graded c hc ⟨k, hk⟩
    rw [Set.ext_iff] at h
    exact (h (chartPow y c (x₁ ⟨k, hk⟩))).2 ⟨1, one_mem _, (one_mul _).symm⟩
  have hr : ∀ l, ∃ r ∈ chartRing O (segreVec y) c, ψ l v₁ = r * chartPow y c a₁ :=
    fun l => hψ.sections c hc l v₁ hv₁L
  choose r hrA hrv using hr
  obtain ⟨n₂, U, hU⟩ := chart_forms_uniform (O := O) (M := M) (M' := M') y w φ φ'
    (flagCoord w e t (k + 1)) c hc r hrA
  let γ₁ : K → ℕ := fun j => (x₁ ⟨k, hk⟩ j - a₁ j).toNat
  let δ : K → ℕ := β + fun j => n₂ + γ₁ j
  obtain ⟨Y, hYdef⟩ : ∃ Y : Fin L → MRing (bundleIdx (bundleIdx ι M) M') O,
      Y = fun l => chartMonoZ O M M' c δ * Xv l - U l * chartMonoZ O M M' c ρ * lam := ⟨_, rfl⟩
  let A : Ω := ∏ j, y ⟨j, c j⟩ ^ δ j
  let τ : Φ := flagLineCoord w₁ w e t (k + 1) ⟨k, hk⟩
  let c'' : Fin N → Φ := fun i => algebraMap Ω Φ A * (flagCoord w e t (k + 1) i -
    τ * algebraMap Ω Φ ((chartPow y c (x₁ ⟨k, hk⟩))⁻¹) * algebraMap Ω Φ (w.repr v₁ i))
  have hid : A * chartPow y c a₁ =
      (∏ j, y ⟨j, c j⟩ ^ β j) * segreVec y c ^ n₂ * (∏ j, y ⟨j, c j⟩ ^ ρ j) * chartPow y c (x₁ ⟨k, hk⟩) := by
    simp only [A]
    rw [FlagBundleSectionForms.segreVec_pow, ← FlagBundleSectionForms.chartPow_natCast,
      ← FlagBundleSectionForms.chartPow_natCast, ← FlagBundleSectionForms.chartPow_natCast]
    simp only [← FlagBundleSectionForms.chartPow_add hY]
    congr 1
    funext j
    simp only [Pi.add_apply, δ, β, γ₁, ρ]
    push_cast
    omega
  have hψv : ∀ l, ∑ i, algebraMap Ω Φ (w.repr v₁ i) * algebraMap Ω Φ (ψ l (w i)) =
      algebraMap Ω Φ (ψ l v₁) := by
    intro l
    conv_rhs => rw [← w.sum_repr v₁]
    simp only [map_sum, map_smul, smul_eq_mul, map_mul]
  have hΩ : ∀ l, r l * segreVec y c ^ n₂ * (∏ j, y ⟨j, c j⟩ ^ ρ j) * (∏ j, y ⟨j, c j⟩ ^ β j) =
      A * (chartPow y c (x₁ ⟨k, hk⟩))⁻¹ * (r l * chartPow y c a₁) := by
    intro l
    rw [show A * (chartPow y c (x₁ ⟨k, hk⟩))⁻¹ * (r l * chartPow y c a₁) =
      r l * (A * chartPow y c a₁) * (chartPow y c (x₁ ⟨k, hk⟩))⁻¹ by ring, hid]
    field_simp
  have hYv : ∀ l, aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (Y l) = genVal w c'' (ψ l) := by
    intro l
    have h2 := congrArg (algebraMap Ω Φ) (hΩ l)
    simp only [map_mul, map_pow] at h2
    have hL : aeval (pairProjCoord y w φ φ' (flagCoord w e t (k + 1))) (Y l) =
        algebraMap Ω Φ A * genVal w (flagCoord w e t (k + 1)) (ψ l) -
          algebraMap Ω Φ (r l * segreVec y c ^ n₂) * algebraMap Ω Φ (∏ j, y ⟨j, c j⟩ ^ ρ j) *
            (τ * algebraMap Ω Φ (∏ j, y ⟨j, c j⟩ ^ β j)) := by
      rw [hYdef]
      simp only [map_sub, map_mul, hXval, (hU l).2]
      rw [hlamv, aeval_chartMonoZ, aeval_chartMonoZ, aeval_chartMonoZ]
    have hR : genVal w c'' (ψ l) = algebraMap Ω Φ A * genVal w (flagCoord w e t (k + 1)) (ψ l) -
        algebraMap Ω Φ A * τ * algebraMap Ω Φ ((chartPow y c (x₁ ⟨k, hk⟩))⁻¹) *
          algebraMap Ω Φ (ψ l v₁) := by
      rw [← hψv l]
      simp only [genVal, c'', Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [hL, hR, hrv l]
    simp only [map_mul, map_pow]
    linear_combination (-τ) * h2
  have hc'' : ∀ i : Fin N, k ≤ (i : ℕ) → c'' i = 0 := by
    intro i hi
    have hwr : w.repr v₁ i = w₁.repr v₁ ⟨k, hk⟩ * w.repr (w₁ ⟨k, hk⟩) i := by
      rw [repr_eq_sum w w₁ v₁ i, Finset.sum_eq_single ⟨k, hk⟩]
      · intro m _ hm
        rcases lt_or_gt_of_ne hm with h | h
        · have h' : (m : ℕ) < k := h
          rw [hsame m i (by rw [Fin.lt_def]; omega), mul_zero]
        · rw [hv₁T m h, zero_mul]
      · simp
    rcases hi.lt_or_eq with h | h
    · have hfc : flagCoord w e t (k + 1) i = 0 := by
        unfold flagCoord
        rw [if_neg (by omega)]
      have hw0 : w.repr (w₁ ⟨k, hk⟩) i = 0 := hsame _ _ (by rw [Fin.lt_def]; exact h)
      simp only [c'', hfc, hwr, hw0, mul_zero, map_zero, zero_sub, neg_zero]
    · have hi' : i = ⟨k, hk⟩ := Fin.ext h.symm
      subst hi'
      have h1 := flagLineCoord_flag w w₁ e hsame t k hk
      have h2 : flagLineCoord w w e t (k + 1) ⟨k, hk⟩ = flagCoord w e t (k + 1) ⟨k, hk⟩ := by
        unfold flagLineCoord
        rw [Finset.sum_eq_single ⟨k, hk⟩]
        · simp
        · intro j _ hj
          simp [hj]
        · simp
      have hcp : algebraMap Ω Φ ((chartPow y c (x₁ ⟨k, hk⟩))⁻¹) * algebraMap Ω Φ (chartPow y c (x₁ ⟨k, hk⟩)) = 1 := by
        rw [← map_mul, inv_mul_cancel₀ hp, map_one]
      simp only [c'', hwr, hv₁D, ← h2, h1, map_mul]
      linear_combination (-(algebraMap Ω Φ A * τ * algebraMap Ω Φ (w.repr (w₁ ⟨k, hk⟩) ⟨k, hk⟩))) * hcp
  refine ⟨β, δ, lam, Y, c'', hβ0, hlamh, hlamv, fun l => ?_, fun l => ?_, hYv, hc''⟩
  · rw [hYdef]
    have h1 := (chartMonoZ_homog (O := O) (M := M) (M' := M') c δ).mul (hXv l)
    have h2 := ((hU l).1.mul (chartMonoZ_homog (O := O) (M := M) (M' := M') c ρ)).mul hlamh
    have e1 : vdeg δ + Pi.single b 1 = (Pi.single b 1 + vdeg δ : Option (Option K) → ℕ) := add_comm _ _
    have e2 : vdeg (fun _ => n₂) + vdeg ρ + (Pi.single b 1 + vdeg (fun j => (β j + (x₁ ⟨k, hk⟩ j - a₁ j)).toNat)) =
        (Pi.single b 1 + vdeg δ : Option (Option K) → ℕ) := by
      funext o
      rcases o with _ | _ | j
      · simp [vdeg]
      · simp [vdeg]
      · simp only [Pi.add_apply, vdeg, δ, β, γ₁, ρ]
        omega
    rw [e1] at h1
    rw [e2] at h2
    exact (mem_weightedHomogeneousSubmodule _ _ _ _).mp (sub_mem
      ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr h1) ((mem_weightedHomogeneousSubmodule _ _ _ _).mpr h2))
  · rw [hYdef]
    simp only
    rw [sub_sub_cancel]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_span_singleton_self _)
end GroundTheory.Heights₂.Heights.NumbersDVR.SegreFlagCutChartSection
