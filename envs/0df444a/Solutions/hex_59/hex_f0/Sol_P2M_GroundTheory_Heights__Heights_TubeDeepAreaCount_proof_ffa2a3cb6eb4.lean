-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_proof_ffa2a3cb6eb4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:48:25.896177+00:00
-- url     : https://prove2.me/submissions/4c21ddf8-ca44-451f-964e-dc1731b1f441

import Mathlib
import Definitions.hex_a6.hex_9b.Def_ReciprocityTheory_AnalyticForms_AnalyticCharts_Osgood
import Definitions.hex_74.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StTubeDeepAreaCount
import Definitions.hex_de.hex_ba.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_StIsolatedPointsCount
import Definitions.hex_51.hex_d9.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PSheetAreaCompare
import Definitions.hex_2a.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PAreaMultiplicityWeight
import Definitions.hex_68.hex_99.Def_GroundTheory_HeightsAndTheta_Heights_ComplexAnalyticSets_PTubeDeepAreaCount
import Theorems.hex_bc.hex_fb.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_differentiableOn_deepMap_cf3963c3aee3
import Theorems.hex_95.hex_6f.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepMap_9d96a2b44e3b
import Theorems.hex_f5.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_measurable_deepJacDet_6af26ce152ae
import Theorems.hex_ab.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_abs_det_restrictScalars_93dabf98981d
import Theorems.hex_c4.hex_68.Thm_P2M_GroundTheory_Heights__Heights_TubeDeepAreaCount_mem_isolatedFibrePts_7ed4bf8818a1
import Theorems.hex_9b.hex_1c.Thm_P2M_GroundTheory_Heights__Heights_AreaMultiplicityWeight_proof_f6b8c938b125
import Theorems.hex_97.hex_38.Thm_P2M_GroundTheory_Heights__Heights_AreaMultiplicity_proof_4785096b3bf5
import Theorems.hex_73.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_ProjectionFormula_proof_7125d6e08770
import Theorems.hex_ee.hex_df.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_exists_sheet_nhds_3a65cabffced
import Theorems.hex_93.hex_be.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_ofReal_finsum_le_tsum_bbcf4165ad00
import Theorems.hex_c7.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_SheetAreaCompare_proof_7fe9fae1c792
import Theorems.hex_25.hex_89.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_exists_sheet_nhds_e78e98ed3372
import Theorems.hex_eb.hex_90.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_isClosed_zeroSet_b1e5ce62660e
import Theorems.hex_97.hex_65.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_proof_de88497bcca1
import Theorems.hex_20.hex_11.Thm_P2M_GroundTheory_Heights__Heights_SheetSumMeasurable_sheet_eventuallyEq_f5b44630f2f2
import Theorems.hex_ca.hex_c6.Thm_P2M_GroundTheory_Heights__Heights_encard_iUnion_nat_eq_tsum_46bad95e9c62


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open MvPolynomial MeasureTheory Filter Topology Matrix ComplexSets
open scoped ENNReal
noncomputable section
open TubeDeepAreaCount SheetAreaCompare
namespace GroundTheory.Heights₂.Heights
namespace TubeDeepAreaCount
theorem _root_.solution (hB : IsolatedPointsCount.Statement) : TubeDeepAreaCount.Statement := by
  classical
  intro n d J A P R _ _ _
  choose N₀ hN₀ using fun I : Fin d → Fin n => hB n (d + 1) J (phiPoly A P I)
  refine ⟨∑ I, N₀ I, fun g hg hg0 => ?_⟩
  set K : Set (Fin (d + 1) → ℂ) := {z | ∀ i : Fin d, ‖z i.succ‖ ≤ R} with hK
  have hKm : MeasurableSet K := by
    have : IsClosed K := by
      simp only [hK, Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
    exact this.measurableSet
  have hgm : Measurable fun z => ENNReal.ofReal (g z) := ENNReal.measurable_ofReal.comp hg
  set Bl : Set (Fin n → ℂ) := Metric.closedBall 0 R with hBl

  choose σ U W hU hW hσd hσsec hWsh hxW using
    fun x : Fin n → ℂ => exists_sheet_nhds (J := J) (A := A) x
  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable W hW
  obtain ⟨e, he⟩ := (hTc.insert 0).exists_eq_range (Set.insert_nonempty 0 T)
  have hcover : ∀ x, (∃ s, IsSheetAt J A x s) → ∃ k, x ∈ W (e k) := by
    intro x hx
    have : x ∈ ⋃ i ∈ T, W i := hTU ▸ Set.mem_iUnion.2 ⟨x, hxW x hx⟩
    obtain ⟨i, hiT, hxi⟩ := Set.mem_iUnion₂.1 this
    obtain ⟨k, rfl⟩ : i ∈ Set.range e := he ▸ Set.mem_insert_of_mem 0 hiT
    exact ⟨k, hxi⟩

  set E : ℕ → Set (Fin n → ℂ) := fun k => (zeroSet J ∩ Bl) ∩ disjointed (fun k => W (e k)) k with hE
  have hEm : ∀ k, MeasurableSet (E k) := fun k =>
    ((SheetSumMeasurable.isClosed_zeroSet J).measurableSet.inter Metric.isClosed_closedBall.measurableSet).inter
      (MeasurableSet.disjointed (fun k => (hW (e k)).measurableSet) k)
  have hEW : ∀ k, E k ⊆ zeroSet J ∩ W (e k) := fun k x hx =>
    ⟨hx.1.1, disjointed_subset (fun k => W (e k)) k hx.2⟩
  have hEBl : ∀ k, E k ⊆ Bl := fun k x hx => hx.1.2
  have hEdisj : Pairwise fun k k' => Disjoint (E k) (E k') := fun k k' hkk' =>
    (disjoint_disjointed (fun k => W (e k)) hkk').mono Set.inter_subset_right Set.inter_subset_right
  have hEcover : ∀ x, (∃ s, IsSheetAt J A x s) → x ∈ Bl → ∃ k, x ∈ E k := by
    intro x hx hxB
    obtain ⟨m, hm⟩ := hcover x hx
    have hxZ : x ∈ zeroSet J := by
      obtain ⟨s, U₀, -, hxU₀, -, hsx, hsec, -⟩ := hx
      rw [← hsx]
      exact (hsec _ hxU₀).2
    have : x ∈ ⋃ k, disjointed (fun k => W (e k)) k := by
      rw [iUnion_disjointed]
      exact Set.mem_iUnion.2 ⟨m, hm⟩
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 this
    exact ⟨k, ⟨hxZ, hxB⟩, hk⟩

  set σ' : ℕ → (Fin (d + 1) → ℂ) → Fin n → ℂ := fun k => (U (e k)).piecewise (σ (e k)) fun _ => 0
    with hσ'
  have hσ'm : ∀ k, Measurable (σ' k) := fun k =>
    (hσd (e k)).continuousOn.measurable_piecewise continuousOn_const (hU (e k)).measurableSet
  have hσ'eq : ∀ k, ∀ y ∈ U (e k), σ' k y = σ (e k) y := fun k y hy => by
    simp [hσ', Set.piecewise_eq_of_mem _ _ _ hy]
  have hσ'deep : ∀ k I, ∀ y ∈ U (e k), deepMap P (σ' k) I y = deepMap P (σ (e k)) I y := fun k I y hy => by
    simp only [deepMap, hσ'eq k y hy]
  set B : ℕ → Set (Fin (d + 1) → ℂ) := fun k => U (e k) ∩ σ' k ⁻¹' E k with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k =>
    (hU (e k)).measurableSet.inter (hσ'm k (hEm k))
  have hBmem : ∀ k y, y ∈ B k ↔ y ∈ U (e k) ∧ σ (e k) y ∈ E k := by
    intro k y
    constructor
    · rintro ⟨hy, hy'⟩
      exact ⟨hy, by simpa [Set.mem_preimage, hσ'eq k y hy] using hy'⟩
    · rintro ⟨hy, hy'⟩
      exact ⟨hy, by simpa [Set.mem_preimage, hσ'eq k y hy] using hy'⟩

  set G : ℕ → (Fin (d + 1) → ℂ) → ℝ≥0∞ := fun k y => ∑ I : Fin d → Fin n,
      ENNReal.ofReal (‖deepJacDet P (σ (e k)) I y‖ ^ 2) * ENNReal.ofReal (g (deepMap P (σ' k) I y)) with hG
  have hGm : ∀ k, Measurable (G k) := fun k => Finset.measurable_sum _ fun I _ =>
    (ENNReal.measurable_ofReal.comp ((measurable_deepJacDet P _ I).norm.pow_const 2)).mul
      (hgm.comp (measurable_deepMap P I (hσ'm k)))

  set t : (Fin (d + 1) → ℂ) → (Fin n → ℂ) → ℝ := fun y x => if hx : ∃ s, IsSheetAt J A x s then
      Bl.indicator (fun _ => (1 : ℝ)) x * ∑ I : Fin d → Fin n,
        ‖deepJacDet P hx.choose I y‖ ^ 2 * g (deepMap P hx.choose I y) else 0 with ht
  have ht0 : ∀ y x, 0 ≤ t y x := by
    intro y x
    simp only [ht]
    split_ifs
    · exact mul_nonneg (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        (Finset.sum_nonneg fun I _ => mul_nonneg (sq_nonneg _) (hg0 _))
    · exact le_rfl
  have htE : ∀ k x, x ∈ E k →
      ENNReal.ofReal (t (A *ᵥ x) x) = G k (A *ᵥ x) ∧ A *ᵥ x ∈ B k ∧ σ (e k) (A *ᵥ x) = x := by
    intro k x hx
    obtain ⟨hAU, hsh⟩ := hWsh (e k) x (hEW k hx)
    have hsx : σ (e k) (A *ᵥ x) = x := by
      obtain ⟨-, -, -, -, hsx, -⟩ := hsh
      exact hsx
    have hex : ∃ s, IsSheetAt J A x s := ⟨_, hsh⟩
    have hev := SheetSumMeasurable.sheet_eventuallyEq hsh hex.choose_spec
    have hmev : ∀ I, deepMap P hex.choose I =ᶠ[𝓝 (A *ᵥ x)] deepMap P (σ (e k)) I := fun I => by
      filter_upwards [hev] with w hw
      simp only [deepMap, hw]
    have hJ : ∀ I, deepJacDet P hex.choose I (A *ᵥ x) = deepJacDet P (σ (e k)) I (A *ᵥ x) := fun I => by
      unfold deepJacDet
      rw [(hmev I).fderiv_eq]
    have hM : ∀ I, deepMap P hex.choose I (A *ᵥ x) = deepMap P (σ' k) I (A *ᵥ x) := fun I => by
      rw [(hmev I).eq_of_nhds, hσ'deep k I _ hAU]
    refine ⟨?_, (hBmem k _).2 ⟨hAU, hsx.symm ▸ hx⟩, hsx⟩
    simp only [ht, dif_pos hex, Set.indicator_of_mem (hEBl k hx), one_mul, hG, hJ, hM]
    rw [ENNReal.ofReal_sum_of_nonneg fun I _ => mul_nonneg (sq_nonneg _) (hg0 _)]
    exact Finset.sum_congr rfl fun I _ => ENNReal.ofReal_mul (sq_nonneg _)

  have hpt : ∀ y, ENNReal.ofReal (sheetSum J A (fun x s => Bl.indicator (fun _ => (1 : ℝ)) x *
      ∑ I : Fin d → Fin n, ‖deepJacDet P s I y‖ ^ 2 * g (deepMap P s I y)) y) ≤
      ∑' k, (B k).indicator (G k) y := by
    intro y
    have hS : sheetSum J A (fun x s => Bl.indicator (fun _ => (1 : ℝ)) x *
        ∑ I : Fin d → Fin n, ‖deepJacDet P s I y‖ ^ 2 * g (deepMap P s I y)) y =
        ∑ᶠ x, (fibre J A y).indicator (t y) x := by
      unfold sheetSum
      rw [finsum_mem_def]
    have hnn : ∀ x, 0 ≤ (fibre J A y).indicator (t y) x := fun x =>
      Set.indicator_nonneg (fun x _ => ht0 y x) x
    rw [hS]
    calc ENNReal.ofReal (∑ᶠ x, (fibre J A y).indicator (t y) x)
        ≤ ∑' x, ENNReal.ofReal ((fibre J A y).indicator (t y) x) := ofReal_finsum_le_tsum _ hnn
      _ ≤ ∑' x, ∑' k, (E k ∩ fibre J A y).indicator (fun x => ENNReal.ofReal (t y x)) x := by
        refine ENNReal.tsum_le_tsum fun x => ?_
        by_cases hxf : x ∈ fibre J A y
        · by_cases hx : (∃ s, IsSheetAt J A x s) ∧ x ∈ Bl
          · obtain ⟨k, hk⟩ := hEcover x hx.1 hx.2
            rw [Set.indicator_of_mem hxf]
            exact (Set.indicator_of_mem (show x ∈ E k ∩ fibre J A y from ⟨hk, hxf⟩)
              (fun x => ENNReal.ofReal (t y x))).symm.le.trans (ENNReal.le_tsum k)
          · have : t y x = 0 := by
              simp only [ht]
              split_ifs with h
              · rw [Set.indicator_of_notMem (fun hB => hx ⟨h, hB⟩), zero_mul]
              · rfl
            rw [Set.indicator_of_mem hxf, this, ENNReal.ofReal_zero]
            exact zero_le
        · rw [Set.indicator_of_notMem hxf, ENNReal.ofReal_zero]
          exact zero_le
      _ = ∑' k, ∑' x, (E k ∩ fibre J A y).indicator (fun x => ENNReal.ofReal (t y x)) x :=
        ENNReal.tsum_comm
      _ ≤ ∑' k, (B k).indicator (G k) y := by
        refine ENNReal.tsum_le_tsum fun k => ?_
        rw [tsum_eq_single (σ (e k) y)]
        · by_cases hm : σ (e k) y ∈ E k ∩ fibre J A y
          · rw [Set.indicator_of_mem hm]
            obtain ⟨h1, h2, -⟩ := htE k _ hm.1
            have hAy : A *ᵥ σ (e k) y = y := hm.2.2
            rw [hAy] at h1 h2
            rw [h1, Set.indicator_of_mem h2]
          · rw [Set.indicator_of_notMem hm]
            exact zero_le
        · intro x hne
          refine Set.indicator_of_notMem (fun hx => hne ?_) _
          obtain ⟨-, -, hsx⟩ := htE k x hx.1
          have hAx : A *ᵥ x = y := hx.2.2
          rw [← hAx, hsx]

  set C : ℕ → (Fin d → Fin n) → Set (Fin (d + 1) → ℂ) := fun k I =>
    B k ∩ {y | deepJacDet P (σ (e k)) I y ≠ 0} with hC
  have hCm : ∀ k I, MeasurableSet (C k I) := fun k I =>
    (hBm k).inter ((measurable_deepJacDet P _ I) (measurableSet_singleton 0).compl)
  set cnt : ℕ → (Fin d → Fin n) → (Fin (d + 1) → ℂ) → ℝ≥0∞ := fun k I z =>
    (({y ∈ C k I | deepMap P (σ (e k)) I y = z}.encard : ℕ∞) : ℝ≥0∞) with hcnt
  have hdiff : ∀ k I, ∀ y ∈ C k I, HasFDerivWithinAt (deepMap P (σ (e k)) I)
      ((fderiv ℂ (deepMap P (σ (e k)) I) y).restrictScalars ℝ) (C k I) y := fun k I y hy =>
    (((differentiableOn_deepMap P I (hσd (e k))).differentiableAt
      ((hU (e k)).mem_nhds hy.1.1)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hAW : ∀ k I, AEMeasurable (cnt k I) ∧ ∀ g₀ : (Fin (d + 1) → ℂ) → ℝ≥0∞, Measurable g₀ →
      ∫⁻ y in C k I, g₀ (deepMap P (σ (e k)) I y) *
          ENNReal.ofReal |((fderiv ℂ (deepMap P (σ (e k)) I) y).restrictScalars ℝ).det| =
        ∫⁻ z, cnt k I z * g₀ z := fun k I =>
    AreaMultiplicityWeight.proof (Fin (d + 1) → ℂ) volume (C k I) (deepMap P (σ (e k)) I)
      (fun y => (fderiv ℂ (deepMap P (σ (e k)) I) y).restrictScalars ℝ) (hCm k I) (hdiff k I)
  have hpiece : ∀ k, ∫⁻ y, (B k).indicator (G k) y = ∑ I, ∫⁻ z, cnt k I z * ENNReal.ofReal (g z) := by
    intro k
    rw [lintegral_indicator (hBm k)]
    simp only [hG]
    refine (lintegral_finsetSum _ fun I _ => ?_).trans (Finset.sum_congr rfl fun I _ => ?_)
    · exact (ENNReal.measurable_ofReal.comp ((measurable_deepJacDet P _ I).norm.pow_const 2)).mul
        (hgm.comp (measurable_deepMap P I (hσ'm k)))
    · rw [← (hAW k I).2 _ hgm, ← lintegral_indicator (hBm k), ← lintegral_indicator (hCm k I)]
      refine lintegral_congr fun y => ?_
      by_cases hyC : y ∈ C k I
      · rw [Set.indicator_of_mem hyC.1, Set.indicator_of_mem hyC, abs_det_restrictScalars,
          hσ'deep k I y hyC.1.1, mul_comm]
        rfl
      · rw [Set.indicator_of_notMem hyC]
        by_cases hyB : y ∈ B k
        · rw [Set.indicator_of_mem hyB]
          have : deepJacDet P (σ (e k)) I y = 0 := by
            by_contra h
            exact hyC ⟨hyB, h⟩
          simp [this]
        · rw [Set.indicator_of_notMem hyB]

  have hcount : ∀ I z, ∑' k, cnt k I z ≤ K.indicator (fun _ => (N₀ I : ℝ≥0∞)) z := by
    intro I z
    set S : ℕ → Set (Fin (d + 1) → ℂ) := fun k => {y ∈ C k I | deepMap P (σ (e k)) I y = z} with hS
    have hinj : ∀ k, Set.InjOn (σ (e k)) (S k) := fun k y hy y' hy' h =>
      calc y = A *ᵥ σ (e k) y := ((hσsec (e k) y hy.1.1.1).1).symm
        _ = A *ᵥ σ (e k) y' := by rw [h]
        _ = y' := (hσsec (e k) y' hy'.1.1.1).1
    have himg : ∀ k, σ (e k) '' S k ⊆ isolatedFibrePts J (phiPoly A P I) z ∩ E k := by
      rintro k _ ⟨y, hy, rfl⟩
      have hyU : y ∈ U (e k) := hy.1.1.1
      have hxE : σ (e k) y ∈ E k := ((hBmem k y).1 hy.1.1).2
      obtain ⟨-, hsh⟩ := hWsh (e k) _ (hEW k hxE)
      have hAy : A *ᵥ σ (e k) y = y := (hσsec (e k) y hyU).1
      have := mem_isolatedFibrePts P I hsh (by rw [hAy]; exact hy.1.2)
      rw [hAy, hy.2] at this
      exact ⟨this, hxE⟩
    have hK' : ∀ k, ∀ y ∈ S k, z ∈ K := by
      intro k y hy i
      have hball : σ (e k) y ∈ Bl := hEBl k ((hBmem k y).1 hy.1.1).2
      rw [← hy.2]
      simp only [deepMap, Matrix.cons_val_succ]
      exact (norm_le_pi_norm (σ (e k) y) (I i)).trans (mem_closedBall_zero_iff.1 hball)
    have hcS : ∀ k, cnt k I z = (((σ (e k) '' S k).encard : ℕ∞) : ℝ≥0∞) := fun k => by
      rw [(hinj k).encard_image]
    by_cases hz : z ∈ K
    · rw [Set.indicator_of_mem hz, tsum_congr hcS, ← encard_iUnion_nat_eq_tsum _
        (fun k k' hkk' => (hEdisj hkk').mono ((himg k).trans Set.inter_subset_right)
          ((himg k').trans Set.inter_subset_right))]
      have hsub : (⋃ k, σ (e k) '' S k) ⊆ isolatedFibrePts J (phiPoly A P I) z :=
        Set.iUnion_subset fun k => (himg k).trans Set.inter_subset_left
      calc (((⋃ k, σ (e k) '' S k).encard : ℕ∞) : ℝ≥0∞)
          ≤ (((isolatedFibrePts J (phiPoly A P I) z).encard : ℕ∞) : ℝ≥0∞) := by
            exact_mod_cast Set.encard_le_encard hsub
        _ ≤ (N₀ I : ℝ≥0∞) := by exact_mod_cast hN₀ I z
    · rw [Set.indicator_of_notMem hz]
      have h0 : ∀ k, cnt k I z = 0 := fun k => by
        have : S k = ∅ := Set.eq_empty_of_forall_notMem fun y hy => hz (hK' k y hy)
        rw [hcS k, this]
        simp
      simp [h0]
  calc ∫⁻ y, ENNReal.ofReal (sheetSum J A (fun x s => Bl.indicator (fun _ => (1 : ℝ)) x *
        ∑ I : Fin d → Fin n, ‖deepJacDet P s I y‖ ^ 2 * g (deepMap P s I y)) y)
      ≤ ∫⁻ y, ∑' k, (B k).indicator (G k) y := lintegral_mono hpt
    _ = ∑' k, ∫⁻ y, (B k).indicator (G k) y :=
        lintegral_tsum fun k => ((hGm k).indicator (hBm k)).aemeasurable
    _ = ∑' k, ∑ I, ∫⁻ z, cnt k I z * ENNReal.ofReal (g z) := tsum_congr hpiece
    _ = ∑ I, ∑' k, ∫⁻ z, cnt k I z * ENNReal.ofReal (g z) :=
        Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    _ = ∑ I, ∫⁻ z, (∑' k, cnt k I z) * ENNReal.ofReal (g z) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← lintegral_tsum (f := fun k z => cnt k I z * ENNReal.ofReal (g z))
          fun k => (hAW k I).1.mul hgm.aemeasurable]
        simp_rw [ENNReal.tsum_mul_right]
    _ ≤ ∑ I, ∫⁻ z, K.indicator (fun _ => (N₀ I : ℝ≥0∞)) z * ENNReal.ofReal (g z) :=
        Finset.sum_le_sum fun I _ => lintegral_mono fun z => by
          gcongr
          exact hcount I z
    _ = ∑ I, (N₀ I : ℝ≥0∞) * ∫⁻ z in K, ENNReal.ofReal (g z) := by
        refine Finset.sum_congr rfl fun I _ => ?_
        rw [← lintegral_const_mul _ hgm, ← lintegral_indicator hKm]
        refine lintegral_congr fun z => ?_
        by_cases hz : z ∈ K <;> simp [hz]
    _ = ((∑ I, N₀ I : ℕ) : ℝ≥0∞) * ∫⁻ z in K, ENNReal.ofReal (g z) := by
        rw [Nat.cast_sum, Finset.sum_mul]
end TubeDeepAreaCount
end GroundTheory.Heights₂.Heights
