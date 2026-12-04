-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_proof_44e37dd58fcb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T13:40:33.911059+00:00
-- url     : https://prove2.me/submissions/04128e0f-4246-46f2-a79c-9f99c094e7c1

import Mathlib
import Definitions.hex_18.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_StatementsCoverInt
import Definitions.hex_df.hex_79.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Degree
import Definitions.hex_c9.hex_6f.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PLCurveA
import Definitions.hex_4e.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_PCoverChartLIntegral
import Theorems.hex_4f.hex_af.Thm_P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_exists_local_data_5784ec2a48f6
import Theorems.hex_bc.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_measurableSet_piece_35bf42420ffc
import Theorems.hex_76.hex_d1.Thm_P2M_GroundTheory_Heights__Heights_FourB_CoverChartLIntegral_piece_eq_badaa7e2ef80
import Theorems.hex_45.hex_ec.Thm_ReciprocityTheory_AnForm_M_PLC_continuous_of_smooth
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FourB
open ReciprocityTheory.AnForm.M MeasureTheory Topology
noncomputable section
open GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
theorem _root_.solution : CoverChartLIntegral.Statement := by
  intro e X _ _ A χ q M₀ Δ d hyp g hg
  obtain ⟨hM, hholo, hΔ, ⟨hmaps, hcov⟩, hfib⟩ := hyp
  rcases M₀.eq_empty_or_nonempty with hM0 | ⟨x0, hx0⟩
  · have hd : (d : ENNReal) * ∫⁻ z in Δᶜ, g z = 0 := by
      by_cases hne : (Δᶜ : Set (Fin e → ℂ)).Nonempty
      · obtain ⟨z, hz⟩ := hne
        have h := hfib z hz
        rw [hM0, Set.empty_inter, Set.encard_empty] at h
        have hd0 : d = 0 := by exact_mod_cast h.symm
        simp [hd0]
      · rw [Set.not_nonempty_iff_eq_empty.1 hne, Measure.restrict_empty, lintegral_zero_measure,
          mul_zero]
    rw [hd]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hM0, Set.preimage_empty, Set.inter_empty, Measure.restrict_empty, lintegral_zero_measure]
  have : Nonempty X := ⟨x0⟩
  have : Nonempty (Δᶜ : Set (Fin e → ℂ)) := ⟨⟨q x0, hmaps hx0⟩⟩
  choose U hUo hzU hUΔ W s hWo hWM hWd hWc hsc hsU hsW using
    exists_local_data hM hΔ hmaps hcov hfib

  obtain ⟨T, hTc, hTU⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun z : (Δᶜ : Set (Fin e → ℂ)) => U z) fun z => hUo z
  obtain ⟨c, hc⟩ := Set.countable_iff_exists_subset_range.1 hTc
  set Un : ℕ → Set (Fin e → ℂ) := fun n => U (c n) with hUn
  set B := disjointed Un with hBdef
  have hBm : ∀ n, MeasurableSet (B n) :=
    MeasurableSet.disjointed fun n => (hUo (c n)).measurableSet
  have hBU : ∀ n, B n ⊆ U (c n) := disjointed_subset Un
  have hBd : Pairwise (Function.onFun Disjoint B) := disjoint_disjointed Un
  have hBcov : (⋃ n, B n) = Δᶜ := by
    rw [iUnion_disjointed]
    refine subset_antisymm (Set.iUnion_subset fun n => hUΔ (c n)) fun z hz => ?_
    have hz' : z ∈ ⋃ w, U w := Set.mem_iUnion.2 ⟨⟨z, hz⟩, hzU ⟨z, hz⟩⟩
    rw [← hTU] at hz'
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 hz'
    obtain ⟨n, rfl⟩ := hc hw
    exact Set.mem_iUnion.2 ⟨n, hzw⟩

  have hchart : ∀ j : Fin A.n,
      ∫⁻ y in (A.chart j).target ∩ (A.chart j).symm ⁻¹' M₀,
          ENNReal.ofReal (χ.χ j ((A.chart j).symm y)) *
            ENNReal.ofReal (‖LinearMap.det (fderiv ℂ (q ∘ (A.chart j).symm) y :
              (Fin e → ℂ) →ₗ[ℂ] (Fin e → ℂ))‖ ^ 2) * g (q ((A.chart j).symm y)) =
        ∑' p : ℕ × Fin d, ∫⁻ u in B p.1, ENNReal.ofReal (χ.χ j (s (c p.1) p.2 u)) * g u := by
    intro j
    set D : ℕ × Fin d → Set (Fin e → ℂ) := fun p =>
      ((A.chart j).target ∩ (A.chart j).symm ⁻¹' W (c p.1) p.2) ∩
        (q ∘ (A.chart j).symm) ⁻¹' B p.1 with hD
    have hDu : (A.chart j).target ∩ (A.chart j).symm ⁻¹' M₀ = ⋃ p, D p := by
      ext y
      constructor
      · rintro ⟨hyt, hyM⟩
        have hq : q ((A.chart j).symm y) ∈ ⋃ n, B n := by rw [hBcov]; exact hmaps hyM
        obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hq
        obtain ⟨i, hi⟩ := hWc (c n) _ hyM (hBU n hn)
        exact Set.mem_iUnion.2 ⟨(n, i), ⟨hyt, hi⟩, hn⟩
      · intro hy
        obtain ⟨p, hp⟩ := Set.mem_iUnion.1 hy
        exact ⟨hp.1.1, hWM _ _ hp.1.2⟩
    have hDd : Pairwise (Function.onFun Disjoint D) := by
      rintro ⟨n, i⟩ ⟨n', i'⟩ hne
      refine Set.disjoint_left.2 fun y hy hy' => ?_
      by_cases hn : n = n'
      · subst hn
        have hi : i ≠ i' := fun h => hne (by rw [h])
        exact Set.disjoint_left.1 (hWd (c n) hi) hy.1.2 hy'.1.2
      · exact Set.disjoint_left.1 (hBd hn) hy.2 hy'.2
    rw [hDu, lintegral_iUnion (fun p => measurableSet_piece j hholo (hWo _ _) (hWM _ _) (hBm _))
      hDd]
    refine tsum_congr fun p => ?_
    exact piece_eq χ j hholo (hWo _ _) (hWM _ _) (hUo _) (hBm _) (hBU _) (hsc _ _) (hsU _ _)
      (hsW _ _) g

  have hsum : ∀ p : ℕ × Fin d,
      ∑ j, ∫⁻ u in B p.1, ENNReal.ofReal (χ.χ j (s (c p.1) p.2 u)) * g u = ∫⁻ u in B p.1, g u := by
    intro p
    rw [← lintegral_finsetSum']
    · refine lintegral_congr fun u => ?_
      rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun j _ => χ.nonneg j _, χ.sum_eq_one,
        ENNReal.ofReal_one, one_mul]
    · intro j _
      have hχc : Continuous (χ.χ j) := PLC.continuous_of_smooth A (χ.smooth j)
      have h1 : AEMeasurable (fun u => χ.χ j (s (c p.1) p.2 u)) (volume.restrict (U (c p.1))) :=
        (hχc.comp_continuousOn (hsc _ _)).aemeasurable (hUo _).measurableSet
      exact ((ENNReal.measurable_ofReal.comp_aemeasurable h1).mono_measure
        (Measure.restrict_mono (hBU _) le_rfl)).mul hg.aemeasurable
  simp_rw [hchart]
  rw [← Summable.tsum_finsetSum fun j _ => ENNReal.summable]
  simp_rw [hsum]
  rw [ENNReal.tsum_prod']
  simp_rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [ENNReal.tsum_mul_left, ← lintegral_iUnion hBm hBd, hBcov]
end GroundTheory.Heights₂.Heights.FourB.CoverChartLIntegral
