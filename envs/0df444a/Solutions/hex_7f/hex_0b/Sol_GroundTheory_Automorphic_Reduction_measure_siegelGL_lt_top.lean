-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.measure_siegelGL_lt_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:06:10.015042+00:00
-- url     : https://prove2.me/submissions/c4c6d854-5ded-4312-8776-5b66c2f19f8d

import Mathlib
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Definitions.hex_31.hex_24.Def_GroundTheory_AutomorphicForms_RealIwasawaIntegration
import Definitions.hex_4e.hex_f2.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeGL
import Theorems.hex_22.hex_7b.Thm_GroundTheory_Automorphic_Reduction_coe_expDiag
import Theorems.hex_00.hex_c7.Thm_GroundTheory_Automorphic_Reduction_isHaarMeasure_map_expDiag
import Theorems.hex_12.hex_70.Thm_GroundTheory_Automorphic_Reduction_ANK_unique
import Theorems.hex_58.hex_96.Thm_GroundTheory_Automorphic_Reduction_apply_self_ne_zero_of_isUpperTriangular
import Theorems.hex_76.hex_c2.Thm_GroundTheory_Automorphic_Reduction_exists_ANK_of_siegel
import Theorems.hex_38.hex_7f.Thm_GroundTheory_Automorphic_Reduction_norm_det_siegel
import Theorems.hex_fc.hex_98.Thm_GroundTheory_Automorphic_Reduction_isClosed_siegelGL
import Theorems.hex_3c.hex_59.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_castSucc
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_f6.hex_c6.Thm_GroundTheory_Automorphic_Reduction_lintegral_chamber_lt_top
import Theorems.hex_ad.hex_41.Thm_GroundTheory_Automorphic_coe_diagConj
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_01.hex_fa.Thm_GroundTheory_Automorphic_continuous_diagConj
import Theorems.hex_48.hex_65.Thm_GroundTheory_Automorphic_continuous_iwasawaDelta_diagPos
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_ac.hex_5d.Thm_GroundTheory_Automorphic_iwasawaDelta_diagPosOf
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
import Theorems.hex_10.hex_be.Thm_GroundTheory_Automorphic_map_diagConj_haar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last
attribute [local simp] GroundTheory.Automorphic.coe_diagConj
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one



set_option autoImplicit false
open MeasureTheory Measure Set Matrix
open scoped NNReal ENNReal
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {𝕜 : Type*} [RCLike 𝕜] {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
variable {m : ℕ}
variable [MeasurableSpace (GL (Fin (m + 1)) 𝕜)] [BorelSpace (GL (Fin (m + 1)) 𝕜)]
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution [MeasurableSpace (unitaryGroup (Fin (m + 1)) 𝕜)]
    [BorelSpace (unitaryGroup (Fin (m + 1)) 𝕜)] (μ : Measure (GL (Fin (m + 1)) 𝕜))
    (hANK : ∀ (μK : Measure (unitaryGroup (Fin (m + 1)) 𝕜)) [μK.IsHaarMeasure]
      (μA : Measure (diagPosSubgroup (Fin (m + 1)) 𝕜)) [μA.IsHaarMeasure]
      (μN : Measure (upperUnipotentSubgroup (Fin (m + 1)) 𝕜)) [μN.IsHaarMeasure],
      ∃ c : ℝ≥0, c ≠ 0 ∧ ∀ f : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞, Measurable f →
        ∫⁻ g, f g ∂μ = c * ∫⁻ a, ∫⁻ u, ∫⁻ k, f (a * u * Unitary.toUnits k) ∂μK ∂μN ∂μA)
    {ω : Set (GL (Fin (m + 1)) 𝕜)} (hω : IsCompact ω)
    (hωB : ∀ b ∈ ω, (b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜).IsUpperTriangular)
    {t c₁ c₂ : ℝ} (ht : 0 < t) (hc₁ : 0 < c₁) :
    μ (siegelGL ω t c₁ c₂) < ⊤ := by
  classical
  have hent : ∀ i j, Continuous fun g : GL (Fin (m + 1)) 𝕜 =>
      (g : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i j := fun i j =>
    (continuous_apply_apply i j).comp (Units.continuous_val (M := Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜))
  have hb0 : ∀ b ∈ ω, ∀ i, (b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i ≠ 0 := fun b hb i =>
    apply_self_ne_zero_of_isUpperTriangular (hωB b hb) i

  obtain ⟨M, hM0, hM⟩ : ∃ M : ℝ, 0 < M ∧ ∀ b ∈ ω, ∀ l : Fin m,
      ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.succ l.succ‖ ≤
        M * ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖ := by
    have hcont : ContinuousOn (fun b : GL (Fin (m + 1)) 𝕜 => ∑ l : Fin m,
        ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.succ l.succ‖ /
          ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖) ω :=
      continuousOn_finset_sum _ fun l _ => ContinuousOn.div (hent _ _).norm.continuousOn
        (hent _ _).norm.continuousOn fun b hb => norm_ne_zero_iff.2 (hb0 b hb _)
    obtain ⟨B, hB⟩ := hω.exists_bound_of_continuousOn hcont
    refine ⟨max B 1, lt_of_lt_of_le one_pos (le_max_right _ _), fun b hb l => ?_⟩
    have hpos : 0 < ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖ :=
      norm_pos_iff.2 (hb0 b hb _)
    rw [← div_le_iff₀ hpos]
    calc _ ≤ ∑ l : Fin m, ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.succ l.succ‖ /
          ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖ :=
          Finset.single_le_sum (f := fun l => ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.succ l.succ‖ /
            ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖)
            (fun _ _ => by positivity) (Finset.mem_univ l)
      _ ≤ B := (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using hB b hb)
      _ ≤ max B 1 := le_max_left _ _
  set s : ℝ := t / M with hs
  have hs0 : 0 < s := div_pos ht hM0

  set Vset : Set (StrictUpperIndex (Fin (m + 1)) → 𝕜) :=
    (fun b : GL (Fin (m + 1)) 𝕜 => unipotentPart (b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜)) '' ω
    with hVset
  have hVc : IsCompact Vset := hω.image_of_continuousOn (continuousOn_pi.2 fun p =>
    ContinuousOn.div (hent _ _).continuousOn (hent _ _).continuousOn fun b hb => hb0 b hb _)
  set Nc : Set (upperUnipotentSubgroup (Fin (m + 1)) 𝕜) := unipotentCoordsHomeomorph '' Vset
    with hNc
  have hNcc : IsCompact Nc := hVc.image unipotentCoordsHomeomorph.continuous
  have hNcm : MeasurableSet Nc := hNcc.isClosed.measurableSet

  set R : Set (diagPosSubgroup (Fin (m + 1)) 𝕜) := {a |
    (∀ l : Fin m, s * RCLike.re (((a : GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.succ l.succ) ≤
      RCLike.re (((a : GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc)) ∧
    c₁ ≤ ∏ i, RCLike.re (((a : GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i) ∧
    ∏ i, RCLike.re (((a : GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i) ≤ c₂} with hR
  have hentA : ∀ i j, Continuous fun a : diagPosSubgroup (Fin (m + 1)) 𝕜 =>
      RCLike.re (((a : GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i j) := fun i j =>
    RCLike.continuous_re.comp ((hent i j).comp continuous_subtype_val)
  have hRc : IsClosed R := by
    rw [hR]
    simp only [Set.setOf_and]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
    · simp only [setOf_forall]
      exact isClosed_iInter fun l => isClosed_le (continuous_const.mul (hentA _ _)) (hentA _ _)
    · exact isClosed_le continuous_const (continuous_finsetProd _ fun i _ => hentA i i)
    · exact isClosed_le (continuous_finsetProd _ fun i _ => hentA i i) continuous_const
  have hRm : MeasurableSet R := hRc.measurableSet

  have hpt : ∀ (a : diagPosSubgroup (Fin (m + 1)) 𝕜) (u : upperUnipotentSubgroup (Fin (m + 1)) 𝕜)
      (k : unitaryGroup (Fin (m + 1)) 𝕜),
      (siegelGL ω t c₁ c₂).indicator (1 : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞)
        ((a : GL (Fin (m + 1)) 𝕜) * (u : GL (Fin (m + 1)) 𝕜) * Unitary.toUnits k) ≤
        R.indicator (1 : diagPosSubgroup (Fin (m + 1)) 𝕜 → ℝ≥0∞) a *
          Nc.indicator (1 : upperUnipotentSubgroup (Fin (m + 1)) 𝕜 → ℝ≥0∞) (diagConj a u) := by
    intro a u k
    by_cases hS : (a : GL (Fin (m + 1)) 𝕜) * (u : GL (Fin (m + 1)) 𝕜) * Unitary.toUnits k ∈
      siegelGL ω t c₁ c₂
    swap
    · rw [indicator_of_notMem hS]; exact zero_le
    obtain ⟨hd1, hd2, b, hbω, r, hr, k₀, hg⟩ := hS
    obtain ⟨a', u', k', heq', hdiag', hconj'⟩ := exists_ANK_of_siegel (hωB b hbω) r k₀
    obtain ⟨rfl, rfl⟩ := ANK_unique (hg.trans heq')
    have hre : ∀ i, RCLike.re (((a : GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i) =
        ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i‖ * r.1 i := fun i => by
      rw [hdiag' i, RCLike.ofReal_re]
    have hdet := norm_det_siegel (hωB b hbω) r k₀
    rw [hg, hdet] at hd1 hd2
    have haR : a ∈ R := by
      refine ⟨fun l => ?_, ?_, ?_⟩
      · rw [hre, hre]
        have h1 := hM b hbω l
        have h2 := hr l
        have hb1 : 0 ≤ ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖ := norm_nonneg _
        have hr1 := (r.2 l.succ).le
        calc s * (‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.succ l.succ‖ * r.1 l.succ)
            ≤ s * (M * ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖ * r.1 l.succ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 hr1) hs0.le
          _ = ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖ * (t * r.1 l.succ) := by
              rw [hs]; field_simp
          _ ≤ ‖(b : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) l.castSucc l.castSucc‖ * r.1 l.castSucc :=
              mul_le_mul_of_nonneg_left h2 hb1
      · simp only [hre]; exact hd1
      · simp only [hre]; exact hd2
    have hnc : diagConj a u ∈ Nc := by
      rw [hconj']
      exact ⟨_, ⟨b, hbω, rfl⟩, rfl⟩
    rw [indicator_of_mem (show _ ∈ siegelGL ω t c₁ c₂ from ⟨by rw [hg, hdet]; exact hd1,
      by rw [hg, hdet]; exact hd2, b, hbω, r, hr, k₀, hg⟩), indicator_of_mem haR,
      indicator_of_mem hnc]
    simp

  set μK : Measure (unitaryGroup (Fin (m + 1)) 𝕜) := Measure.haar with hμK
  set μN : Measure (upperUnipotentSubgroup (Fin (m + 1)) 𝕜) := Measure.haar with hμN
  haveI := isHaarMeasure_map_expDiag (𝕜 := 𝕜) (m := m)
  set μA : Measure (diagPosSubgroup (Fin (m + 1)) 𝕜) :=
    Measure.map (expDiag 𝕜 m) (volume : Measure (Fin (m + 1) → ℝ)) with hμA
  obtain ⟨c, -, hc⟩ := hANK μK μA μN
  have hSm : MeasurableSet (siegelGL ω t c₁ c₂) := (isClosed_siegelGL hω t c₁ c₂).measurableSet
  rw [← lintegral_indicator_one hSm, hc _ (measurable_one.indicator hSm)]
  refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
  have hK : μK univ < ⊤ := isCompact_univ.measure_lt_top
  have hNcfin : μN Nc < ⊤ := hNcc.measure_lt_top
  set δi : diagPosSubgroup (Fin (m + 1)) 𝕜 → ℝ≥0∞ :=
    fun a => ((iwasawaDelta (a : GL (Fin (m + 1)) 𝕜) : ℝ≥0∞))⁻¹ with hδi
  have hinner : ∀ a : diagPosSubgroup (Fin (m + 1)) 𝕜,
      ∫⁻ u, ∫⁻ k, (siegelGL ω t c₁ c₂).indicator (1 : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞)
        ((a : GL (Fin (m + 1)) 𝕜) * (u : GL (Fin (m + 1)) 𝕜) * Unitary.toUnits k) ∂μK ∂μN ≤
      μK univ * μN Nc * R.indicator δi a := by
    intro a
    have hpre : μN (diagConj a ⁻¹' Nc) = δi a * μN Nc := by
      rw [← Measure.map_apply (continuous_diagConj a).measurable hNcm, map_diagConj_haar,
        Measure.smul_apply, smul_eq_mul]
    calc ∫⁻ u, ∫⁻ k, (siegelGL ω t c₁ c₂).indicator (1 : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞)
          ((a : GL (Fin (m + 1)) 𝕜) * (u : GL (Fin (m + 1)) 𝕜) * Unitary.toUnits k) ∂μK ∂μN
        ≤ ∫⁻ u, ∫⁻ _k, R.indicator (1 : diagPosSubgroup (Fin (m + 1)) 𝕜 → ℝ≥0∞) a *
            Nc.indicator (1 : upperUnipotentSubgroup (Fin (m + 1)) 𝕜 → ℝ≥0∞) (diagConj a u) ∂μK ∂μN :=
          lintegral_mono fun u => lintegral_mono fun k => hpt a u k
      _ = ∫⁻ u, (R.indicator (1 : diagPosSubgroup (Fin (m + 1)) 𝕜 → ℝ≥0∞) a * μK univ) *
            (diagConj a ⁻¹' Nc).indicator (1 : upperUnipotentSubgroup (Fin (m + 1)) 𝕜 → ℝ≥0∞) u ∂μN := by
          refine lintegral_congr fun u => ?_
          rw [lintegral_const]
          simp only [indicator, mem_preimage, Pi.one_apply]
          split_ifs <;> ring
      _ = (R.indicator (1 : diagPosSubgroup (Fin (m + 1)) 𝕜 → ℝ≥0∞) a * μK univ) *
            μN (diagConj a ⁻¹' Nc) := by
          rw [lintegral_const_mul _ (measurable_one.indicator
            (hNcm.preimage (continuous_diagConj a).measurable)),
            lintegral_indicator_one (hNcm.preimage (continuous_diagConj a).measurable)]
      _ = μK univ * μN Nc * R.indicator δi a := by
          rw [hpre]
          simp only [indicator, Pi.one_apply]
          split_ifs <;> ring
  calc ∫⁻ a, ∫⁻ u, ∫⁻ k, (siegelGL ω t c₁ c₂).indicator (1 : GL (Fin (m + 1)) 𝕜 → ℝ≥0∞)
        ((a : GL (Fin (m + 1)) 𝕜) * (u : GL (Fin (m + 1)) 𝕜) * Unitary.toUnits k) ∂μK ∂μN ∂μA
      ≤ ∫⁻ a, μK univ * μN Nc * R.indicator δi a ∂μA := lintegral_mono hinner
    _ = μK univ * μN Nc * ∫⁻ a, R.indicator δi a ∂μA := by
        refine lintegral_const_mul _ (Measurable.indicator ?_ hRm)
        exact (ENNReal.continuous_coe.comp continuous_iwasawaDelta_diagPos).measurable.inv
    _ < ⊤ := by
        refine ENNReal.mul_lt_top (ENNReal.mul_lt_top hK hNcfin) ?_
        have hmeasF : Measurable (R.indicator δi) :=
          (ENNReal.continuous_coe.comp continuous_iwasawaDelta_diagPos).measurable.inv.indicator hRm
        have he : (1 : ℝ) ≤ (Module.finrank ℝ 𝕜 : ℝ) := Nat.one_le_cast.2 Module.finrank_pos
        rw [hμA, lintegral_map hmeasF (expDiag 𝕜 m).continuous.measurable]
        refine lt_of_le_of_lt (lintegral_mono fun x => ?_)
          (lintegral_chamber_lt_top m he (Real.log s) (Real.log c₁) (Real.log c₂))
        by_cases hx : expDiag 𝕜 m x ∈ R
        · have hre : ∀ i, RCLike.re ((((expDiag 𝕜 m x : diagPosSubgroup (Fin (m + 1)) 𝕜) :
              GL (Fin (m + 1)) 𝕜) : Matrix (Fin (m + 1)) (Fin (m + 1)) 𝕜) i i) = Real.exp (x i) :=
            fun i => by rw [coe_expDiag, coe_diagPosOf, diagonal_apply_eq, RCLike.ofReal_re]
          have hx' := hx
          obtain ⟨h1, h2, h3⟩ := hx
          simp only [hre] at h1 h2 h3
          rw [← Real.exp_sum] at h2 h3
          have hc₂ : 0 < c₂ := lt_of_lt_of_le (Real.exp_pos _) h3
          have hmem : x ∈ {x : Fin (m + 1) → ℝ | (∀ l : Fin m, Real.log s ≤ x l.castSucc - x l.succ) ∧
              Real.log c₁ ≤ ∑ i, x i ∧ ∑ i, x i ≤ Real.log c₂} := by
            refine ⟨fun l => ?_, (Real.log_le_iff_le_exp hc₁).2 h2,
              (Real.le_log_iff_exp_le hc₂).2 h3⟩
            rw [Real.log_le_iff_le_exp hs0, Real.exp_sub, le_div_iff₀ (Real.exp_pos _)]
            exact h1 l
          rw [indicator_of_mem hx', indicator_of_mem hmem]
          apply le_of_eq
          rw [hδi]
          dsimp only
          rw [coe_expDiag]
          have hD : ((iwasawaDelta (diagPosOf ⟨fun i => Real.exp (x i), fun i => Real.exp_pos _⟩ :
              GL (Fin (m + 1)) 𝕜) : ℝ)) = Real.exp ((Module.finrank ℝ 𝕜 : ℝ) *
                ∑ p : StrictUpperIndex (Fin (m + 1)), (x p.1.1 - x p.1.2)) := by
            rw [iwasawaDelta_diagPosOf, Finset.mul_sum, Real.exp_sum]
            refine Finset.prod_congr rfl fun p _ => ?_
            rw [← Real.exp_sub, ← Real.exp_nat_mul]
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_inv_of_pos (by rw [hD]; exact Real.exp_pos _),
            hD, ← Real.exp_neg]
        · rw [indicator_of_notMem hx]; exact zero_le
end GroundTheory.Automorphic.Reduction
