-- Prove2me | solution 1 for ParetoTiers.equal_thirds_contraction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:04:09.922963+00:00
-- url     : https://prove2.me/submissions/16064294-10fb-49cc-af36-ba8e158b3ec1

import Definitions.hex_84.hex_34.Def_ParetoTiers_Axioms
import Definitions.hex_44.hex_09.Def_ParetoTiers_Framework
open ParetoTiers MeasureTheory Filter Set
open scoped Topology

-- The unrestricted inverse-CDF lemma follows the verified quantile_transport proof.
/-- The quantile set `{x | u ≤ F x}` is nonempty for `u ∈ (0, 1)`: `F → 1` at `+∞`. -/
private theorem quantile_set_nonempty (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}.Nonempty := by
  have hlim : ∀ᶠ x in Filter.atTop, u < ProbabilityTheory.cdf μ x :=
    (ProbabilityTheory.tendsto_cdf_atTop μ).eventually (Ioi_mem_nhds hu.2)
  obtain ⟨x, hx⟩ := hlim.exists
  exact ⟨x, le_of_lt hx⟩

/-- The quantile set `{x | u ≤ F x}` is bounded below for `u ∈ (0, 1)`: `F → 0` at `-∞`. -/
private theorem quantile_set_bddBelow (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    BddBelow {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} := by
  have hlim : ∀ᶠ x in Filter.atBot, ProbabilityTheory.cdf μ x < u :=
    (ProbabilityTheory.tendsto_cdf_atBot μ).eventually (Iio_mem_nhds hu.1)
  obtain ⟨a, ha⟩ := hlim.exists
  refine ⟨a, ?_⟩
  intro x hx
  by_contra hlt
  push_neg at hlt
  have hle : ProbabilityTheory.cdf μ x ≤ ProbabilityTheory.cdf μ a :=
    ProbabilityTheory.monotone_cdf μ hlt.le
  exact absurd (lt_of_le_of_lt hle ha) (not_lt_of_ge hx)

/-- The quantile `Q u := sInf {x | u ≤ F x}` (for `u ∈ (0,1)`) satisfies
`Q u ≤ x ↔ u ≤ F x`. The forward direction uses right-continuity of `F`:
approximate `Q u` from above by points of the set and pass to the limit. -/
private theorem quantile_le_iff (μ : Measure ℝ) [IsProbabilityMeasure μ]
    {u x : ℝ} (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} ≤ x ↔
      u ≤ ProbabilityTheory.cdf μ x := by
  have hne := quantile_set_nonempty μ hu
  have hbb := quantile_set_bddBelow μ hu
  constructor
  · intro hx
    -- Approximating sequence in the set, tending to `sInf S` from above.
    have hseq : ∀ n : ℕ, ∃ z ∈ {x : ℝ | u ≤ ProbabilityTheory.cdf μ x},
        z < sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} + ((n : ℝ) + 1)⁻¹ := by
      intro n
      have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      exact exists_lt_of_csInf_lt hne (by
      have hlt2 := lt_add_of_pos_right
        (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}) hpos
      linarith)
    choose z hzS hzlt using hseq
    have hQle : ∀ n, sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} ≤ z n :=
      fun n => csInf_le hbb (hzS n)
    have hupper : Filter.Tendsto
        (fun n : ℕ => sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x} + ((n : ℝ) + 1)⁻¹)
        Filter.atTop
        (𝓝 (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x})) := by
      have h1 : Filter.Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) := by
        apply tendsto_inv_atTop_zero.comp
        exact tendsto_atTop_add_const_right Filter.atTop 1
          (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa using tendsto_const_nhds.add h1
    have hztend : Filter.Tendsto z Filter.atTop
        (𝓝 (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x})) := by
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        hupper
        (fun n => hQle n)
        (fun n => (hzlt n).le)
    have hFtend : Filter.Tendsto (fun n => ProbabilityTheory.cdf μ (z n)) Filter.atTop
        (𝓝 (ProbabilityTheory.cdf μ
          (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}))) := by
      apply ((ProbabilityTheory.cdf μ).right_continuous
        (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x})).tendsto.comp
      exact tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within z hztend
        (Filter.Eventually.of_forall (fun n => hQle n))
    have huF : u ≤ ProbabilityTheory.cdf μ
        (sInf {x : ℝ | u ≤ ProbabilityTheory.cdf μ x}) :=
      le_of_tendsto_of_tendsto tendsto_const_nhds hFtend
        (Filter.Eventually.of_forall (fun n => hzS n))
    exact le_trans huF (ProbabilityTheory.monotone_cdf μ hx)
  · intro hx
    exact csInf_le hbb hx


private lemma quantileLaw (F : Measure ℝ) (hd : IsDist01 F) :
    (volume.restrict (Ioc (0:ℝ) 1)).map (quantile F) = F := by
  letI := hd.1
  have ha : ∀ᵐ x ∂F, x ∈ Icc (0:ℝ) 1 := hd.2
  have one : ProbabilityTheory.cdf F 1 = 1 := by
    rw [ProbabilityTheory.cdf_eq_real]
    have he : Iic (1:ℝ) =ᵐ[F] univ := ha.mono (fun x hx => propext (iff_true_intro hx.2))
    simpa using measureReal_congr he
  have zero (z : ℝ) (hz : z < 0) : ProbabilityTheory.cdf F z = 0 := by
    rw [ProbabilityTheory.cdf_eq_real]
    have he : Iic z =ᵐ[F] (∅ : Set ℝ) := ha.mono (fun x hx => propext (iff_false_intro (not_le.mpr (hz.trans_le hx.1))))
    simpa using measureReal_congr he
  have equiv {u : ℝ} (hu : u ∈ Ioo (0:ℝ) 1) :
      quantile F u = sInf {x | u ≤ ProbabilityTheory.cdf F x} := by
    let S := {x : ℝ | u ≤ ProbabilityTheory.cdf F x}
    have h1 : (1:ℝ) ∈ S := by change u ≤ ProbabilityTheory.cdf F 1; rw [one]; exact hu.2.le
    have hnonneg : ∀ z ∈ S, 0 ≤ z := by
      intro z hz
      by_contra! hn
      change u ≤ ProbabilityTheory.cdf F z at hz
      linarith [zero z hn, hu.1]
    have hb : BddBelow S := ⟨0,hnonneg⟩
    have hle : sInf S ≤ 1 := csInf_le hb h1
    have h0 : 0 ≤ sInf S := le_csInf ⟨1,h1⟩ hnonneg
    have hin := (quantile_le_iff F (x := sInf S) hu).1 le_rfl
    apply IsLeast.csInf_eq
    refine ⟨Or.inr ⟨⟨h0,hle⟩,?_⟩,?_⟩
    · simpa [S,cdf, ProbabilityTheory.cdf_eq_real] using hin
    · rintro z (rfl | ⟨_,hz⟩)
      · exact hle
      · apply csInf_le hb
        simpa [S,cdf, ProbabilityTheory.cdf_eq_real] using hz
  apply Measure.ext_of_Iic
  intro x
  have hm := (quantile_mono F).measurable
  rw [Measure.map_apply hm measurableSet_Iic, Measure.restrict_apply (hm measurableSet_Iic)]
  have he : (quantile F ⁻¹' Iic x ∩ Ioc (0:ℝ) 1 : Set ℝ) =ᵐ[volume] Ioc 0 (ProbabilityTheory.cdf F x) := by
    filter_upwards [(show ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 1 from ae_iff.mpr (by simp))] with u hne
    change (quantile F u ≤ x ∧ (0 < u ∧ u ≤ 1)) = (0 < u ∧ u ≤ ProbabilityTheory.cdf F x)
    apply propext
    constructor
    · rintro ⟨hx,hu,hu'⟩
      have hi : u ∈ Ioo (0:ℝ) 1 := ⟨hu,lt_of_le_of_ne hu' hne⟩
      exact ⟨hu,(quantile_le_iff F hi).mp ((equiv hi) ▸ hx)⟩
    · rintro ⟨hu,hx⟩
      have h := hx.trans (ProbabilityTheory.cdf_le_one F x)
      have hi : u ∈ Ioo (0:ℝ) 1 := ⟨hu,lt_of_le_of_ne h hne⟩
      exact ⟨(equiv hi).trans_le ((quantile_le_iff F hi).2 hx),hu,h⟩
  rw [measure_congr he, Real.volume_Ioc, sub_zero, ProbabilityTheory.ofReal_cdf]

private lemma integrateQuant (F : Measure ℝ) (hd : IsDist01 F) (f : ℝ → ℝ) (hf : Continuous f) :
    (∫ u in (0:ℝ)..1, f (quantile F u)) = ∫ q, f q ∂F := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  conv_rhs => rw [← quantileLaw F hd]
  conv_rhs => rw [integral_map_of_stronglyMeasurable (quantile_mono F).measurable hf.stronglyMeasurable]

private lemma putBound (F : Measure ℝ) (hd : IsDist01 F) (x z : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    x*z - (∫ q, max (z-q) 0 ∂F) ≤ ∫ u in (0:ℝ)..x, quantile F u := by
  let P := fun u => max (z - quantile F u) 0
  have hanti : Antitone P := fun u v h => max_le_max (sub_le_sub_left (quantile_mono F h) z) le_rfl
  have hi (a b : ℝ) : IntervalIntegrable P volume a b := hanti.intervalIntegrable
  have h := intervalIntegral.integral_mono_on (μ := volume) hx.1
    ((intervalIntegrable_const (c := z)).sub (quantile_mono F).intervalIntegrable) (hi 0 x)
    (fun u _ => le_max_left (z - quantile F u) 0)
  rw [intervalIntegral.integral_sub intervalIntegrable_const (quantile_mono F).intervalIntegrable] at h
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul] at h
  have hn := intervalIntegral.integral_nonneg (μ := volume) hx.2 (fun u _ => le_max_right (z-quantile F u) 0)
  have he := intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x 1)
  have ht := integrateQuant F hd (fun q => max (z-q) 0) (by fun_prop)
  change (∫ u in (0:ℝ)..1, P u) = _ at ht
  change 0 ≤ ∫ u in x..1, P u at hn
  linarith

private lemma putExact (F : Measure ℝ) (hd : IsDist01 F) (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ u in (0:ℝ)..x, quantile F u) =
      x * quantile F x - ∫ q, max (quantile F x-q) 0 ∂F := by
  let z := quantile F x
  let P := fun u => max (z - quantile F u) 0
  have hanti : Antitone P := fun u v h => max_le_max (sub_le_sub_left (quantile_mono F h) z) le_rfl
  have hi (a b : ℝ) : IntervalIntegrable P volume a b := hanti.intervalIntegrable
  have ht := integrateQuant F hd (fun q => max (z-q) 0) (by fun_prop)
  change (∫ u in (0:ℝ)..1, P u) = _ at ht
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 x) (hi x 1)] at ht
  have he₁ : (∫ u in (0:ℝ)..x, P u) = ∫ u in (0:ℝ)..x, z-quantile F u := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hx.1] at hu
    exact max_eq_left (sub_nonneg.mpr (quantile_mono F hu.2))
  have he₂ : (∫ u in x..1, P u) = ∫ _ in x..1, (0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro u hu
    rw [uIcc_of_le hx.2] at hu
    exact max_eq_right (sub_nonpos.mpr (quantile_mono F hu.1))
  rw [he₁,he₂, intervalIntegral.integral_sub intervalIntegrable_const (quantile_mono F).intervalIntegrable] at ht
  simp only [intervalIntegral.integral_const,sub_zero,smul_eq_mul,mul_zero,add_zero] at ht
  change _ = x*z - _
  linarith

private lemma putMPC (D F : Measure ℝ) (hD : IsDist01 D) (hF : IsDist01 F) (hm : mean D = mean F)
    (hp : ∀ z : ℝ, (∫ q, max (z-q) 0 ∂D) ≤ ∫ q, max (z-q) 0 ∂F) : IsMPC D F := by
  refine ⟨hD,?_,?_⟩
  · intro x hx
    rw [putExact F hF x hx]
    exact (sub_le_sub_left (hp _) _).trans (putBound D hD _ _ hx)
  · exact (integrateQuant D hD id continuous_id).trans (hm.trans (integrateQuant F hF id continuous_id).symm)

open MeasureTheory Set ParetoTiers

private lemma intId {F : Measure ℝ} (hd : IsDist01 F) : Integrable (fun x : ℝ => x) F := by
  letI := hd.1
  have ha : ∀ᵐ x ∂F, x ∈ Icc (0:ℝ) 1 := hd.2
  exact Integrable.of_bound measurable_id.aestronglyMeasurable 1 (ha.mono fun x hx => by simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)

private lemma intCall {F : Measure ℝ} (hd : IsDist01 F) (q : ℝ) : Integrable (fun x => max (x-q) 0) F := by
  letI := hd.1
  exact ((intId hd).sub (integrable_const q)).pos_part

private lemma intPut {F : Measure ℝ} (hd : IsDist01 F) (q : ℝ) : Integrable (fun x => max (q-x) 0) F := by
  letI := hd.1
  exact ((integrable_const q).sub (intId hd)).pos_part

private lemma parity {F : Measure ℝ} (hd : IsDist01 F) (z : ℝ) :
    (∫ x, max (z-x) 0 ∂F) = z - mean F + upside F z := by
  letI := hd.1
  have he (x : ℝ) : max (z-x) 0 = (z-x)+max (x-z) 0 := by cases le_total x z <;> grind
  simp_rw [he]
  have hz : Integrable (fun x : ℝ => z-x) F := (integrable_const z).sub (intId hd)
  rw [integral_add hz (intCall hd z),integral_sub (integrable_const _) (intId hd)]
  simp [mean,upside]

private lemma lowBound {F : Measure ℝ} (hd : IsDist01 F) {z q : ℝ} (hz : z ≤ q) :
    max (z - (mean F-upside F q)) 0 ≤ ∫ x, max (z-x) 0 ∂F := by
  letI := hd.1
  apply max_le _ (integral_nonneg fun _ => le_max_right _ _)
  have h := integral_mono_ae ((integrable_const (z-q)).add (intPut hd q)) (intPut hd z)
    (Filter.Eventually.of_forall (show ∀ x : ℝ, z-q+max (q-x) 0 ≤ max (z-x) 0 by intro x; grind))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (intPut hd q),parity hd q] at h
  simp only [integral_const, probReal_univ,one_smul] at h
  change z-(mean F-upside F q) ≤ ∫ x, max (z-x) 0 ∂F
  linarith

private lemma highBound {F : Measure ℝ} (hd : IsDist01 F) {z q : ℝ} (hz : q ≤ z) (hm : mean F ≤ q) :
    max ((2*mean F+upside F q-q) - z) 0 ≤ upside F z := by
  letI := hd.1
  apply max_le _ (integral_nonneg fun _ => le_max_right _ _)
  have h := integral_mono_ae ((integrable_const (q-z)).add (intCall hd q)) (intCall hd z)
    (Filter.Eventually.of_forall (show ∀ x : ℝ, q-z+max (x-q) 0 ≤ max (x-z) 0 by intro x; grind))
  simp only [Pi.add_apply] at h
  rw [integral_add (integrable_const _) (intCall hd q)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  change q-z + upside F q ≤ upside F z at h
  change 2*mean F+upside F q-q-z ≤ upside F z
  linarith

private noncomputable def w : ENNReal := ENNReal.ofReal (1/3)
private noncomputable def triple (L q H : ℝ) : Measure ℝ :=
  w • Measure.dirac L + w • Measure.dirac q + w • Measure.dirac H

private lemma eval_triple (f : ℝ → ℝ) (L q H : ℝ) :
    (∫ x, f x ∂(triple L q H)) = (f L + f q + f H)/3 := by
  have hi (a : ℝ) : Integrable f (w • Measure.dirac a) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [triple,integral_add_measure ((hi L).add_measure (hi q)) (hi H),integral_add_measure (hi L) (hi q)]
  simp [integral_smul_measure,w,smul_eq_mul]
  <;> ring

private lemma distTriple {L q H : ℝ} (hL : L ∈ Icc (0:ℝ) 1) (hq : q ∈ Icc (0:ℝ) 1)
    (hH : H ∈ Icc (0:ℝ) 1) : IsDist01 (triple L q H) := by
  have hw : w+w+w = 1 := by
    unfold w
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num
  constructor
  · constructor
    simpa [triple,Measure.add_apply,Measure.smul_apply] using hw
  · simp [triple,Measure.add_apply,Measure.smul_apply,Measure.dirac_apply' _ measurableSet_Icc.compl,hL,hq,hH]

private lemma tiersTriple {L q H : ℝ} (hL : L < q) (hH : q < H) : numTiers (triple L q H) = 3 := by
  have hs (a : ℝ) : (w • Measure.dirac a).support = {a} := by
    apply Subset.antisymm (Measure.support_subset_of_isClosed isClosed_singleton ?_)
    · intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      apply (Measure.mem_support_iff_forall _).2
      intro U hU
      rw [Measure.smul_apply, Measure.dirac_apply_of_mem (mem_of_mem_nhds hU)]
      norm_num [w]
    · change (w • Measure.dirac a) ({a}ᶜ) = 0
      simp [Measure.smul_apply]
  unfold numTiers triple
  rw [Measure.support_add,Measure.support_add,hs,hs,hs]
  simp only [singleton_union,insert_union]
  rw [encard_insert_of_notMem (by simp [hL.ne,(hL.trans hH).ne]),encard_insert_of_notMem (by simp [hH.ne]),encard_singleton]
  rfl

theorem solution (F : Measure ℝ) (hF : IsDist01 F) (q : ℝ)
    (hq : q ∈ Icc (0 : ℝ) 1) (hm : mean F ≤ q)
    (hu : 2 * (q - mean F) < upside F q) :
    let L := mean F - upside F q
    let H := 2 * mean F + upside F q - q
    let w := ENNReal.ofReal (1 / 3)
    let D := w • Measure.dirac L + w • Measure.dirac q + w • Measure.dirac H
    IsMPC D F ∧ numTiers D = 3 := by
  letI := hF.1
  let L := mean F - upside F q
  let H := 2*mean F + upside F q-q
  let D := triple L q H
  have ha : ∀ᵐ x ∂F, x ∈ Icc (0:ℝ) 1 := hF.2
  have hsmall : upside F q ≤ mean F :=
    integral_mono_ae (intCall hF q) (intId hF) (ha.mono fun x hx => max_le (by linarith [hq.1]) hx.1)
  have hbound := integral_mono_ae (intCall hF q) (integrable_const (1-q)) (ha.mono fun x hx =>
    max_le (sub_le_sub_right hx.2 q) (sub_nonneg.mpr hq.2))
  simp only [integral_const,probReal_univ,one_smul] at hbound
  change upside F q ≤ 1-q at hbound
  have hl : L < q := by dsimp [L]; linarith
  have hh : q < H := by dsimp [H]; linarith
  have hD : IsDist01 D := distTriple ⟨sub_nonneg.mpr hsmall,hl.le.trans hq.2⟩ hq
    ⟨hq.1.trans hh.le, by dsimp [H]; linarith⟩
  have he : mean D = mean F := by
    change (∫ x, id x ∂(triple L q H)) = _
    rw [eval_triple]
    simp [L,H]; ring
  refine ⟨putMPC D F hD hF he ?_,tiersTriple hl hh⟩
  intro z
  rcases le_total z q with hz|hz
  · rw [show D = triple L q H from rfl,eval_triple]
    simp only [max_eq_right (sub_nonpos.mpr hz),max_eq_right (sub_nonpos.mpr (hz.trans hh.le)),add_zero]
    have hb := lowBound hF hz
    change max (z-L) 0 ≤ _ at hb
    linarith [le_max_right (z-L) 0]
  · rw [parity hD z,parity hF z,he]
    apply add_le_add (le_refl _)
    change (∫ x, max (x-z) 0 ∂(triple L q H)) ≤ _
    rw [eval_triple]
    simp only [max_eq_right (sub_nonpos.mpr hz),max_eq_right (sub_nonpos.mpr (hl.le.trans hz)),zero_add]
    have hb := highBound hF hz hm
    change max (H-z) 0 ≤ _ at hb
    linarith [le_max_right (H-z) 0]
