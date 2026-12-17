-- Prove2me | solution 1 for ParetoTiers.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:01:26.044317+00:00
-- url     : https://prove2.me/submissions/f841b257-6c76-4db3-80f0-bc94922a02ee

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

private theorem equal_thirds_contraction (F : Measure ℝ) (hF : IsDist01 F) (q : ℝ)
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


open MeasureTheory Set ParetoTiers intervalIntegral
private lemma triple_quant {F : Measure ℝ} (hd : IsDist01 F) {L q H p v : ℝ}
    (hl : L < q) (hh : q < H) (hp : 0 < p) (hv : 0 < v) (hs : p+v < 1)
    (he : F = ENNReal.ofReal p • Measure.dirac L + ENNReal.ofReal (1-p-v) • Measure.dirac q +
      ENNReal.ofReal v • Measure.dirac H) :
    (∀ u ∈ Ioc (0:ℝ) p, quantile F u = L) ∧
    (∀ u ∈ Ioc p (1-v), quantile F u = q) ∧
    (∀ u ∈ Ioc (1-v) 1, quantile F u = H) := by
  classical
  have hm : 0 < 1-p-v := by linarith
  have bounds (a t : ℝ) (ht : 0 < t) (h : ENNReal.ofReal t • Measure.dirac a ≤ F) : a ∈ Icc (0:ℝ) 1 := by
    by_contra hn
    have h' := h (Icc (0:ℝ) 1)ᶜ
    rw [hd.2,Measure.smul_apply,Measure.dirac_apply_of_mem (Set.mem_compl hn)] at h'
    simpa [ht.not_ge] using h'
  have hL : L ∈ Icc (0:ℝ) 1 := bounds L p hp (by rw [he]; intro s; simp only [Measure.add_apply]; exact le_trans (le_add_right le_rfl) (le_add_right le_rfl))
  have hH : H ∈ Icc (0:ℝ) 1 := bounds H v hv (by rw [he]; intro s; simp only [Measure.add_apply]; exact le_add_left le_rfl)
  have hq : q ∈ Icc (0:ℝ) 1 := ⟨hL.1.trans hl.le,hh.le.trans hH.2⟩
  have hc (z : ℝ) : cdf F z = (if L ≤ z then p else 0) + (if q ≤ z then 1-p-v else 0) + (if H ≤ z then v else 0) := by
    rw [cdf,he]
    simp only [measureReal_def,Measure.add_apply,Measure.smul_apply,smul_eq_mul,Measure.dirac_apply' _ measurableSet_Iic]
    by_cases h₁ : L ≤ z <;> by_cases h₂ : q ≤ z <;> by_cases h₃ : H ≤ z <;> simp [Set.indicator, mem_Iic, h₁,h₂,h₃, ENNReal.toReal_add, ENNReal.toReal_ofReal, hp.le,hv.le,hm.le]
  have cL : cdf F L = p := by simp [hc,hl.not_ge,(hl.trans hh).not_ge]
  have cq : cdf F q = 1-v := by simp [hc,hl.le,hh.not_ge]; ring
  have cH : cdf F H = 1 := by simp [hc,hh.le,(hl.trans hh).le]; ring
  have inv (u a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (h : u ≤ cdf F a) (h' : ∀ z < a, cdf F z < u) :
      quantile F u = a := by
    apply IsLeast.csInf_eq
    refine ⟨Or.inr ⟨ha,h⟩,?_⟩
    rintro z (rfl | ⟨_,hz⟩)
    · exact ha.2
    · exact le_of_not_gt (fun hza => (h' _ hza).not_ge hz)
  refine ⟨?_,?_,?_⟩
  · intro u hu
    apply inv _ _ hL (cL ▸ hu.2)
    intro z hz
    simp [hc,hz.not_ge,(hz.trans hl).not_ge,((hz.trans hl).trans hh).not_ge,hu.1]
  · intro u hu
    apply inv _ _ hq (cq ▸ hu.2)
    intro z hz
    simp only [hc,if_neg hz.not_ge,if_neg (hz.trans hh).not_ge,add_zero]
    split_ifs <;> linarith [hu.1]
  · intro u hu
    apply inv _ _ hH (cH ▸ hu.2)
    intro z hz
    simp only [hc,if_neg hz.not_ge,add_zero]
    split_ifs <;> linarith [hu.1]

private noncomputable def jump (a x : ℝ) : ℝ := if a < x then 1 else 0
private lemma jumpMono (a : ℝ) : Monotone (jump a) := by
  intro x y h
  dsimp [jump]; split_ifs <;> grind
private lemma jumpInt {l a x : ℝ} (hla : l ≤ a) (hlx : l ≤ x) :
    (∫ s in l..x, jump a s) = max (x-a) 0 := by
  have low (y : ℝ) (hy : y ≤ a) (hly : l ≤ y) : (∫ s in l..y, jump a s) = 0 := by
    calc
      _ = ∫ _ in l..y, (0:ℝ) := by
        apply intervalIntegral.integral_congr
        intro u hu; rw [uIcc_of_le hly] at hu; simp [jump,not_lt.mpr (hu.2.trans hy)]
      _ = _ := by simp
  rcases le_total x a with h|h
  · rw [low x h hlx,max_eq_right (sub_nonpos.mpr h)]
  · rw [← intervalIntegral.integral_add_adjacent_intervals ((jumpMono a).intervalIntegrable (a := l) (b := a)) ((jumpMono a).intervalIntegrable (b := x)), low a le_rfl hla,zero_add,max_eq_left (sub_nonneg.mpr h)]
    calc
      _ = ∫ _ in a..x, (1:ℝ) := by
        apply intervalIntegral.integral_congr_ae
        apply Filter.Eventually.of_forall
        intro u hu; rw [uIoc_of_le h] at hu; simp [jump,hu.1]
      _ = _ := by simp
private lemma jumpWeighted (T : TypeDist) {a : ℝ} (ha : a ∈ Icc T.lo T.hi) :
    (∫ x in T.lo..T.hi, jump a x * T.g x) = 1 - T.G a := by
  have hg (l r : ℝ) (hl : l ∈ Icc T.lo T.hi) (hr : r ∈ Icc T.lo T.hi) :
      IntervalIntegrable T.g volume l r := (T.g_cont.mono (uIcc_subset_Icc hl hr)).intervalIntegrable
  have i₁ := hg _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ ha
  have i₂ := hg _ _ ha ⟨T.lo_lt_hi.le,le_rfl⟩
  have j (l r : ℝ) (hl : l ∈ Icc T.lo T.hi) (hr : r ∈ Icc T.lo T.hi) :
      IntervalIntegrable (fun x => jump a x * T.g x) volume l r :=
    (jumpMono a).intervalIntegrable.mul_continuousOn (T.g_cont.mono (uIcc_subset_Icc hl hr))
  rw [← intervalIntegral.integral_add_adjacent_intervals (j _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ ha) (j _ _ ha ⟨T.lo_lt_hi.le,le_rfl⟩)]
  have lo : (∫ x in T.lo..a, jump a x * T.g x) = ∫ _ in T.lo..a,(0:ℝ) := by
    apply intervalIntegral.integral_congr
    intro x hx; rw [uIcc_of_le ha.1] at hx; simp [jump,not_lt.mpr hx.2]
  have hi : (∫ x in a..T.hi, jump a x * T.g x) = ∫ x in a..T.hi,T.g x := by
    apply intervalIntegral.integral_congr_ae
    apply Filter.Eventually.of_forall
    intro x hx; rw [uIoc_of_le ha.2] at hx; simp [jump,hx.1]
  rw [lo,hi]
  have he := intervalIntegral.integral_add_adjacent_intervals i₁ i₂
  rw [T.g_integral] at he
  simp [TypeDist.G,min_eq_left ha.2,max_eq_right ha.1]; linarith

private lemma stepUtility (T : TypeDist) (F : Measure ℝ) (L A B a b : ℝ)
    (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi)
    (hq : ∀ x ∈ Ioc T.lo T.hi, alloc T F x = L + A*jump a x + B*jump b x)
    (r : ℝ) (hr : r ∈ Icc T.lo T.hi) :
    utility T F r = L*r + A*(a*(1-T.G a) + max (r-a) 0) + B*(b*(1-T.G b) + max (r-b) 0) := by
  have int (x : ℝ) (hx : x ∈ Icc T.lo T.hi) :
      (∫ s in T.lo..x,alloc T F s) = (x-T.lo)*L + A*max (x-a) 0 + B*max (x-b) 0 := by
    have ia : IntervalIntegrable (jump a) volume T.lo x := (jumpMono a).intervalIntegrable
    have ib : IntervalIntegrable (jump b) volume T.lo x := (jumpMono b).intervalIntegrable
    calc
      _ = ∫ s in T.lo..x, L+A*jump a s+B*jump b s := by
        apply intervalIntegral.integral_congr_ae
        apply Filter.Eventually.of_forall
        intro s hs; rw [uIoc_of_le hx.1] at hs; exact hq s ⟨hs.1,hs.2.trans hx.2⟩
      _ = _ := by
        rw [intervalIntegral.integral_add (intervalIntegrable_const.add (ia.const_mul A)) (ib.const_mul B),
          intervalIntegral.integral_add intervalIntegrable_const (ia.const_mul A),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          jumpInt ha.1 hx.1,jumpInt hb.1 hx.1,intervalIntegral.integral_const,smul_eq_mul]
  have hj (x t : ℝ) : x * jump t x - max (x-t) 0 = t * jump t x := by
    by_cases h : t < x
    · simp [jump,h,max_eq_left (sub_nonneg.mpr h.le)]
    · simp [jump,h,max_eq_right (sub_nonpos.mpr (le_of_not_gt h))]
  have hg : IntervalIntegrable T.g volume T.lo T.hi := (T.g_cont.mono (uIcc_subset_Icc ⟨le_rfl,T.lo_lt_hi.le⟩ ⟨T.lo_lt_hi.le,le_rfl⟩)).intervalIntegrable
  have jg (t : ℝ) : IntervalIntegrable (fun x => jump t x * T.g x) volume T.lo T.hi :=
    (jumpMono t).intervalIntegrable.mul_continuousOn (by simpa [uIcc_of_le T.lo_lt_hi.le] using T.g_cont)
  have hc : utilityConst T F = (T.lo*L) + (A*a)*(1-T.G a) + (B*b)*(1-T.G b) := by
    calc
      _ = ∫ x in T.lo..T.hi, (T.lo*L)*T.g x + (A*a)*(jump a x*T.g x) + (B*b)*(jump b x*T.g x) := by
        apply intervalIntegral.integral_congr_ae
        apply Filter.Eventually.of_forall
        intro x hx; rw [uIoc_of_le T.lo_lt_hi.le] at hx
        rw [hq x hx,int x ⟨hx.1.le,hx.2⟩]
        linear_combination A*T.g x*(hj x a) + B*T.g x*(hj x b)
      _ = _ := by
        rw [intervalIntegral.integral_add ((hg.const_mul _).add ((jg a).const_mul _)) ((jg b).const_mul _),
          intervalIntegral.integral_add (hg.const_mul _) ((jg a).const_mul _)]
        simp only [intervalIntegral.integral_const_mul,T.g_integral,mul_one,jumpWeighted T ha,jumpWeighted T hb]
  rw [utility,hc,int r hr]
  ring

private lemma gcdf (T : TypeDist) {x : ℝ} (hx : x ∈ Icc T.lo T.hi) :
    T.G x = ∫ s in T.lo..x, T.g s := by simp [TypeDist.G,min_eq_left hx.2,max_eq_right hx.1]

private lemma strictG (T : TypeDist) : StrictMonoOn T.G (Icc T.lo T.hi) := by
  intro x hx y hy hxy
  have hg (a b : ℝ) (ha : a ∈ Icc T.lo T.hi) (hb : b ∈ Icc T.lo T.hi) :
      IntervalIntegrable T.g volume a b := (T.g_cont.mono (uIcc_subset_Icc ha hb)).intervalIntegrable
  rw [gcdf T hx,gcdf T hy, ← intervalIntegral.integral_add_adjacent_intervals (hg _ _ ⟨le_rfl,T.lo_lt_hi.le⟩ hx) (hg _ _ hx hy)]
  exact lt_add_of_pos_right _ (intervalIntegral_pos_of_pos_on (hg _ _ hx hy)
    (fun z hz => T.g_pos z ⟨hx.1.trans hz.1.le,hz.2.le.trans hy.2⟩) hxy)

private lemma cutoff (T : TypeDist) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    ∃ t ∈ Ioo T.lo T.hi, T.G t = p := by
  have h₀ : T.G T.lo = 0 := by simp [TypeDist.G,min_eq_left T.lo_lt_hi.le]
  have h₁ : T.G T.hi = 1 := by simp [TypeDist.G,max_eq_right T.lo_lt_hi.le,T.g_integral]
  have hc : ContinuousOn T.G (Icc T.lo T.hi) := by
    apply ContinuousOn.congr _ (fun x hx => gcdf T hx)
    have hh := continuousOn_primitive_interval (μ := volume) (a := T.lo) (b := T.hi)
      (f := T.g) (by rw [uIcc_of_le T.lo_lt_hi.le]; exact T.g_cont.integrableOn_Icc)
    simpa [uIcc_of_le T.lo_lt_hi.le] using hh
  obtain ⟨t,ht,he⟩ := intermediate_value_Icc T.lo_lt_hi.le hc (show p ∈ Icc (T.G T.lo) (T.G T.hi) by simpa [h₀,h₁] using Ioo_subset_Icc_self hp)
  exact ⟨t, ⟨lt_of_le_of_ne ht.1 (by intro e; rw [← e,h₀] at he; linarith [hp.1]),
    lt_of_le_of_ne ht.2 (by intro e; rw [e,h₁] at he; linarith [hp.2])⟩,he⟩

private lemma inverse_at (T : TypeDist) {p : ℝ} (hp : p ∈ Ioo 0 1) :
    T.Ginv p ∈ Ioo T.lo T.hi ∧ T.G (T.Ginv p) = p := by
  obtain ⟨t,ht,he⟩ := cutoff T hp
  have h : T.Ginv p = t := by
    apply IsLeast.csInf_eq
    refine ⟨⟨Ioo_subset_Icc_self ht,he.ge⟩,?_⟩
    intro x hx
    by_contra! hh
    exact (not_lt_of_ge (he ▸ hx.2)) (strictG T hx.1 (Ioo_subset_Icc_self ht) hh)
  simpa [h] using And.intro ht he


private theorem corollary_2 (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (F : Measure ℝ) (hF : F ∈ 𝓕) (QL QH πL πH : ℝ)
    (hQL : QL < equityQ 𝓕) (hQH : equityQ 𝓕 < QH) (hπL : 0 < πL) (hπH : 0 < πH)
    (hπ : πL + πH < 1)
    (hFeq : F = ENNReal.ofReal πL • Measure.dirac QL
      + ENNReal.ofReal (1 - πL - πH) • Measure.dirac (equityQ 𝓕)
      + ENNReal.ofReal πH • Measure.dirac QH) :
    IsStrictParetoImprovement T 𝓕 F ↔
      πL / πH * (T.Ginv πL / T.Ginv (1 - πH)) < (QH - equityQ 𝓕) / (equityQ 𝓕 - QL) := by
  let q := equityQ 𝓕
  let a := T.Ginv πL
  let b := T.Ginv (1-πH)
  obtain ⟨ha,hea⟩ : a ∈ Ioo T.lo T.hi ∧ T.G a = πL := inverse_at T ⟨hπL,by linarith⟩
  obtain ⟨hb,heb⟩ : b ∈ Ioo T.lo T.hi ∧ T.G b = 1-πH := inverse_at T ⟨by linarith,by linarith⟩
  have hab : a < b := by
    by_contra! hn
    have h := T.G_mono hn
    rw [hea,heb] at h
    linarith
  have hapos := T.lo_nonneg.trans_lt ha.1
  have hbpos := hapos.trans hab
  have h₀ : T.G T.lo = 0 := by simp [TypeDist.G,min_eq_left T.lo_lt_hi.le]
  have h₁ : T.G T.hi = 1 := by simp [TypeDist.G,max_eq_right T.lo_lt_hi.le,T.g_integral]
  let A := q-QL
  let B := QH-q
  have hA : 0 < A := sub_pos.mpr hQL
  have hB : 0 < B := sub_pos.mpr hQH
  have ha' := Ioo_subset_Icc_self ha
  have hb' := Ioo_subset_Icc_self hb
  obtain ⟨hL,hM,hH⟩ := triple_quant (h𝓕.1 F hF) hQL hQH hπL hπH hπ hFeq
  have hstep (x : ℝ) (hx : x ∈ Ioc T.lo T.hi) :
      alloc T F x = QL + A*jump a x + B*jump b x := by
    have hx' : x ∈ Icc T.lo T.hi := ⟨hx.1.le,hx.2⟩
    by_cases hax : a < x
    · by_cases hbx : b < x
      · have hhi := hH (T.G x) ⟨heb ▸ strictG T hb' hx' hbx, h₁ ▸ T.G_mono hx.2⟩
        change quantile F (T.G x) = _
        rw [hhi]; simp [jump,hax,hbx,A,B]
      · have hmid := hM (T.G x) ⟨hea ▸ strictG T ha' hx' hax,heb ▸ T.G_mono (le_of_not_gt hbx)⟩
        change quantile F (T.G x) = _
        rw [hmid]; simp [jump,hax,hbx,A,q]
    · have hlo := hL (T.G x) ⟨h₀ ▸ strictG T ⟨le_rfl,T.lo_lt_hi.le⟩ hx' hx.1,hea ▸ T.G_mono (le_of_not_gt hax)⟩
      change quantile F (T.G x) = _
      rw [hlo]; simp [jump,hax,not_lt.mpr ((le_of_not_gt hax).trans hab.le)]
  let S := B*b*πH-A*a*πL
  have hu (r : ℝ) (hr : r ∈ Icc T.lo T.hi) :
      utility T F r - r*q = S + A*(max (r-a) 0 - (r-a)) + B*max (r-b) 0 := by
    rw [stepUtility T F QL A B a b ha' hb' hstep r hr,hea,heb]
    dsimp [S,A,B]; ring
  have he : IsStrictParetoImprovement T 𝓕 F ↔ 0 < S := by
    constructor
    · rintro ⟨_,hs⟩
      have h := hs a ha'
      change a*q < _ at h
      have hv := hu a ha'
      simp [max_eq_right (sub_nonpos.mpr hab.le)] at hv
      linarith
    · intro hs
      refine ⟨hF,fun r hr => ?_⟩
      change r*q < _
      linarith [hu r hr, mul_nonneg hA.le (sub_nonneg.mpr (le_max_left (r-a) 0)),mul_nonneg hB.le (le_max_right (r-b) 0)]
  rw [he]
  change 0 < B*b*πH-A*a*πL ↔ πL/πH*(a/b) < B/A
  rw [div_mul_div_comm,div_lt_div_iff₀ (mul_pos hπH hbpos) hA]
  constructor <;> intro h <;> linarith

private lemma cutoffs (T : TypeDist) :
    0 < T.Ginv (1 / 3) ∧ T.Ginv (1 / 3) < T.Ginv (1 - 1 / 3) := by
  obtain ⟨ha,hea⟩ := inverse_at T (p := 1/3) (by constructor <;> norm_num)
  obtain ⟨hb,heb⟩ := inverse_at T (p := 1-1/3) (by constructor <;> norm_num)
  refine ⟨T.lo_nonneg.trans_lt ha.1,?_⟩
  by_contra! h
  have := T.G_mono h
  rw [hea,heb] at this
  norm_num at this

private lemma mean_le (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕) (F : Measure ℝ) (hF : F ∈ 𝓕) :
    mean F ≤ equityQ 𝓕 := by
  unfold equityQ
  apply le_csSup (s := mean '' 𝓕) _ (Set.mem_image_of_mem mean hF)
  refine ⟨1,?_⟩
  rintro _ ⟨μ,hμ,rfl⟩
  have hd := h𝓕.1 μ hμ
  letI := hd.1
  have ha : ∀ᵐ x ∂μ, x ∈ Icc (0:ℝ) 1 := hd.2
  have hi : Integrable (fun x : ℝ => x) μ := Integrable.of_bound measurable_id.aestronglyMeasurable 1 (ha.mono fun x hx => by simpa [Real.norm_eq_abs,abs_of_nonneg hx.1] using hx.2)
  simpa [mean] using integral_mono_ae hi (integrable_const (1:ℝ)) (ha.mono fun x hx => hx.2)

theorem solution (T : TypeDist) (𝓕 : Set (Measure ℝ)) (h𝓕 : IsFeasibleSet 𝓕)
    (hA1 : Axiom1 𝓕) (hA3 : Axiom3 𝓕) :
    ∃ F : Measure ℝ, numTiers F = 3 ∧ IsStrictParetoImprovement T 𝓕 F := by
  let a := T.Ginv (1/3)
  let b := T.Ginv (1-1/3)
  obtain ⟨ha,hab⟩ : 0 < a ∧ a < b := cutoffs T
  have hb := ha.trans hab
  let ε := (b-a)/(2*(2*b+a))
  have hd : 0 < 2*(2*b+a) := by positivity
  have hε : 0 < ε := div_pos (sub_pos.mpr hab) hd
  have hε' : ε * (2*(2*b+a)) = b-a := div_mul_cancel₀ _ hd.ne'
  have hε2 : ε < 1/2 := (div_lt_iff₀ hd).2 (by linarith)
  let q := equityQ 𝓕
  obtain ⟨F,hF,hu,hr⟩ := hA3 ε hε
  let u := upside F q
  let d := q - mean F
  have hpos : 0 < u := hu
  have hcost : d ≤ ε*u := (div_le_iff₀ hpos).1 hr
  have hd0 : 0 ≤ d := sub_nonneg.mpr (mean_le _ h𝓕 _ hF)
  have hsmall : 2*d < u := by nlinarith [mul_lt_mul_of_pos_right hε2 hpos]
  have hq : q ∈ Icc (0:ℝ) 1 := by
    have h := (h𝓕.1 _ h𝓕.2).2
    by_contra hn
    simpa [Measure.dirac_apply' _ measurableSet_Icc.compl, q, Set.indicator_of_mem (Set.mem_compl hn)] using h
  let L := mean F - u
  let H := 2*mean F + u-q
  let w := ENNReal.ofReal (1/3)
  let D := w • Measure.dirac L + w • Measure.dirac q + w • Measure.dirac H
  obtain ⟨hmpc,h3⟩ := equal_thirds_contraction F (h𝓕.1 F hF) q hq (sub_nonneg.mp hd0) hsmall
  have hl : q-L = d+u := by dsimp [L,d]; ring
  have hh : H-q = u-2*d := by dsimp [H,d]; ring
  have hL : L < q := by linarith
  have hH : q < H := by linarith
  refine ⟨D,h3,(corollary_2 T 𝓕 h𝓕 D (hA1 F hF D hmpc) L H (1/3) (1/3)
    hL hH (by norm_num) (by norm_num) (by norm_num) ?_).2 ?_⟩
  · dsimp [D,w,q]; norm_num
  · change (1/3:ℝ)/(1/3) * (a/b) < (H-q)/(q-L)
    rw [hl,hh]
    norm_num
    rw [div_lt_div_iff₀ hb (by positivity : 0 < d+u)]
    have hcost' := mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 2*b+a)
    have heq : (2*b+a)*(ε*u) = (b-a)*u/2 := by linear_combination u/2 * hε'
    rw [heq] at hcost'
    nlinarith [mul_pos (sub_pos.mpr hab) hpos]
