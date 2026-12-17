-- Prove2me | solution 1 for TargetingNoTransfers.lemma_3
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:28:21.7936+00:00
-- url     : https://prove2.me/submissions/a834f659-a6c3-47e6-900e-9c1b3a022098
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_74.hex_5a.Thm_TargetingNoTransfers_lemma_2

open TargetingNoTransfers MeasureTheory Set
private lemma compact_simplex (N : ℕ) : IsCompact (simplex N) := by
  have he : simplex N = mk '' stdSimplex ℝ (Fin N) := by
    ext θ
    exact ⟨fun h => ⟨θ.ofLp,h,rfl⟩,fun ⟨_,h,e⟩ => e ▸ h⟩
  exact he ▸ (isCompact_stdSimplex ℝ (Fin N)).image (PiLp.continuous_toLp 2 _)

private lemma simplex_conv {N} : Convex ℝ (simplex N) := by
  intro x hx y hy a b ha hb hab
  constructor
  · intro i; exact add_nonneg (mul_nonneg ha (hx.1 i)) (mul_nonneg hb (hy.1 i))
  · simp [PiLp.add_apply,PiLp.smul_apply,Finset.sum_add_distrib,← Finset.mul_sum,hx.2,hy.2,hab]

private lemma best {N} (q θ : Pt N) (i : Fin N) : θ i*q i ≤ Upure q θ :=
  le_ciSup (Finite.bddAbove_range fun j => θ j*q j) i

private lemma realize {N} [Nonempty (Fin N)] (q θ : Pt N) :
    ∃ i, Upure q θ = θ i*q i := by
  obtain ⟨i,_,hi⟩ := Finset.univ.exists_max_image (fun k => θ k*q k) Finset.univ_nonempty
  exact ⟨i,le_antisymm (ciSup_le fun j => hi j (Finset.mem_univ _)) (best q θ i)⟩

private lemma cont_pure {N} [Nonempty (Fin N)] (q : Pt N) : Continuous (Upure q) := by
  change Continuous (fun θ : Pt N => ⨆ i, θ i*q i)
  simp_rw [← Finset.sup'_univ_eq_ciSup]
  exact Continuous.finset_sup'_apply _ fun i _ => (PiLp.continuous_apply 2 _ i).mul continuous_const

private lemma positive_pure {N} {q θ : Pt N} (hq : ∀ i, 0 < q i) (ht : θ ∈ simplex N) :
    0 < Upure q θ := by
  have h : ∃ i, 0 < θ i := by
    by_contra! hn
    have hz (i) := le_antisymm (hn i) (ht.1 i)
    have := ht.2; simp [hz] at this
  obtain ⟨i,hi⟩ := h
  exact (mul_pos hi (hq i)).trans_le (best q θ i)

private lemma pure_K {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) : InK (Upure q) := by
  refine ⟨(cont_pure q).continuousOn, fun _ ht => (positive_pure hq ht).le, simplex_conv, ?_⟩
  intro θ _ τ _ a b ha hb _
  obtain ⟨i,hi⟩ := realize q (a • θ+b • τ)
  rw [hi]
  change (a*θ i+b*τ i)*q i ≤ a*Upure q θ+b*Upure q τ
  linarith only [mul_le_mul_of_nonneg_left (best q θ i) ha,mul_le_mul_of_nonneg_left (best q τ i) hb]

private lemma mem_region {N} [Nonempty (Fin N)] {q θ : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    θ ∈ region q i ↔ θ ∈ simplex N ∧ Upure q θ = θ i*q i := by
  let m := ∑ j, 1/q j
  have hm : 0 < m := Finset.sum_pos (fun j _ => one_div_pos.mpr (hq j)) Finset.univ_nonempty
  have hratio (k) : theta0 q k / theta0 q i = q i/q k := by
    change (1/q k/m)/(1/q i/m)=_; field_simp [hm.ne',(hq k).ne',(hq i).ne']
  constructor
  · rintro ⟨ht,hi,_,hc⟩
    refine ⟨ht,le_antisymm (ciSup_le fun k => ?_) (best q θ i)⟩
    rcases eq_or_ne k i with rfl|hk
    · rfl
    have h := hc k hk
    rw [hratio] at h
    linarith only [(div_le_div_iff₀ hi (hq k)).mp h]
  · rintro ⟨ht,he⟩
    have hi : 0 < θ i := pos_of_mul_pos_left (he ▸ positive_pure hq ht) (hq i).le
    refine ⟨ht,hi,div_pos (one_div_pos.mpr (hq i)) hm,?_⟩
    intro k _
    rw [hratio,div_le_div_iff₀ hi (hq k)]
    linarith only [(best q θ k).trans_eq he]

private lemma compact_region {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N) :
    IsCompact (region q i) := by
  have he : region q i = simplex N ∩ {θ | Upure q θ = θ i*q i} := Set.ext fun _ => mem_region hq i
  rw [he]; exact (compact_simplex N).inter_right (isClosed_eq (cont_pure _) (by fun_prop))

private lemma compact_R {N} (i : Fin N) : IsCompact (Rset i) := by
  let D (k : Fin N) := {p : Pt N × Pt N | p.2 k * p.1 i ≤ p.1 k * p.2 i}
  have he : Rset i = (simplex N ×ˢ simplex N) ∩ ⋂ k : {k : Fin N // k ≠ i}, D k := by
    ext p; simp [Rset,D,and_assoc]
  rw [he]
  exact ((compact_simplex N).prod (compact_simplex N)).inter_right
    (isClosed_iInter (fun k => isClosed_le (by fun_prop) (by fun_prop)))

private lemma cont_B {N} {U : Pt N → ℝ} (hU : InK U) (i : Fin N) : ContinuousOn (Bop i U) (Rset i) := by
  exact (ContinuousOn.mul (by fun_prop) (hU.1.comp continuous_snd.continuousOn fun _ hp => hp.2.1)).sub
    (ContinuousOn.mul (by fun_prop) (hU.1.comp continuous_fst.continuousOn fun _ hp => hp.1))

private lemma pair_le {N} {i : Fin N} {p : Pt N × Pt N} (hp : p ∈ Rset i) (k : Fin N) :
    p.2 k*p.1 i ≤ p.1 k*p.2 i := by
  rcases eq_or_ne k i with rfl|hn
  · rw [mul_comm]
  exact hp.2.2 k hn

private lemma pure_B {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i : Fin N)
    {p : Pt N × Pt N} (hp : p ∈ Rset i) : Bop i (Upure q) p ≤ 0 := by
  obtain ⟨j,hj⟩ := realize q p.2
  unfold Bop; rw [hj]
  linarith only [mul_le_mul_of_nonneg_right (pair_le hp j) (hq j).le,
    mul_le_mul_of_nonneg_left (best q p.1 j) (hp.2.1.1 i)]

private lemma tight_reassign {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i)
    {i j : Fin N} {p : Pt N × Pt N} (hp : p ∈ Rset i) (he : Bop i (Upure q) p = 0)
    (hn : p.1 i ≠ 0 ∨ p.2 i ≠ 0) (hj : p.2 ∈ region q j) :
    p.1 ∈ region q j ∧ p ∈ Rset j ∧ ∀ U : Pt N → ℝ,
      p.1 i / p.1 j * Bop j U p = Bop i U p := by
  have h1 := positive_pure hq hp.1
  have h2 := positive_pure hq hp.2.1
  change p.1 i*Upure q p.2 - p.2 i*Upure q p.1=0 at he
  have hxy : 0 < p.1 i ∧ 0 < p.2 i := by
    rcases (hp.1.1 i).eq_or_lt with h|h
    · rw [← h,zero_mul,zero_sub,neg_eq_zero,mul_eq_zero] at he
      exact False.elim (hn.elim (fun hn => hn h.symm) (fun hn => (he.elim hn h1.ne')))
    rcases (hp.2.1.1 i).eq_or_lt with k|k
    · rw [← k,zero_mul,sub_zero] at he; exact False.elim ((mul_pos h h2).ne' he)
    exact ⟨h,k⟩
  have he2 := ((mem_region hq j).1 hj).2
  have he1 : Upure q p.1 = p.1 j*q j := by
    apply le_antisymm _ (best q p.1 j)
    apply le_of_mul_le_mul_left (a := p.2 i) _ hxy.2
    rw [he2] at he
    linarith only [he,mul_le_mul_of_nonneg_right (pair_le hp j) (hq j).le]
  have he' : p.1 i*p.2 j = p.2 i*p.1 j := by
    rw [he1,he2] at he
    exact mul_right_cancel₀ (hq j).ne' (by linarith only [he])
  have hr := (mem_region hq j).2 ⟨hp.1,he1⟩
  refine ⟨hr,⟨hp.1,hp.2.1,?_⟩,?_⟩
  · intro k _
    apply le_of_mul_le_mul_left (a := p.2 i) _ hxy.2
    have m := mul_le_mul_of_nonneg_right (pair_le hp k) (hp.2.1.1 j)
    linear_combination m - (p.2 k)*he'
  · intro U; unfold Bop
    field_simp [hr.2.1.ne']; linear_combination -(U p.1)*he'

private def chosen {N} (q : Pt N) (j : Fin N) : Set (Pt N) :=
  {θ | θ ∈ region q j ∧ ∀ k, k < j → θ ∉ region q k}

private lemma chosen_meas {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (j : Fin N) :
    MeasurableSet (chosen q j) := by
  have he : chosen q j = region q j ∩ ⋂ k : {k : Fin N // k < j}, (region q k.1)ᶜ := by
    ext; simp [chosen]
  rw [he]; exact (compact_region hq j).measurableSet.inter
    (MeasurableSet.iInter fun k => (compact_region hq k.1).measurableSet.compl)

private lemma chosen_unique {N} [Nonempty (Fin N)] {q θ : Pt N} (hq : ∀ i, 0 < q i)
    (ht : θ ∈ simplex N) : ∃! j, θ ∈ chosen q j := by
  classical
  let s := Finset.univ.filter (fun k => θ ∈ region q k)
  have hem (k) : k ∈ s ↔ θ ∈ region q k := by simp [s]
  obtain ⟨k,hk⟩ := realize q θ
  have hn : s.Nonempty := ⟨k,(hem _).2 ((mem_region hq _).2 ⟨ht,hk⟩)⟩
  let j := s.min' hn
  have hj := (hem _).1 (s.min'_mem hn)
  have hmin (l) (hl : θ ∈ region q l) : j ≤ l := s.min'_le l ((hem _).2 hl)
  refine ⟨j,⟨hj,fun l hl hv => hl.not_ge (hmin l hv)⟩,?_⟩
  intro l hl
  exact le_antisymm (le_of_not_gt fun hjl => hl.2 j hjl hj) (hmin l hl.1)

private def slab {N} (q : Pt N) (j : Fin N) : Set (Pt N × Pt N) :=
  Rset j ∩ (region q j ×ˢ region q j)
private def piece {N} (q : Pt N) (j : Fin N) : Set (Pt N × Pt N) :=
  slab q j ∩ Prod.snd ⁻¹' chosen q j
private noncomputable def factor {N} (q : Pt N) (i j : Fin N) :=
  (piece q j).indicator (fun p : Pt N × Pt N => p.1 i / p.1 j)

private lemma piece_meas {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (j : Fin N) :
    MeasurableSet (piece q j) :=
  ((compact_R j).measurableSet.inter ((compact_region hq j).measurableSet.prod
    (compact_region hq j).measurableSet)).inter (measurable_snd (chosen_meas hq j))

private lemma factor_meas {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i j : Fin N) :
    Measurable (factor q i j) := Measurable.indicator (by fun_prop) (piece_meas hq j)

private lemma factor_bounds {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) (i j : Fin N)
    (p : Pt N × Pt N) : 0 ≤ factor q i j p ∧ factor q i j p ≤ q j/q i := by
  classical
  by_cases hp : p ∈ piece q j
  · rw [factor,indicator_of_mem hp]
    have hj := hp.1.2.1
    exact ⟨div_nonneg (hj.1.1 i) hj.2.1.le,(div_le_div_iff₀ hj.2.1 (hq i)).2
      (by linarith only [(best q p.1 i).trans_eq ((mem_region hq j).1 hj).2])⟩
  rw [factor,indicator_of_notMem hp]
  exact ⟨le_rfl,(div_pos (hq j) (hq i)).le⟩

private lemma split_B {N} [Nonempty (Fin N)] {q : Pt N} (hq : ∀ i, 0 < q i) {i : Fin N}
    {p : Pt N × Pt N} (hp : p ∈ Rset i) (he : Bop i (Upure q) p = 0) (U : Pt N → ℝ) :
    Bop i U p = ∑ j, factor q i j p * Bop j U p := by
  classical
  by_cases hn : p.1 i ≠ 0 ∨ p.2 i ≠ 0
  · obtain ⟨j,hj,huniq⟩ := chosen_unique hq hp.2.1
    obtain ⟨hr,hR,hw⟩ := tight_reassign hq hp he hn hj.1
    have hm : p ∈ piece q j := ⟨⟨hR,hr,hj.1⟩,hj⟩
    rw [Finset.sum_eq_single j]
    · rw [factor,indicator_of_mem hm]; exact (hw U).symm
    · intro k _ hk
      have hn : p ∉ piece q k := fun h => hk (huniq k h.2)
      simp [factor,indicator_of_notMem hn]
    · simp
  · push_neg at hn
    have hz (j : Fin N) : factor q i j p = 0 := by
      by_cases h : p ∈ piece q j <;> simp [factor,h,hn.1]
    simp [Bop,hn.1,hn.2,hz]

private lemma tight_ae {N} [Nonempty (Fin N)] (P : Primitives N) (hP : P.Standing)
    (q : Pt N) (x : Pt N → Pt N) (hx : IsPureOptionMech P.G P.s q x)
    {γ : Fin N → Measure (Pt N × Pt N)} (hc : IsDualCertificate P q γ) (i : Fin N) :
    ∀ᵐ p ∂γ i, Bop i (Upure q) p = 0 := by
  have memR (j) : ∀ᵐ p ∂γ j, p ∈ Rset j := ae_iff.mpr (hc.1 j).2
  have rest (j) := Measure.restrict_eq_self_of_ae_mem (memR j)
  let f j := Bop j (Upure q)
  have non (j) : f j ≤ᵐ[γ j] 0 := (memR j).mono fun _ hp => pure_B hx.1 j hp
  have it (j) : Integrable (f j) (γ j) := by
    letI := (hc.1 j).1
    rw [← rest j]
    exact (cont_B (pure_K hx.1) j).integrableOn_compact (compact_R j)
  have h := hc.2 _ (pure_K hx.1)
  rw [(lemma_2 P hP q x hx).2.2.2] at h
  simp_rw [rest] at h
  have hj (j) : (∫ p, f j p ∂γ j) ≤ 0 := integral_nonpos_of_ae (non j)
  have he : ∑ j, (∫ p, f j p ∂γ j) = 0 := le_antisymm (Finset.sum_nonpos fun j _ => hj j) h
  have hz := (Finset.sum_eq_zero_iff_of_nonpos (fun j _ => hj j)).mp he i (Finset.mem_univ i)
  have ha := (integral_eq_zero_iff_of_nonneg_ae ((non i).mono (fun p h => neg_nonneg.mpr h))
    (it i).neg).mp (by change (∫ p, - f i p ∂γ i) = 0; rw [integral_neg,hz,neg_zero])
  filter_upwards [ha] with p hp
  change - f i p = 0 at hp
  exact neg_eq_zero.mp hp

theorem solution {N : ℕ} (P : Primitives N) (hP : P.Standing) (q : Pt N) (x : Pt N → Pt N)
    (hx : IsPureOptionMech P.G P.s q x)
    (hcert : ∃ γ : Fin N → Measure (Pt N × Pt N), IsDualCertificate P q γ) :
    ∃ γ : Fin N → Measure (Pt N × Pt N), IsRegionwiseCertificate P q γ := by
  classical
  letI : NeZero N := ⟨Nat.ne_zero_of_lt (show 0 < N from lt_of_lt_of_le (by decide : 0 < 2) hP.1)⟩
  obtain ⟨γ,hγ⟩ := hcert
  letI (i : Fin N) : IsFiniteMeasure (γ i) := (hγ.1 i).1
  let η (i j : Fin N) := (γ i).withDensity (fun p => ENNReal.ofReal (factor q i j p))
  have fint (i j) : Integrable (factor q i j) (γ i) := by
    apply Integrable.of_bound (factor_meas hx.1 i j).aestronglyMeasurable (q j/q i)
    exact ae_of_all _ fun p => by rw [Real.norm_eq_abs,abs_of_nonneg (factor_bounds hx.1 i j p).1]; exact (factor_bounds hx.1 i j p).2
  letI (i j : Fin N) : IsFiniteMeasure (η i j) := isFiniteMeasure_withDensity_ofReal (fint i j).2
  have supη (i j) : ∀ᵐ p ∂η i j, p ∈ slab q j := by
    apply (ae_withDensity_iff (factor_meas hx.1 i j).ennreal_ofReal).2
    exact ae_of_all _ fun p hp => by
      by_contra hn
      have ho : p ∉ piece q j := fun h => hn h.1
      simp [factor,indicator_of_notMem ho] at hp
  let bar (j : Fin N) := ∑ i, η i j
  have sb (j) : bar j (slab q j)ᶜ = 0 := by
    dsimp only [bar]; rw [Measure.finsetSum_apply]
    exact Finset.sum_eq_zero fun i _ => ae_iff.mp (supη i j)
  have memR (i) : ∀ᵐ p ∂γ i, p ∈ Rset i := ae_iff.mpr (hγ.1 i).2
  have subR (j) : bar j (Rset j)ᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr inter_subset_left) (sb j)
  refine ⟨bar,⟨⟨fun j => ⟨inferInstanceAs (IsFiniteMeasure (∑ i, η i j)),subR j⟩,?_⟩,sb⟩⟩
  intro U hU
  apply (hγ.2 U hU).trans_eq
  have it (i j) : Integrable (Bop j U) (η i j) := by
    rw [← Measure.restrict_eq_self_of_ae_mem ((supη i j).mono (fun _ hp => hp.1))]
    exact (cont_B hU j).integrableOn_compact (compact_R j)
  have im (i j) : Integrable (fun p => factor q i j p * Bop j U p) (γ i) := by
    have h := (integrable_withDensity_iff_integrable_smul' (factor_meas hx.1 i j).ennreal_ofReal
      (ae_of_all (γ i) fun _ => ENNReal.ofReal_lt_top)).1 (it i j)
    simpa [ENNReal.toReal_ofReal (factor_bounds hx.1 i j _).1] using h
  have ie (i j) : ∫ p, Bop j U p ∂η i j = ∫ p, factor q i j p * Bop j U p ∂γ i := by
    dsimp only [η]; rw [integral_withDensity_eq_integral_toReal_smul (factor_meas hx.1 i j).ennreal_ofReal
      (ae_of_all (γ i) fun _ => ENNReal.ofReal_lt_top)]
    exact integral_congr_ae (ae_of_all _ fun p => by simp [ENNReal.toReal_ofReal (factor_bounds hx.1 i j p).1])
  calc
    _ = ∑ i, ∑ j, ∫ p, factor q i j p * Bop j U p ∂γ i := by
      apply Finset.sum_congr rfl; intro i _
      rw [Measure.restrict_eq_self_of_ae_mem (memR i),← integral_finsetSum _ (fun j _ => im i j)]
      exact integral_congr_ae ((memR i).and (tight_ae P hP q x hx hγ i) |>.mono
        (fun _ h => split_B hx.1 h.1 h.2 U))
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro j _
      rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr (subR j))]
      dsimp only [bar]; rw [integral_finsetSum_measure (fun i _ => it i j)]
      simp_rw [ie]
