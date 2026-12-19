-- Prove2me | solution 1 for LipStableCA.claim_4_6
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:59.867284+00:00
-- url     : https://prove2.me/submissions/c2a22dcd-a7c1-45cd-a7e9-3bd1c735a315

import Definitions.hex_32.hex_42.Def_LipStableCA_randomDiscount
import Definitions.hex_cc.hex_d8.Def_LipStableCA_emd

open LipStableCA

open MeasureTheory

local instance unit_prob : IsProbabilityMeasure unitLaw := by
  constructor
  simp [unitLaw,Real.volume_Icc]

local instance discount_prob (n m : ℕ) : IsProbabilityMeasure (discountMeasure n m) := by
  unfold discountMeasure; infer_instance

local instance dseed_prob (n m : ℕ) : IsProbabilityMeasure (discountSeedMeasure n m) := by
  unfold discountSeedMeasure; infer_instance

private theorem coord_law {n m : ℕ} (i : Fin n) (B : Finset (Fin m)) :
    MeasurePreserving (fun U => U i B) (discountMeasure n m) unitLaw :=
  (measurePreserving_eval (fun _ => unitLaw) B).comp
    (measurePreserving_eval (fun _ => Measure.pi (fun _ : Finset (Fin m) => unitLaw)) i)

private theorem unit_ae : ∀ᵐ x ∂unitLaw, x ∈ Set.Icc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Icc

private theorem disc_support (n m : ℕ) : ∀ᵐ U ∂discountMeasure n m, ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1 := by
  apply ae_all_iff.mpr; intro j
  apply ae_all_iff.mpr; intro B
  exact (coord_law j B).quasiMeasurePreserving.ae unit_ae

private theorem disc_bound {n m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (U : Fin n → Finset (Fin m) → ℝ)
    (hU : ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1) (j : Fin n) (B : Finset (Fin m)) :
    discount ϵ U j B ∈ Set.Icc (1-ϵ) 1 := by
  unfold discount
  split
  · exact ⟨by linarith,le_rfl⟩
  have hu := hU j B
  have h := Real.rpow_le_one hu.1 hu.2 (by positivity : 0 ≤ 1 / (m : ℝ))
  have hn := Real.rpow_nonneg hu.1 (1 / (m : ℝ))
  exact ⟨by nlinarith,by nlinarith⟩

private theorem first_spec {α : Type*} (ord : LinearOrder α) (s : Finset α) (hs : s.Nonempty)
    (f : α → ℝ) : firstMaximizerOn ord s hs f ∈ s ∧
    (∀ b ∈ s, f b ≤ f (firstMaximizerOn ord s hs f)) ∧
    (∀ b ∈ s, (∀ c ∈ s, f c ≤ f b) → ord.le (firstMaximizerOn ord s hs f) b) := by
  classical
  letI := ord
  let D := s.filter fun a => ∀ b ∈ s, f b ≤ f a
  have hd : D.Nonempty := by
    obtain ⟨a,ha,hh⟩ := Finset.exists_max_image s f hs
    exact ⟨a,Finset.mem_filter.mpr ⟨ha,hh⟩⟩
  have hx := Finset.mem_filter.mp (D.min'_mem hd)
  refine ⟨hx.1,hx.2,?_⟩
  intro b hb hh
  exact D.min'_le b (Finset.mem_filter.mpr ⟨hb,hh⟩)

open MeasureTheory

private theorem measurable_cases {Ω A B : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [MeasurableSpace B]
    [Finite A] [MeasurableSingletonClass A] {S : Ω → A} (hs : Measurable S) (f : Ω → A → B)
    (hf : ∀ a, Measurable (fun ω => f ω a)) : Measurable (fun ω => f ω (S ω)) := by
  intro U hU
  have he : (fun ω => f ω (S ω)) ⁻¹' U = ⋃ a, S ⁻¹' {a} ∩ (fun ω => f ω a) ⁻¹' U := by
    ext ω
    simp
  rw [he]
  exact MeasurableSet.iUnion fun a => (hs (measurableSet_singleton a)).inter (hf a hU)

private theorem meas_first {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A] [Finite A]
    (ord : LinearOrder A) (s : Finset A) (hs : s.Nonempty) (f : Ω → A → ℝ)
    (hf : ∀ a, Measurable fun ω => f ω a) : Measurable fun ω => firstMaximizerOn ord s hs (f ω) := by
  classical
  letI := ord
  let w := fun ω => firstMaximizerOn ord s hs (f ω)
  have hw := fun ω => first_spec ord s hs (f ω)
  apply measurable_to_countable
  intro y
  have he : w ⁻¹' {w y} = ⋂ b : ↥s, {ω | f ω b ≤ f ω (w y)} ∩
      {ω | b.val < w y → f ω b < f ω (w y)} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_inter_iff, Set.mem_setOf_eq]
    constructor
    · intro h b
      rw [← h]
      refine ⟨(hw ω).2.1 _ b.property,?_⟩
      intro hb
      by_contra! hge
      exact (not_le.mpr hb) ((hw ω).2.2 _ b.property (fun c hc => ((hw ω).2.1 c hc).trans hge))
    · intro h
      have hle : w ω ≤ w y := (hw ω).2.2 _ (hw y).1 (fun c hc => (h ⟨c,hc⟩).1)
      apply le_antisymm hle
      by_contra! hlt
      exact not_lt_of_ge ((hw ω).2.1 _ (hw y).1) ((h ⟨w ω,(hw ω).1⟩).2 hlt)
  change MeasurableSet (w ⁻¹' {w y})
  rw [he]
  apply MeasurableSet.iInter; intro b
  apply (measurableSet_le (hf b.val) (hf (w y))).inter
  by_cases h : b.val < w y
  · simp only [h,true_implies]
    exact measurableSet_lt (hf b.val) (hf (w y))
  · simp [h]

private theorem measurable_discount {n m : ℕ} (ϵ : ℝ) (i : Fin n) (B : Finset (Fin m)) :
    Measurable (fun U => discount ϵ U i B) := by
  unfold discount
  by_cases h : B = ∅
  · simp [h]
  simp only [if_neg h]
  fun_prop

private theorem measurable_selected {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) (v : Profile n m) :
    Measurable (fun U => selected ord (discount ϵ U) v) := by
  apply meas_first ord Finset.univ Finset.univ_nonempty (fun U => discountedWelfare (discount ϵ U) v)
  intro T
  apply Finset.measurable_sum
  exact fun i _ => (measurable_discount ϵ i _).mul measurable_const

private theorem measurable_chance {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) (v : Profile n m) (i : Fin n) :
    Measurable (fun U => discount ϵ U i ((selected ord (discount ϵ U) v).1 i)) :=
  measurable_cases (measurable_selected ord ϵ v) (fun U T => discount ϵ U i (T.1 i))
    (fun T => measurable_discount ϵ i _)

private theorem measurable_delivery {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) (v : Profile n m) (i : Fin n) :
    MeasurableSet {ω : DiscountSeed n m | ω.2 i < discount ϵ ω.1 i ((selected ord (discount ϵ ω.1) v).1 i)} :=
  measurableSet_lt ((measurable_pi_apply i).comp measurable_snd) ((measurable_chance ord ϵ v i).comp measurable_fst)

private theorem measurable_disc_alloc {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) :
    (randomDiscount ord ϵ).Measurable := by
  intro v _
  let g := fun (ω : DiscountSeed n m) i => if ω.2 i < discount ϵ ω.1 i ((selected ord (discount ϵ ω.1) v).1 i)
    then true else false
  have hg : Measurable g := by
    apply measurable_pi_lambda
    intro i
    exact Measurable.ite (measurable_delivery ord ϵ v i) measurable_const measurable_const
  let f := fun p : Alloc n m × (Fin n → Bool) => p.1.restrict (Finset.univ.filter fun i => p.2 i)
  have he : (randomDiscount ord ϵ).alloc v = fun ω => f (selected ord (discount ϵ ω.1) v, g ω) := by
    funext ω
    simp [randomDiscount,deliveredSet,g,f]
  rw [he]
  exact (measurable_of_finite f).comp (((measurable_selected ord ϵ v).comp measurable_fst).prodMk hg)

private theorem costs_nonneg {n m : ℕ} (p q : Alloc n m → ℝ) :
    BddBelow {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hγ.1 x) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem pushed_integral {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (g : Ω → A) (hg : Measurable g) (f : A → ℝ) :
    (∫ ω, f (g ω) ∂μ) = ∑ a, μ.real {ω | g ω = a} * f a := by
  rw [← integral_map hg.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_eq_mul,measureReal_def,Measure.map_apply hg (measurableSet_singleton _)]
  rfl

private theorem joint_cost {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n m : ℕ} (A B : Ω → Alloc n m) (ha : Measurable A) (hb : Measurable B) :
    emd (fun S => μ.real {ω | A ω = S}) (fun T => μ.real {ω | B ω = T}) ≤
      ∫ ω, l1Dist (A ω) (B ω) ∂μ := by
  let g := fun ω => (A ω,B ω)
  have hg : Measurable g := ha.prodMk hb
  let γ := fun x => μ.real {ω | g ω = x}
  have hc : IsCoupling (fun S => μ.real {ω | A ω = S}) (fun T => μ.real {ω | B ω = T}) γ := by
    refine ⟨fun _ => measureReal_nonneg,?_,?_⟩
    · intro S
      have h := pushed_integral (μ := μ) g hg (fun x => if x.1 = S then 1 else 0)
      rw [Fintype.sum_prod_type] at h
      have h' := integral_indicator_one (μ := μ) (ha (measurableSet_singleton S))
      simp only [← Finset.sum_mul] at h
      simp [mul_ite] at h
      exact (h'.symm.trans h).symm
    · intro T
      have h := pushed_integral (μ := μ) g hg (fun x => if x.2 = T then 1 else 0)
      rw [Fintype.sum_prod_type,Finset.sum_comm] at h
      have h' := integral_indicator_one (μ := μ) (hb (measurableSet_singleton T))
      simp only [← Finset.sum_mul] at h
      simp [mul_ite] at h
      exact (h'.symm.trans h).symm
  apply csInf_le (costs_nonneg _ _)
  exact ⟨γ,hc,pushed_integral g hg (fun x => l1Dist x.1 x.2)⟩

private theorem cost_cap {n m : ℕ} (S T : Alloc n m) {r : ℕ}
    (hs : (∑ i, (S.1 i).card) ≤ r) (ht : (∑ i, (T.1 i).card) ≤ r) : l1Dist S T ≤ 2 * r := by
  have h : ∀ A : Alloc n m, (∑ i, ∑ j, incidence A i j) = ((∑ i, (A.1 i).card : ℕ) : ℝ) := by
    intro A
    simp [incidence]
  have hle : l1Dist S T ≤ ∑ i, ∑ j, (incidence S i j + incidence T i j) := by
    apply Finset.sum_le_sum; intro i _
    apply Finset.sum_le_sum; intro j _
    unfold incidence; split_ifs <;> norm_num
  simp only [Finset.sum_add_distrib,h] at hle
  linarith [Nat.cast_le (α := ℝ) |>.mpr hs, Nat.cast_le (α := ℝ) |>.mpr ht]

private theorem size_cap {n m : ℕ} (T : Alloc n m) : (∑ i, (T.1 i).card) ≤ m := by
  have h : Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) T.1 := fun a _ b _ h => T.2 a b h
  rw [← Finset.card_biUnion h]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)

theorem solution {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) (v w : Profile n m) (hv : IsProfile v) (hw : IsProfile w) :
    emd ((randomDiscount ord ϵ).law (discountSeedMeasure n m) v)
        ((randomDiscount ord ϵ).law (discountSeedMeasure n m) w) ≤
      2 * (m : ℝ) * (discountMeasure n m).real
        {U | selected ord (discount ϵ U) v ≠ selected ord (discount ϵ U) w} := by
  let A := (randomDiscount ord ϵ).alloc v
  let B := (randomDiscount ord ϵ).alloc w
  let μ := discountSeedMeasure n m
  have ha : Measurable A := measurable_disc_alloc ord ϵ _ hv
  have hb : Measurable B := measurable_disc_alloc ord ϵ _ hw
  let E := {U | selected ord (discount ϵ U) v ≠ selected ord (discount ϵ U) w}
  have hE : MeasurableSet E := by
    exact (measurableSet_eq_fun (measurable_selected ord ϵ v) (measurable_selected ord ϵ w)).compl
  have hf : MeasurePreserving Prod.fst μ (discountMeasure n m) := measurePreserving_fst
  have hi : Integrable (fun ω => l1Dist (A ω) (B ω)) μ :=
    (integrable_map_measure (measurable_of_finite (fun p : Alloc n m × Alloc n m => l1Dist p.1 p.2)).aestronglyMeasurable
      (ha.prodMk hb).aemeasurable).mp Integrable.of_finite
  apply le_trans (joint_cost (μ := μ) A B ha hb)
  calc
    _ ≤ ∫ ω, (Prod.fst ⁻¹' E).indicator (fun _ => (2:ℝ)*m) ω ∂μ := by
      apply integral_mono hi ((integrable_const _).indicator (hf.measurable hE))
      intro ω
      by_cases h : ω ∈ Prod.fst ⁻¹' E
      · rw [Set.indicator_of_mem h]
        exact cost_cap _ _ (size_cap _) (size_cap _)
      · have he : selected ord (discount ϵ ω.1) v = selected ord (discount ϵ ω.1) w := not_ne_iff.mp h
        have hAB : A ω = B ω := by simp only [A,B,randomDiscount,deliveredSet,he]
        simp [Set.indicator_of_notMem h,hAB,l1Dist]
    _ = _ := by
      rw [integral_indicator_const _ (hf.measurable hE),smul_eq_mul,mul_comm,measureReal_def,
        hf.measure_preimage hE.nullMeasurableSet]
      rfl
