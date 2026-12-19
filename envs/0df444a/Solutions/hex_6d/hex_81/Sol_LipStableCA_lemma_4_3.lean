-- Prove2me | solution 1 for LipStableCA.lemma_4_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:00.230685+00:00
-- url     : https://prove2.me/submissions/f4e64d2d-3cc2-4f40-b7ca-e4e7ebb24762

import Definitions.hex_32.hex_42.Def_LipStableCA_randomDiscount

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

private theorem sel_opt {n m : ℕ} (ord : LinearOrder (Alloc n m)) (a : Fin n → Finset (Fin m) → ℝ)
    (u : Profile n m) : (∀ T, discountedWelfare a u T ≤ discountedWelfare a u (selected ord a u)) ∧
    ∀ T, (∀ T', discountedWelfare a u T' ≤ discountedWelfare a u T) → ord.le (selected ord a u) T := by
  have h := first_spec ord Finset.univ Finset.univ_nonempty (discountedWelfare a u)
  exact ⟨fun T => h.2.1 T (Finset.mem_univ _),fun T ht => h.2.2 T (Finset.mem_univ _) (fun U _ => ht U)⟩

private theorem disc_split {n m : ℕ} (a : Fin n → Finset (Fin m) → ℝ) (u : Profile n m)
    (T : Alloc n m) (i : Fin n) :
    discountedWelfare a u T = othersDiscounted a u i T + a i (T.1 i) * u i (T.1 i) := by
  unfold discountedWelfare othersDiscounted
  exact (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm

private theorem disc_rest {n m : ℕ} (a : Fin n → Finset (Fin m) → ℝ) {u v : Profile n m}
    (i : Fin n) (he : ∀ j, j ≠ i → u j = v j) : othersDiscounted a u i = othersDiscounted a v i := by
  funext T
  apply Finset.sum_congr rfl
  intro j hj
  rw [he j (Finset.mem_erase.mp hj).1]

private theorem pay_bound {n m : ℕ} (ord : LinearOrder (Alloc n m)) (a : Fin n → Finset (Fin m) → ℝ)
    (ha : ∀ j B, 0 ≤ a j B) (v : Profile n m) (hv : IsProfile v) (i : Fin n) :
    0 ≤ expectedPayment ord a v i ∧ expectedPayment ord a v i ≤ a i ((selected ord a v).1 i) * v i ((selected ord a v).1 i) := by
  unfold expectedPayment
  refine ⟨sub_nonneg.mpr (Finset.le_sup' (othersDiscounted a v i) (Finset.mem_univ _)),?_⟩
  rw [sub_le_iff_le_add', ← disc_split]
  apply Finset.sup'_le
  intro T _
  apply le_trans _ ((sel_opt ord a v).1 T)
  rw [disc_split a v T i]
  have hn := (hv i).2 ∅ (T.1 i) (Finset.empty_subset _)
  rw [(hv i).1] at hn
  exact le_add_of_nonneg_right (mul_nonneg (ha i _) hn)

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

private theorem measurable_disc_pay {n m : ℕ} (ord : LinearOrder (Alloc n m)) (ϵ : ℝ) :
    (randomDiscount ord ϵ).PayMeasurable := by
  intro v _ i
  let g := fun U => othersDiscounted (discount ϵ U) v i
  have hg : ∀ T, Measurable (fun U => g U T) := by
    intro T
    apply Finset.measurable_sum
    exact fun j _ => (measurable_discount ϵ j _).mul measurable_const
  have hsup : Measurable (fun U => Finset.univ.sup' Finset.univ_nonempty (g U)) := by
    have h := Finset.measurable_sup' Finset.univ_nonempty (f := fun T U => g U T) (fun T _ => hg T)
    convert h using 1
    funext U
    simp only [Finset.sup'_apply]
  have hh : Measurable (fun U => expectedPayment ord (discount ϵ U) v i) :=
    hsup.sub (measurable_cases (measurable_selected ord ϵ v) g hg)
  exact Measurable.ite (measurable_delivery ord ϵ v i)
    ((hh.div (measurable_chance ord ϵ v i)).comp measurable_fst) measurable_const

private theorem uniform_lt {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    unitLaw.real (Set.Iio x) = x := by
  have he : Set.Iio x ∩ Set.Icc (0:ℝ) 1 = Set.Ico 0 x := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Iio, Set.mem_Icc, Set.mem_Ico]
    constructor
    · exact fun h => ⟨h.2.1,h.1⟩
    · exact fun h => ⟨h.2,h.1,h.2.le.trans hx.2⟩
  rw [measureReal_def,unitLaw,Measure.restrict_apply measurableSet_Iio,he,Real.volume_Ico,
    sub_zero,ENNReal.toReal_ofReal hx.1]

private theorem coin_value {n : ℕ} (i : Fin n) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    (∫ C, if C i < a then x else 0 ∂(Measure.pi fun _ : Fin n => unitLaw)) = a * x := by
  let μ := Measure.pi fun _ : Fin n => unitLaw
  have hp : MeasurePreserving (fun C => C i) μ unitLaw := measurePreserving_eval _ _
  have he : μ.real {C | C i < a} = a := by
    apply Eq.trans _ (uniform_lt ha)
    rw [measureReal_def,measureReal_def,← hp.map_eq,Measure.map_apply hp.measurable measurableSet_Iio]
    rfl
  have h := integral_indicator_const (μ := μ) x (measurableSet_lt (measurable_pi_apply i) (measurable_const (a := a)))
  rw [he,smul_eq_mul] at h
  exact h

private theorem lemma_4_4 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) :
    (randomDiscount ord ϵ).IsExPostIR (discountSeedMeasure n m) ∧
      ∀ v : Profile n m, IsProfile v → ∀ i, ∀ᵐ ω ∂(discountSeedMeasure n m),
        0 ≤ (randomDiscount ord ϵ).pay v ω i := by
  have hs : ∀ᵐ ω ∂discountSeedMeasure n m, ∀ j B, ω.1 j B ∈ Set.Icc (0 : ℝ) 1 := by
    exact (Measure.quasiMeasurePreserving_fst (μ := discountMeasure n m) (ν := Measure.pi (fun _ : Fin n => unitLaw))).ae
      (disc_support n m)
  have hb : ∀ v : Profile n m, IsProfile v → ∀ i, ∀ᵐ ω ∂discountSeedMeasure n m,
      0 ≤ (randomDiscount ord ϵ).pay v ω i ∧ (randomDiscount ord ϵ).pay v ω i ≤
        v i (((randomDiscount ord ϵ).alloc v ω).1 i) := by
    intro v hv i
    filter_upwards [hs] with ω hω
    have hp : ∀ j B, 0 < discount ϵ ω.1 j B := fun j B =>
      lt_of_lt_of_le (sub_pos.mpr h1) (disc_bound h0 ω.1 hω j B).1
    have ht := pay_bound ord (discount ϵ ω.1) (fun j B => (hp j B).le) v hv i
    simp only [randomDiscount,Alloc.restrict,deliveredSet,Finset.mem_filter,Finset.mem_univ,true_and]
    split
    · refine ⟨div_nonneg ht.1 (hp i _).le,(div_le_iff₀ (hp i _)).mpr ?_⟩
      rw [mul_comm]; exact ht.2
    · rw [(hv i).1]; exact ⟨le_rfl,le_rfl⟩
  refine ⟨fun v hv i => ?_,fun v hv i => ?_⟩
  · filter_upwards [hb v hv i] with ω hω using sub_nonneg.mpr hω.2
  · filter_upwards [hb v hv i] with ω hω using hω.1

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

private theorem valid_update {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u : Finset (Fin m) → ℝ} (hu : IsValuation u) : IsProfile (Function.update v i u) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hu
  · simpa [h] using hv j

private theorem seed_ir {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ}
    (h0 : 0 < ϵ) (h1 : ϵ < 1) (v : Profile n m) (hv : IsProfile v) (i : Fin n) :
    Integrable (fun ω => (randomDiscount ord ϵ).pay v ω i) (discountSeedMeasure n m) := by
  obtain ⟨h,hp⟩ := lemma_4_4 hm ord h0 h1
  apply (integrable_const (v i Finset.univ)).mono' ((measurable_disc_pay ord ϵ _ hv i).aestronglyMeasurable)
  filter_upwards [h v hv i,hp v hv i] with ω hω hω'
  rw [Real.norm_eq_abs,abs_of_nonneg hω']
  exact (sub_nonneg.mp hω).trans ((hv i).2 _ _ (Finset.subset_univ _))

private theorem conditional_utility {n m : ℕ} (ord : LinearOrder (Alloc n m)) {ϵ : ℝ}
    (h0 : 0 < ϵ) (h1 : ϵ < 1) (i : Fin n) (v w : Profile n m) (hv : IsProfile v)
    (he : ∀ j, j ≠ i → w j = v j) (U : Fin n → Finset (Fin m) → ℝ)
    (hU : ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1) :
    (∫ C, v i (((randomDiscount ord ϵ).alloc w (U,C)).1 i) - (randomDiscount ord ϵ).pay w (U,C) i
      ∂(Measure.pi fun _ : Fin n => unitLaw)) =
      discountedWelfare (discount ϵ U) v (selected ord (discount ϵ U) w) -
      Finset.univ.sup' Finset.univ_nonempty (othersDiscounted (discount ϵ U) v i) := by
  let a := discount ϵ U
  let T := selected ord a w
  let x := a i (T.1 i)
  have ht := disc_bound h0 U hU i (T.1 i)
  have hx : 0 < x := lt_of_lt_of_le (sub_pos.mpr h1) ht.1
  have eq : ∀ C : Fin n → ℝ, v i (((randomDiscount ord ϵ).alloc w (U,C)).1 i) -
      (randomDiscount ord ϵ).pay w (U,C) i = if C i < x then v i (T.1 i) - expectedPayment ord a w i / x else 0 := by
    intro C
    simp only [randomDiscount,Alloc.restrict,deliveredSet,Finset.mem_filter,Finset.mem_univ,true_and]
    change v i (if C i < x then T.1 i else ∅) - (if C i < x then expectedPayment ord a w i / x else 0) = _
    split
    · rfl
    · rw [(hv i).1,sub_zero]
  simp_rw [eq]
  rw [coin_value i (show x ∈ Set.Icc (0 : ℝ) 1 from ⟨hx.le,ht.2⟩),mul_sub,mul_div_cancel₀ _ hx.ne',
    expectedPayment, disc_rest a i he, disc_split _ _ _ i]
  change x * v i (T.1 i) - (_ - othersDiscounted a v i T) = othersDiscounted a v i T + x * v i (T.1 i) - _
  ring

theorem solution {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) : (randomDiscount ord ϵ).IsTIE (discountSeedMeasure n m) := by
  refine ⟨fun v hv i => seed_ir hm ord h0 h1 v hv i, ?_⟩
  intro i v u hv hu
  let w := Function.update v i u
  have hw : IsProfile w := valid_update hv i hu
  let f := fun t (ω : DiscountSeed n m) => v i (((randomDiscount ord ϵ).alloc t ω).1 i) -
    (randomDiscount ord ϵ).pay t ω i
  have hi : ∀ t, IsProfile t → Integrable (f t) (discountSeedMeasure n m) := fun t ht =>
    (law_int _ (measurable_disc_alloc ord ϵ t ht) (fun S => v i (S.1 i))).sub (seed_ir hm ord h0 h1 t ht i)
  change (∫ ω, f w ω ∂discountSeedMeasure n m) ≤ ∫ ω, f v ω ∂discountSeedMeasure n m
  unfold discountSeedMeasure at hi ⊢
  rw [integral_prod _ (hi w hw),integral_prod _ (hi v hv)]
  apply integral_mono_ae (hi w hw).integral_prod_left (hi v hv).integral_prod_left
  filter_upwards [disc_support n m] with U hU
  unfold f
  rw [conditional_utility ord h0 h1 i v w hv (by intro j hj; simp [w,hj]) U hU,
    conditional_utility ord h0 h1 i v v hv (fun _ _ => rfl) U hU]
  exact sub_le_sub ((sel_opt ord _ v).1 _) le_rfl
