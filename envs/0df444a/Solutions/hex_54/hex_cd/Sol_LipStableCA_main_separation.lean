-- Prove2me | solution 1 for LipStableCA.main_separation
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:08.332501+00:00
-- url     : https://prove2.me/submissions/e88ea994-d4dd-41b3-9108-41269d2df363

import Definitions.hex_d2.hex_31.Def_LipStableCA_randomBlock
import Definitions.hex_3a.hex_25.Def_LipStableCA_IsLipschitz
import Definitions.hex_64.hex_42.Def_LipStableCA_discountIndex
import Definitions.hex_46.hex_cf.Def_LipStableCA_targetProfile
import Definitions.hex_e0.hex_c9.Def_LipStableCA_hardProfile
import Definitions.hex_3f.hex_97.Def_LipStableCA_offerBundle
universe u
open MeasureTheory

open LipStableCA

namespace DiscountAuction

open LipStableCA

open MeasureTheory ComplementFreeCA.CFRounding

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

private noncomputable def ra (m : ℕ) (ϵ x : ℝ) := 1 - ϵ * x ^ (1 / (m : ℝ))

private theorem ra_meas (m : ℕ) (ϵ : ℝ) : Measurable (ra m ϵ) := by unfold ra; fun_prop

private theorem ra_mem {m : ℕ} {ϵ x : ℝ} (h0 : 0 < ϵ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ra m ϵ x ∈ Set.Icc (1 - ϵ) 1 := by
  unfold ra
  have h := Real.rpow_le_one hx.1 hx.2 (by positivity : 0 ≤ 1 / (m : ℝ))
  have hn := Real.rpow_nonneg hx.1 (1 / (m : ℝ))
  exact ⟨by nlinarith, by nlinarith⟩

private theorem root_pow {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ (1 / (m : ℝ))) ^ m = x := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx,div_mul_cancel₀ _ hp.ne',Real.rpow_one]

private theorem real_mono_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {A B : Set Ω} (h : ∀ᵐ x ∂μ, x ∈ A → x ∈ B) : μ.real A ≤ μ.real B :=
  ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae h)

private theorem real_coord {n m : ℕ} (ϵ : ℝ) (i : Fin n) {B : Finset (Fin m)} (hB : B ≠ ∅)
    (s : Set ℝ) (hs : MeasurableSet s) :
    (discountMeasure n m).real ((fun U => discount ϵ U i B) ⁻¹' s) = unitLaw.real ((ra m ϵ) ⁻¹' s) := by
  rw [measureReal_def,measureReal_def,← (coord_law i B).map_eq,
    Measure.map_apply (coord_law i B).measurable ((ra_meas _ _) hs)]
  simp only [discount,if_neg hB,Set.preimage_preimage,Function.comp_def,ra]

private theorem ra_tail {m : ℕ} (hm : 1 ≤ m) {ϵ b : ℝ} (h0 : 0 < ϵ) (hb : b ∈ Set.Icc (1-ϵ) 1) :
    unitLaw.real {x | b < ra m ϵ x} = ((1-b)/ϵ)^m := by
  let r := (1-b)/ϵ
  have hr : 0 ≤ r := div_nonneg (by linarith [hb.2]) h0.le
  have hu : r ≤ 1 := (div_le_one h0).mpr (by linarith [hb.1])
  have he : {x | b < ra m ϵ x} =ᵐ[unitLaw] Set.Iio (r ^ m) := by
    filter_upwards [unit_ae] with x hx
    apply propext
    change b < ra m ϵ x ↔ x < r ^ m
    have hn := Real.rpow_nonneg hx.1 (1/(m : ℝ))
    have ho : b < ra m ϵ x ↔ x ^ (1/(m : ℝ)) < r := by
      unfold ra r; rw [lt_div_iff₀ h0]; constructor <;> intro h <;> linarith
    rw [ho]
    constructor
    · intro h
      exact (root_pow hm hx.1) ▸ pow_lt_pow_left₀ h hn (by omega : m ≠ 0)
    · intro h
      by_contra! hn'
      have hp := pow_le_pow_left₀ hr hn' m
      rw [root_pow hm hx.1] at hp
      exact (not_le.mpr h) hp
  rw [measureReal_congr he]
  exact uniform_lt ⟨pow_nonneg hr _,pow_le_one₀ hr hu⟩

private theorem pow_gap {x y : ℝ} (hy : 0 ≤ y) (hxy : y ≤ x) (m : ℕ) :
    x^m - y^m ≤ (m : ℝ) * (x-y) * x^(m-1) := by
  have hx := hy.trans hxy
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.succ_sub_one]
    induction m with
    | zero => simp
    | succ k ih =>
      have h := mul_le_mul_of_nonneg_left ih hx
      have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hxy (k+1)) (sub_nonneg.mpr hxy)
      push_cast at h ⊢
      simp only [pow_succ] at h hh ⊢
      linarith

private theorem pow_exponent {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    (r ^ m) ^ (1 - 1 / (m : ℝ)) = r ^ (m-1) := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  rw [← Real.rpow_natCast r m,← Real.rpow_mul hr, ← Real.rpow_natCast r (m-1),Nat.cast_sub hm, Nat.cast_one]
  congr 1
  field_simp
  <;> ring

private theorem exp_shift {a b η : ℝ} (ha : a ≤ 1) (h : a ≤ Real.exp η * b) (hη : 0 ≤ η) : a - b ≤ η := by
  by_cases hx : a < 0
  · by_cases hb : b < 0
    · have he : 1 ≤ Real.exp η := Real.one_le_exp hη
      nlinarith
    · linarith
  have hh := mul_le_mul_of_nonneg_left h (Real.exp_pos (-η)).le
  rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero,one_mul] at hh
  nlinarith [mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-η)) (not_lt.mp hx)]

private theorem ra_window {m : ℕ} (hm : 1 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) (b η : ℝ) (hη : 0 ≤ η) :
    unitLaw.real {x | b ≤ ra m ϵ x ∧ ra m ϵ x ≤ Real.exp η * b} ≤
      (m : ℝ) / ϵ * η * (unitLaw.real {x | b < ra m ϵ x}) ^ (1-1/(m : ℝ)) := by
  by_cases hb : b ≤ 1
  · let r := min 1 ((1-b)/ϵ)
    let l := max 0 (r-η/ϵ)
    have hr : 0 ≤ r := le_min zero_le_one (div_nonneg (sub_nonneg.mpr hb) h0.le)
    have hl : 0 ≤ l := le_max_left _ _
    have hlr : l ≤ r := max_le hr (sub_le_self _ (div_nonneg hη h0.le))
    have hpow : r^m ≤ unitLaw.real {x | b < ra m ϵ x} := by
      let c := max b (1-ϵ)
      have hc : c ∈ Set.Icc (1-ϵ) 1 := ⟨le_max_right _ _,max_le hb (by linarith)⟩
      have he : r = (1-c)/ϵ := by
        rcases le_total b (1-ϵ) with h|h
        · unfold r c
          rw [max_eq_right h, min_eq_left ((one_le_div h0).mpr (by linarith))]
          field_simp; ring
        · unfold r c
          rw [max_eq_left h,min_eq_right ((div_le_one h0).mpr (by linarith))]
      rw [he,← ra_tail hm h0 hc]
      refine measureReal_mono ?_
      intro x hx
      exact (le_max_left b (1-ϵ)).trans_lt (show c < ra m ϵ x from hx)
    have hwin : unitLaw.real {x | b ≤ ra m ϵ x ∧ ra m ϵ x ≤ Real.exp η * b} ≤ r^m-l^m := by
      have hm' : l^m ≤ r^m := pow_le_pow_left₀ hl hlr m
      have hmeasure : volume.real (Set.Icc (l^m) (r^m)) = r^m-l^m := by
        rw [measureReal_def,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hm')]
      rw [← hmeasure]
      apply le_trans _ (show unitLaw.real (Set.Icc (l^m) (r^m)) ≤ _ from
        ENNReal.toReal_mono (by simp [Real.volume_Icc]) (Measure.restrict_le_self _))
      apply real_mono_ae
      filter_upwards [unit_ae] with x hx
      rintro ⟨ha,hb'⟩
      have h₀ := Real.rpow_nonneg hx.1 (1/(m : ℝ))
      have h₁ := Real.rpow_le_one hx.1 hx.2 (by positivity : 0 ≤ 1 / (m : ℝ))
      have h₂ := exp_shift (ra_mem (m := m) h0 hx).2 hb' hη
      unfold ra at ha h₂
      have hu : x^(1/(m : ℝ)) ≤ r := le_min h₁ ((le_div_iff₀ h0).mpr (by linarith))
      have hd : l ≤ x^(1/(m : ℝ)) := by
        apply max_le h₀
        rw [sub_le_iff_le_add]
        apply (min_le_right _ _).trans
        rw [div_le_iff₀ h0,add_mul,div_mul_cancel₀ _ h0.ne']
        linarith
      have h3 := pow_le_pow_left₀ hl hd m
      have h4 := pow_le_pow_left₀ h₀ hu m
      rw [root_pow hm hx.1] at h3 h4
      exact ⟨h3,h4⟩
    have he : 0 ≤ 1-1/(m : ℝ) := sub_nonneg.mpr
      ((div_le_one (by exact_mod_cast hm : 0 < (m : ℝ))).mpr (by exact_mod_cast hm))
    have ht : r^(m-1) ≤ (unitLaw.real {x | b < ra m ϵ x})^(1-1/(m:ℝ)) := by
      rw [← pow_exponent hm hr]
      exact Real.rpow_le_rpow (by positivity) hpow he
    refine hwin.trans ((pow_gap hl hlr m).trans (mul_le_mul ?_ ht (by positivity) (by positivity)))
    rw [div_mul_eq_mul_div,le_div_iff₀ h0]
    have h : r-l ≤ η/ϵ := by unfold l; linarith [le_max_right (0:ℝ) (r-η/ϵ)]
    have := mul_le_mul_of_nonneg_left ((le_div_iff₀ h0).mp h) (Nat.cast_nonneg (α := ℝ) m)
    linarith
  · have hn : unitLaw.real {x | b ≤ ra m ϵ x ∧ ra m ϵ x ≤ Real.exp η * b} ≤ unitLaw.real ∅ := by
      apply real_mono_ae
      filter_upwards [unit_ae] with x hx
      exact fun h => (hb (h.1.trans (ra_mem h0 hx).2)).elim
    rw [measureReal_empty] at hn
    exact hn.trans (by positivity)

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

private theorem resample {I A : Type} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun p : (I → A) × A => Function.update p.1 i p.2)
      ((Measure.pi fun _ : I => μ).prod μ) (Measure.pi fun _ : I => μ) := by
  let f := fun p : (I → A) × A => Function.update p.1 i p.2
  have hf : Measurable f := by
    apply measurable_pi_lambda; intro j
    by_cases h : j = i
    · simp [f,h]; exact measurable_snd
    · simp [f,h]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hf,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t := Function.update s i Set.univ
  have he : f ⁻¹' Set.univ.pi s = (Set.univ.pi t) ×ˢ s i := by
    ext p
    change (∀ j ∈ Set.univ, Function.update p.1 i p.2 j ∈ s j) ↔ (∀ j ∈ Set.univ,p.1 j ∈ t j) ∧ p.2 ∈ s i
    constructor
    · intro h
      refine ⟨?_,by simpa using h i (Set.mem_univ _)⟩
      intro j _
      by_cases hj : j = i
      · simp [t,hj]
      · simpa [t,hj] using h j (Set.mem_univ _)
    · rintro ⟨h,h'⟩ j _
      by_cases hj : j = i
      · subst j; simpa using h'
      · simpa [t,hj] using h j (Set.mem_univ _)
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), he,Measure.prod_prod,Measure.pi_pi]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => μ (t j)) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => μ (s j)) (Finset.mem_univ i)]
  have hh : μ (t i) = 1 := by simp [t]
  rw [hh,mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [t,(Finset.mem_erase.mp hj).1]

private theorem cond_mass {Ω X A : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure X} {ρ : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω × X → A} (hf : MeasurePreserving f (μ.prod ν) ρ) {E : Set A} (he : MeasurableSet E) :
    Integrable (fun ω => ν.real {x | f (ω,x) ∈ E}) μ ∧
      ρ.real E = ∫ ω, ν.real {x | f (ω,x) ∈ E} ∂μ := by
  let D := f ⁻¹' E
  have hd : MeasurableSet D := hf.measurable he
  have hi := (integrable_const (μ := μ.prod ν) (1:ℝ)).indicator hd
  have hx : (fun ω => ∫ x, D.indicator (fun _ => (1:ℝ)) (ω,x) ∂ν) =
      (fun ω => ν.real {x | f (ω,x) ∈ E}) := by
    funext ω
    exact integral_indicator_one (μ := ν) (measurable_prodMk_left hd)
  refine ⟨hx ▸ hi.integral_prod_left,?_⟩
  rw [← hx, ← integral_prod _ hi, integral_indicator_const _ hd,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal (hf.measure_preimage he.nullMeasurableSet).symm

private theorem conditional_bound {Ω X A : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure X} {ρ : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω × X → A} (hf : MeasurePreserving f (μ.prod ν) ρ) {E G : Set A} (he : MeasurableSet E)
    (hg : MeasurableSet G) {p c : ℝ} (hp : p ∈ Set.Icc (0:ℝ) 1) (hc : 0 ≤ c)
    (h : ∀ᵐ ω ∂μ, ν.real {x | f (ω,x) ∈ E} ≤ c * (ν.real {x | f (ω,x) ∈ G}) ^ p) :
    ρ.real E ≤ c * (ρ.real G)^p := by
  obtain ⟨hi,hi'⟩ := cond_mass hf he
  obtain ⟨hj,hj'⟩ := cond_mass hf hg
  let g := fun ω => ν.real {x | f (ω,x) ∈ G}
  have hm : Integrable (fun ω => g ω ^ p) μ := by
    apply (integrable_const (1 : ℝ)).mono'
    · exact (Real.continuous_rpow_const hp.1).comp_aestronglyMeasurable hj.aestronglyMeasurable
    · apply Filter.Eventually.of_forall
      intro ω
      rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg measureReal_nonneg _)]
      exact Real.rpow_le_one measureReal_nonneg measureReal_le_one hp.1
  rw [hi',hj']
  apply (integral_mono_ae hi (hm.const_mul c) h).trans
  rw [integral_const_mul]
  apply mul_le_mul_of_nonneg_left _ hc
  exact (Real.concaveOn_rpow hp.1 hp.2).le_map_integral
    (Real.continuous_rpow_const hp.1).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun _ => measureReal_nonneg) hj hm

private theorem nonneg_val {m : ℕ} {v : Finset (Fin m) → ℝ} (hv : IsValuation v) (B : Finset (Fin m)) :
    0 ≤ v B := by
  have h := hv.2 ∅ B (Finset.empty_subset _)
  rwa [hv.1] at h

private theorem change_mono {n m : ℕ} (ord : LinearOrder (Alloc n m)) (i : Fin n) (u z : Profile n m)
    (he : ∀ j, j ≠ i → u j = z j) (hle : ∀ B, u i B ≤ z i B) (a : Fin n → Finset (Fin m) → ℝ)
    (ha : ∀ B, 0 ≤ a i B) (hne : selected ord a u ≠ selected ord a z) :
    u i ((selected ord a z).1 i) < z i ((selected ord a z).1 i) := by
  by_contra! h
  let S := selected ord a u
  let T := selected ord a z
  have hst : discountedWelfare a u S ≤ discountedWelfare a z S := by
    rw [disc_split a u S i,disc_split a z S i,disc_rest a i he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hle _) (ha _)) _
  have ht : discountedWelfare a z T ≤ discountedWelfare a u T := by
    rw [disc_split a u T i,disc_split a z T i,disc_rest a i he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left h (ha _)) _
  have h₁ := (sel_opt ord a z).1 S
  have h₂ := (sel_opt ord a u).1 T
  letI := ord
  apply hne
  exact le_antisymm ((sel_opt ord a u).2 T (fun X => ((sel_opt ord a u).1 X).trans (hst.trans (h₁.trans ht))))
    ((sel_opt ord a z).2 S (fun X => ((sel_opt ord a z).1 X).trans (ht.trans (h₂.trans hst))))

private noncomputable def redo {n m : ℕ} (i : Fin n) (B : Finset (Fin m))
    (U : Fin n → Finset (Fin m) → ℝ) (W : Finset (Fin m) → ℝ) (x : ℝ) :=
  Function.update U i (Function.update W B x)

private theorem redo_law {n m : ℕ} (i : Fin n) (B : Finset (Fin m)) :
    MeasurePreserving (fun p => redo i B p.1.1 p.1.2 p.2)
      (((discountMeasure n m).prod (Measure.pi fun _ : Finset (Fin m) => unitLaw)).prod unitLaw)
      (discountMeasure n m) := by
  let ν := Measure.pi fun _ : Finset (Fin m) => unitLaw
  exact (resample ν i).comp (((MeasurePreserving.id (discountMeasure n m)).prod
    (resample unitLaw B)).comp (measurePreserving_prodAssoc (discountMeasure n m) ν unitLaw))

private theorem redo_nonneg {n m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (i : Fin n) (B : Finset (Fin m))
    (U : Fin n → Finset (Fin m) → ℝ) (W : Finset (Fin m) → ℝ) (hW : ∀ C, W C ∈ Set.Icc (0:ℝ) 1)
    {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (C : Finset (Fin m)) : 0 ≤ discount ϵ (redo i B U W x) i C := by
  by_cases hc : C = ∅
  · simp [discount,hc]
  have h : (redo i B U W x) i C ∈ Set.Icc (0:ℝ) 1 := by
    by_cases he : C = B
    · simpa [redo,he] using hx
    · simpa [redo,he] using hW C
  rw [discount,if_neg hc]
  exact (sub_pos.mpr h1).le.trans (ra_mem (m := m) h0 h).1

private theorem win_compare {n m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1)
    (ord : LinearOrder (Alloc n m)) (i : Fin n) (u z : Profile n m) (he : ∀ j, j ≠ i → u j = z j)
    (hle : ∀ B, u i B ≤ z i B) (B : Finset (Fin m)) (hB : B ≠ ∅) (hu : 0 < u i B)
    (U : Fin n → Finset (Fin m) → ℝ) (W : Finset (Fin m) → ℝ) (hW : ∀ C, W C ∈ Set.Icc (0:ℝ) 1) :
    ∃ b : ℝ, ∀ x ∈ Set.Icc (0:ℝ) 1,
      let a := discount ϵ (redo i B U W x)
      (b < ra m ϵ x → (selected ord a z).1 i = B) ∧
      ((selected ord a z).1 i = B → (selected ord a u).1 i ≠ B →
        b ≤ ra m ϵ x ∧ ra m ϵ x ≤ z i B / u i B * b) := by
  classical
  let a := fun x => discount ϵ (redo i B U W x)
  let f := othersDiscounted (a 0) z i
  let g := discountedWelfare (a 0) z
  let F := Finset.univ.filter (fun T : Alloc n m => T.1 i = B)
  let G := Finset.univ.filter (fun T : Alloc n m => T.1 i ≠ B)
  have hF : F.Nonempty := ⟨Alloc.single i B, Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
    change (if i = i then B else ∅) = B; simp⟩⟩
  have hG : G.Nonempty := ⟨Alloc.empty n m,Finset.mem_filter.mpr ⟨Finset.mem_univ _,Ne.symm hB⟩⟩
  obtain ⟨P,hP,hp⟩ := Finset.exists_max_image F f hF
  obtain ⟨Q,hQ,hq⟩ := Finset.exists_max_image G g hG
  have hpB := (Finset.mem_filter.mp hP).2
  have hqB := (Finset.mem_filter.mp hQ).2
  have hz : 0 < z i B := hu.trans_le (hle B)
  refine ⟨(g Q - f P) / z i B, ?_⟩
  intro x hx
  let T := selected ord (a x) z
  let S := selected ord (a x) u
  have hrest : ∀ R, othersDiscounted (a x) z i R = f R := by
    intro R
    apply Finset.sum_congr rfl
    intro j hj
    simp only [a,discount,redo,Function.update_of_ne (Finset.mem_erase.mp hj).1]
  have hBz : ∀ R : Alloc n m, R.1 i = B → discountedWelfare (a x) z R = f R + ra m ϵ x * z i B := by
    intro R hR
    rw [disc_split _ _ _ i,hrest,hR]
    simp [a,discount,hB,redo,ra]
  have hNz : ∀ R : Alloc n m, R.1 i ≠ B → discountedWelfare (a x) z R = g R := by
    intro R hR
    unfold g
    rw [disc_split _ _ _ i,hrest,disc_split (a 0) _ _ i]
    unfold f
    simp only [a,discount,redo,Function.update_self,Function.update_of_ne hR]
  have hTu : discountedWelfare (a x) u P = f P + ra m ϵ x * u i B := by
    rw [disc_split _ _ _ i,disc_rest _ i he,hrest,hpB]
    simp [a,discount,hB,redo,ra]
  have hSz : discountedWelfare (a x) u S ≤ discountedWelfare (a x) z S := by
    rw [disc_split _ u _ i,disc_split _ z _ i,disc_rest _ i he]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (hle _) (redo_nonneg h0 h1 i B U W hW hx _)) _
  have hs := (sel_opt ord (a x) u).1 P
  have ht := (sel_opt ord (a x) z).1 Q
  have ht' := (sel_opt ord (a x) z).1 P
  change discountedWelfare (a x) u P ≤ discountedWelfare (a x) u S at hs
  change discountedWelfare (a x) z Q ≤ discountedWelfare (a x) z T at ht
  change discountedWelfare (a x) z P ≤ discountedWelfare (a x) z T at ht'
  rw [hNz Q hqB] at ht
  rw [hBz P hpB] at ht'
  constructor
  · intro hb
    by_contra hn
    rw [hNz T hn] at ht'
    have h := hq T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    rw [div_lt_iff₀ hz] at hb
    linarith
  · intro hT hS
    rw [hBz T hT] at ht
    rw [hTu] at hs
    rw [hNz S hS] at hSz
    have hf := hp T (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hT⟩)
    have hg := hq S (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS⟩)
    constructor
    · exact (div_le_iff₀ hz).mpr (by linarith)
    · rw [show z i B / u i B * ((g Q-f P) / z i B) = (g Q-f P) / u i B by field_simp]
      exact (le_div_iff₀ hu).mpr (by linarith)

private theorem win_bound {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ}
    (h0 : 0 < ϵ) (h1 : ϵ < 1) (i : Fin n) (u z : Profile n m) (he : ∀ j, j ≠ i → u j = z j)
    (hle : ∀ B, u i B ≤ z i B) (B : Finset (Fin m)) (hB : B ≠ ∅) (hu : 0 < u i B) :
    (discountMeasure n m).real {U | (selected ord (discount ϵ U) z).1 i = B ∧ (selected ord (discount ϵ U) u).1 i ≠ B} ≤
    (m : ℝ) / ϵ * Real.log (z i B / u i B) *
      ((discountMeasure n m).real {U | (selected ord (discount ϵ U) z).1 i = B}) ^ (1-1/(m : ℝ)) := by
  have hη : 0 ≤ Real.log (z i B / u i B) := Real.log_nonneg ((one_le_div hu).mpr (hle B))
  have hpos : 0 ≤ 1-1/(m : ℝ) := sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast hm : 0 < (m : ℝ))).mpr (by exact_mod_cast hm))
  have hset : ∀ w : Profile n m, MeasurableSet {U | (selected ord (discount ϵ U) w).1 i = B} :=
    fun w => measurable_selected ord ϵ w (Set.toFinite {T : Alloc n m | T.1 i = B}).measurableSet
  apply conditional_bound (redo_law i B) ((hset z).inter (hset u).compl) (hset z)
    ⟨hpos, sub_le_self _ (by positivity)⟩ (by positivity)
  have hw : ∀ᵐ W ∂(Measure.pi fun _ : Finset (Fin m) => unitLaw), ∀ C, W C ∈ Set.Icc (0:ℝ) 1 := by
    apply ae_all_iff.mpr; intro C
    exact (measurePreserving_eval (fun _ => unitLaw) C).quasiMeasurePreserving.ae unit_ae
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae hw] with p hp
  obtain ⟨b,hb⟩ := win_compare h0 h1 ord i u z he hle B hB hu p.1 p.2 hp
  apply le_trans _ ((ra_window hm h0 b _ hη).trans _)
  · apply real_mono_ae
    filter_upwards [unit_ae] with x hx
    intro h
    rw [Real.exp_log (div_pos (hu.trans_le (hle B)) hu)]
    exact (hb x hx).2 h.1 h.2
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Real.rpow_le_rpow measureReal_nonneg _ hpos
    apply real_mono_ae
    filter_upwards [unit_ae] with x hx
    exact (hb x hx).1

private theorem claim_4_10 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) (i : Fin n) (v : Profile n m) (𝓑 : Finset (Finset (Fin m))) (u z : Profile n m)
    (hu : InPattern v i 𝓑 u) (hz : InPattern v i 𝓑 z) (hle : ∀ B, u i B ≤ z i B) :
    (discountMeasure n m).real
        {U | selectedIndex ord i 𝓑 (discount ϵ U) u ≠ selectedIndex ord i 𝓑 (discount ϵ U) z} ≤
      (m : ℝ) / ϵ * ∑ B ∈ 𝓑, Real.log (z i B / u i B) *
        ((discountMeasure n m).real {U | selectedIndex ord i 𝓑 (discount ϵ U) z = some B}) ^
          (1 - 1 / (m : ℝ)) := by
  let E := fun B => {U | (selected ord (discount ϵ U) z).1 i = B ∧ (selected ord (discount ϵ U) u).1 i ≠ B}
  have he : ∀ j, j ≠ i → u j = z j := fun j hj => (hu.2.1 j hj).trans (hz.2.1 j hj).symm
  rw [Finset.mul_sum]
  apply le_trans _ ((measureReal_biUnion_finset_le (μ := discountMeasure n m) 𝓑 E).trans _)
  · apply real_mono_ae
    filter_upwards [disc_support n m] with U hU
    intro hn
    let a := discount ϵ U
    have hneq : selected ord a u ≠ selected ord a z := fun h => hn (congrArg (allocIndex i 𝓑) h)
    have ha := fun C => (sub_pos.mpr h1).le.trans (disc_bound h0 U hU i C).1
    let B := (selected ord a z).1 i
    have hB : B ∈ 𝓑 := (hz.2.2 B).mp ((nonneg_val (hu.1 i) B).trans_lt
      (change_mono ord i u z he hle a ha hneq))
    refine Set.mem_iUnion.mpr ⟨B,Set.mem_iUnion.mpr ⟨hB,rfl,?_⟩⟩
    intro h
    apply hn
    unfold selectedIndex allocIndex
    rw [h]
  · apply Finset.sum_le_sum
    intro B hB
    have hp := (hu.2.2 B).mpr hB
    have hne : B ≠ ∅ := by
      intro h
      rw [h,(hu.1 i).1] at hp
      exact lt_irrefl _ hp
    rw [← mul_assoc]
    apply (win_bound hm ord h0 h1 i u z he hle B hne hp).trans
    apply mul_le_mul_of_nonneg_left
    · apply Real.rpow_le_rpow measureReal_nonneg
      · refine measureReal_mono ?_
        intro U h
        change (selected ord (discount ϵ U) z).1 i = B at h
        simp [selectedIndex,allocIndex,h,hB]
      · exact sub_nonneg.mpr ((div_le_one (by exact_mod_cast hm : 0 < (m : ℝ))).mpr (by exact_mod_cast hm))
    · exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hp).mpr (hle B)))

private theorem concave_sum {A : Type} (s : Finset A) (p : A → ℝ) (hp : ∀ a, 0 ≤ p a)
    (hs : ∑ a ∈ s, p a ≤ 1) {m : ℕ} (hm : 1 ≤ m) :
    ∑ a ∈ s, (p a) ^ (1-1/(m : ℝ)) ≤ (s.card : ℝ) ^ (1/(m : ℝ)) := by
  by_cases hz : s = ∅
  · rw [hz, Finset.sum_empty]; positivity
  have hr : 0 < (s.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hz)
  let r := (s.card : ℝ)
  let d := 1-1/(m : ℝ)
  have h0 : 0 ≤ d := sub_nonneg.mpr
    ((div_le_one (by exact_mod_cast hm : 0 < (m : ℝ))).mpr (by exact_mod_cast hm))
  have h1 : d ≤ 1 := sub_le_self _ (by positivity)
  have hrr : 0 < r := hr
  have ht : ∑ _a ∈ s, r⁻¹ = (1 : ℝ) := by
    rw [Finset.sum_const,nsmul_eq_mul]; exact mul_inv_cancel₀ hrr.ne'
  have hc := (Real.concaveOn_rpow h0 h1).le_map_sum (p := p) (fun _ _ => (inv_pos.mpr hrr).le) ht
    (fun a _ => hp a)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hc
  have hle := hc.trans (Real.rpow_le_rpow (mul_nonneg (inv_pos.mpr hrr).le
    (Finset.sum_nonneg (fun a _ => hp a))) (show r⁻¹ * ∑ a ∈ s, p a ≤ r⁻¹ by
      simpa using mul_le_mul_of_nonneg_left hs (inv_pos.mpr hrr).le) h0)
  apply le_of_mul_le_mul_left _ (inv_pos.mpr hrr)
  apply le_trans hle
  rw [Real.inv_rpow hrr.le,← Real.rpow_neg hrr.le,show -d = 1/(m:ℝ) - 1 by unfold d;ring,
    Real.rpow_sub hrr,Real.rpow_one, div_eq_mul_inv, mul_comm]

private theorem pattern_of_finite {n m : ℕ} (i : Fin n) (v w : Profile n m) (hv : IsProfile v)
    (hw : IsProfile w) (hδ : deltaI v w i ≠ ⊤) (B : Finset (Fin m)) :
    (0 < v i B ↔ 0 < w i B) ∧ (0 < v i B → |Real.log (v i B / w i B)| ≤ (deltaI v w i).toReal) := by
  by_cases hb : B = ∅
  · rw [hb,(hv i).1,(hw i).1]; simp
  have hd : ld (v i B) (w i B) ≤ deltaI v w i := le_iSup_of_le B (le_iSup_of_le hb le_rfl)
  have hf := ne_top_of_le_ne_top hδ hd
  by_cases h : v i B = 0 ∧ w i B = 0
  · simp [h.1,h.2]
  have hp : 0 < v i B ∧ 0 < w i B := by
    by_contra hn
    simp [ld,h,hn] at hf
  rw [ld,if_neg h,if_pos hp] at hd
  exact ⟨iff_of_true hp.1 hp.2,fun _ => by
    have he := ENNReal.toReal_mono hδ hd
    rwa [ENNReal.toReal_ofReal (abs_nonneg _)] at he⟩

private theorem idx_sum {n m : ℕ} (ord : LinearOrder (Alloc n m)) (i : Fin n) (v : Profile n m)
    (𝓑 : Finset (Finset (Fin m))) (ϵ : ℝ) :
    (∑ B ∈ 𝓑, (discountMeasure n m).real {U | selectedIndex ord i 𝓑 (discount ϵ U) v = some B}) ≤ 1 := by
  let E := fun B => {U | selectedIndex ord i 𝓑 (discount ϵ U) v = some B}
  have hm : ∀ B ∈ 𝓑, MeasurableSet (E B) := fun B _ => measurable_selected ord ϵ v
    (Set.toFinite {T : Alloc n m | allocIndex i 𝓑 T = some B}).measurableSet
  have hd : Set.PairwiseDisjoint (𝓑 : Set _) E := by
    intro B _ C _ hne
    apply Set.disjoint_left.mpr
    intro U hB hC
    exact hne (Option.some.inj (Eq.trans (Eq.symm hB) hC))
  rw [← measureReal_biUnion_finset hd hm]
  exact measureReal_le_one

private theorem lemma_4_8 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) (i : Fin n) (v w : Profile n m) (hv : IsProfile v) (hw : IsProfile w)
    (hsame : ∀ h, h ≠ i → v h = w h) (hδ : deltaI v w i ≠ ⊤) :
    (discountMeasure n m).real
        {U | selectedIndex ord i (positiveBundles (v i)) (discount ϵ U) v ≠
          selectedIndex ord i (positiveBundles (v i)) (discount ϵ U) w} ≤
      (m : ℝ) * ((positiveBundles (v i)).card : ℝ) ^ (1 / (m : ℝ)) / ϵ * (deltaI v w i).toReal := by
  let D := positiveBundles (v i)
  let z : Profile n m := fun j B => max (v j B) (w j B)
  have hpat : ∀ B, 0 < v i B ↔ B ∈ D := fun B => by simp [D,positiveBundles]
  have hp := pattern_of_finite i v w hv hw hδ
  have hu : InPattern v i D v := ⟨hv,fun _ _ => rfl,hpat⟩
  have hw' : InPattern v i D w := ⟨hw,fun j hj => (hsame j hj).symm,fun B => (hp B).1.symm.trans (hpat B)⟩
  have hz : InPattern v i D z := by
    refine ⟨?_,?_,?_⟩
    · intro j
      refine ⟨?_,?_⟩
      · change max (v j ∅) (w j ∅) = 0
        rw [(hv j).1,(hw j).1,max_self]
      · exact fun A B h => max_le_max ((hv j).2 A B h) ((hw j).2 A B h)
    · intro j hj; funext B; simp [z,hsame j hj]
    · intro B; rw [← hpat]; simp only [z,lt_max_iff, ← (hp B).1,or_self]
  let J := fun (t : Profile n m) U => selectedIndex ord i D (discount ϵ U) t
  let μ := discountMeasure n m
  let p := fun B => μ.real {U | J z U = some B}
  let d := (deltaI v w i).toReal
  let e := 1-1/(m:ℝ)
  have hlog : ∀ B ∈ D, Real.log (z i B / v i B) + Real.log (z i B / w i B) ≤ d := by
    intro B hB
    have hvB := (hpat B).mpr hB
    have hwB := (hp B).1.mp hvB
    have h := (hp B).2 hvB
    unfold z d
    rcases le_total (v i B) (w i B) with h'|h'
    · rw [max_eq_right h',div_self hwB.ne',Real.log_one,add_zero,Real.log_div hwB.ne' hvB.ne']
      rw [Real.log_div hvB.ne' hwB.ne'] at h
      exact (by linarith [neg_le_abs (Real.log (v i B) - Real.log (w i B))])
    · rw [max_eq_left h',div_self hvB.ne',Real.log_one,zero_add]
      exact (le_abs_self _).trans h
  have hmass : (∑ B ∈ D, p B ^ e) ≤ (D.card : ℝ) ^ (1 / (m : ℝ)) :=
    concave_sum D p (fun _ => measureReal_nonneg) (idx_sum ord i z D ϵ) hm
  have hsub : {U | J v U ≠ J w U} ⊆ {U | J v U ≠ J z U} ∪ {U | J w U ≠ J z U} := by
    intro U hU
    by_cases he : J v U = J z U
    · exact Or.inr (fun h => hU (he.trans h.symm))
    · exact Or.inl he
  apply le_trans ((measureReal_mono (μ := μ) hsub).trans (measureReal_union_le _ _))
  apply le_trans (add_le_add (claim_4_10 hm ord h0 h1 i v D v z hu hz (fun B => le_max_left _ _))
    (claim_4_10 hm ord h0 h1 i v D w z hw' hz (fun B => le_max_right _ _)))
  rw [← mul_add,← Finset.sum_add_distrib]
  have hs : ∑ B ∈ D, (Real.log (z i B / v i B) * (p B)^e + Real.log (z i B / w i B) * (p B)^e) ≤
      d * (D.card : ℝ) ^ (1 / (m : ℝ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left hmass ENNReal.toReal_nonneg)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro B hB
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (hlog B hB) (Real.rpow_nonneg measureReal_nonneg _)
  apply le_trans (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ (m:ℝ)/ϵ))
  unfold d D
  exact le_of_eq (by ring)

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

private theorem costs_ne {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    Set.Nonempty {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
  · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
  · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]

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

private theorem claim_4_6 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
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

private theorem emd_triangle {n m : ℕ} {p q r : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) :
    emd p r ≤ emd p q + emd q r := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (costs_ne hp hq)
  rintro _ ⟨γ,hγ,rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (costs_ne hq hr)
  rintro _ ⟨δ,hδ,rfl⟩
  rw [sub_le_iff_le_add]
  let g := fun S U T => γ (S,U) * δ (U,T) / q U
  have gn : ∀ S U T, 0 ≤ g S U T := fun S U T => div_nonneg (mul_nonneg (hγ.1 _) (hδ.1 _)) (hq.1 _)
  have grow : ∀ S U, ∑ T, g S U T = γ (S,U) := by
    intro S U
    simp only [g, ← Finset.sum_div, ← Finset.mul_sum, hδ.2.1]
    by_cases h : q U = 0
    · have hb := Finset.single_le_sum (f := fun S => γ (S,U)) (fun _ _ => hγ.1 _) (Finset.mem_univ S)
      rw [hγ.2.2,h] at hb
      simp [h,le_antisymm hb (hγ.1 _)]
    · exact mul_div_cancel_right₀ _ h
  have gcol : ∀ U T, ∑ S, g S U T = δ (U,T) := by
    intro U T
    simp only [g, ← Finset.sum_div, ← Finset.sum_mul, hγ.2.2]
    by_cases h : q U = 0
    · have hb := Finset.single_le_sum (f := fun T => δ (U,T)) (fun _ _ => hδ.1 _) (Finset.mem_univ T)
      rw [hδ.2.1,h] at hb
      simp [h,le_antisymm hb (hδ.1 _)]
    · rw [mul_comm, mul_div_cancel_right₀ _ h]
  let η := fun x : Alloc n m × Alloc n m => ∑ U, g x.1 U x.2
  have he : IsCoupling p r η := by
    refine ⟨fun _ => Finset.sum_nonneg (fun _ _ => gn _ _ _), ?_, ?_⟩
    · intro S
      change ∑ T, ∑ U, g S U T = _
      rw [Finset.sum_comm]
      simp only [grow, hγ.2.1]
    · intro T
      change ∑ S, ∑ U, g S U T = _
      rw [Finset.sum_comm]
      simp only [gcol, hδ.2.2]
  apply le_trans (csInf_le (costs_nonneg p r) ⟨η,he,rfl⟩)
  have ht : ∀ S U T : Alloc n m, l1Dist S T ≤ l1Dist S U + l1Dist U T := by
    intro S U T
    simp only [l1Dist, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  calc
    _ ≤ ∑ S, ∑ T, ∑ U, g S U T * (l1Dist U T + l1Dist S U) := by
      rw [couplingCost,Fintype.sum_prod_type]
      simp only [η, Finset.sum_mul]
      apply Finset.sum_le_sum; intro S _
      apply Finset.sum_le_sum; intro T _
      apply Finset.sum_le_sum; intro U _
      rw [add_comm]
      exact mul_le_mul_of_nonneg_left (ht _ _ _) (gn _ _ _)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, couplingCost, Fintype.sum_prod_type]
      congr 1
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext T; rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, gcol]
        rw [Finset.sum_comm]
      · conv_lhs => arg 2; ext S; rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, grow]

private theorem emd_diag {n m : ℕ} {p : Alloc n m → ℝ} (hp : IsLaw p) : emd p p ≤ 0 := by
  let γ := fun x : Alloc n m × Alloc n m => if x.1 = x.2 then p x.1 else 0
  have hγ : IsCoupling p p γ := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · unfold γ; split; exact hp.1 _; exact le_rfl
    · intro S; simp [γ]
    · intro T; simp [γ]
  apply csInf_le (costs_nonneg p p)
  exact ⟨γ,hγ,by simp [couplingCost,Fintype.sum_prod_type,γ,ite_mul,l1Dist]⟩

private theorem lemma_2_8_part_3 {n m : ℕ} (P : Profile n m → Alloc n m → ℝ)
    (hP : ∀ v, IsProfile v → IsLaw (P v)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (i : Fin n) (v w : Profile n m), IsProfile v → IsProfile w → (∀ h, h ≠ i → v h = w h) →
      deltaI v w i ≠ ⊤ → emd (P v) (P w) ≤ K * (deltaI v w i).toReal) :
    IsLipschitz P K := by
  intro v w hv hw hfin
  have hδ : ∀ i, deltaI v w i ≠ ⊤ := fun i => ne_top_of_le_ne_top hfin
    (Finset.single_le_sum (f := deltaI v w) (fun _ _ => bot_le) (Finset.mem_univ i))
  let u := fun (A : Finset (Fin n)) (i : Fin n) => if i ∈ A then w i else v i
  have hu : ∀ A, IsProfile (u A) := by
    intro A i
    unfold u
    split
    · exact hw i
    · exact hv i
  have step : ∀ A, emd (P v) (P (u A)) ≤ K * ∑ i ∈ A, (deltaI v w i).toReal := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa [u] using emd_diag (hP _ hv)
    | @insert i A hi ih =>
      have he : deltaI (u A) (u (insert i A)) i = deltaI v w i := by simp [deltaI,u,hi]
      have hd := h i _ _ (hu A) (hu (insert i A)) (fun j hj => by simp [u,hj]) (by rw [he]; exact hδ i)
      rw [he] at hd
      rw [Finset.sum_insert hi, add_comm, mul_add]
      exact (emd_triangle (hP _ hv) (hP _ (hu A)) (hP _ (hu (insert i A)))).trans (add_le_add ih hd)
  rw [profileDist, ENNReal.toReal_sum (fun i _ => hδ i)]
  simpa [u] using step Finset.univ

private theorem law_integral {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v))
    (f : Alloc n m → ℝ) : (∫ ω, f (M.alloc v ω) ∂μ) = ∑ T, M.law μ v T * f T := by
  rw [← integral_map hv.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hv (measurableSet_singleton _)]
  rfl

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

private theorem law_valid {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v)) :
    IsLaw (M.law μ v) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  simpa using (law_integral μ M hv (fun _ => 1)).symm

private theorem selected_equal {n m : ℕ} (ord : LinearOrder (Alloc n m)) (a : Fin n → Finset (Fin m) → ℝ)
    (i : Fin n) (v w : Profile n m) (hv : IsProfile v) (hw : IsProfile w)
    (he : ∀ j, j ≠ i → v j = w j) (hδ : deltaI v w i ≠ ⊤)
    (h : selectedIndex ord i (positiveBundles (v i)) a v = selectedIndex ord i (positiveBundles (v i)) a w) :
    selected ord a v = selected ord a w := by
  let S := selected ord a v
  let T := selected ord a w
  have hz : ∀ B, B ∉ positiveBundles (v i) → v i B = 0 ∧ w i B = 0 := by
    intro B hB
    have hn : ¬0 < v i B := fun h' => hB (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h'⟩)
    exact ⟨le_antisymm (not_lt.mp hn) (nonneg_val (hv i) _),
      le_antisymm (not_lt.mp (fun h' => hn ((pattern_of_finite i v w hv hw hδ B).1.mpr h'))) (nonneg_val (hw i) _)⟩
  have hval : a i (S.1 i)*v i (S.1 i) - a i (S.1 i)*w i (S.1 i) =
      a i (T.1 i)*v i (T.1 i) - a i (T.1 i)*w i (T.1 i) := by
    change allocIndex i _ S = allocIndex i _ T at h
    unfold allocIndex at h
    by_cases hS : S.1 i ∈ positiveBundles (v i) <;> by_cases hT : T.1 i ∈ positiveBundles (v i) <;>
      simp only [hS,hT,if_true,if_false] at h
    · rw [Option.some.inj h]
    · contradiction
    · contradiction
    · simp [(hz _ hS).1,(hz _ hS).2,(hz _ hT).1,(hz _ hT).2]
  have hd : discountedWelfare a v S - discountedWelfare a w S = discountedWelfare a v T - discountedWelfare a w T := by
    rw [disc_split _ v S i,disc_split _ w S i,disc_split _ v T i,disc_split _ w T i,disc_rest _ i he]
    linarith
  have hv' : discountedWelfare a v T ≤ discountedWelfare a v S := (sel_opt ord a v).1 _
  have hw' : discountedWelfare a w S ≤ discountedWelfare a w T := (sel_opt ord a w).1 _
  letI := ord
  apply le_antisymm
  · apply (sel_opt ord a v).2
    intro X
    exact ((sel_opt ord a v).1 X).trans (show discountedWelfare a v S ≤ discountedWelfare a v T by linarith)
  · apply (sel_opt ord a w).2
    intro X
    exact ((sel_opt ord a w).1 X).trans (show discountedWelfare a w T ≤ discountedWelfare a w S by linarith)

private theorem lemma_4_5 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
    (h1 : ϵ < 1) :
    (randomDiscount ord ϵ).Measurable ∧
    IsLipschitz ((randomDiscount ord ϵ).law (discountSeedMeasure n m))
      (2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m - 1) ^ (1 / (m : ℝ)) / ϵ) ∧
    2 * (m : ℝ) ^ 2 * ((2 : ℝ) ^ m - 1) ^ (1 / (m : ℝ)) / ϵ < 4 * (m : ℝ) ^ 2 / ϵ := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have h1m : 0 < 1 / (m : ℝ) := by positivity
  have hp : 0 ≤ (2 : ℝ)^m-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  refine ⟨measurable_disc_alloc _ _, ?_, ?_⟩
  · have law : ∀ v, IsProfile v → IsLaw ((randomDiscount ord ϵ).law (discountSeedMeasure n m) v) :=
      fun v hv => law_valid _ _ (measurable_disc_alloc ord ϵ v hv)
    apply lemma_2_8_part_3 _ law _ (by positivity)
    intro i v w hv hw he hδ
    let D := positiveBundles (v i)
    have hs : D ⊆ (Finset.univ.erase (∅ : Finset (Fin m))) := by
      intro B hB
      refine Finset.mem_erase.mpr ⟨?_,Finset.mem_univ _⟩
      intro heq
      have h := (Finset.mem_filter.mp hB).2
      rw [heq,(hv i).1] at h
      exact lt_irrefl _ h
    have hcard : (D.card : ℝ) ≤ (2 : ℝ)^m - 1 := by
      have hb := Finset.card_le_card hs
      rw [Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Fintype.card_finset,Fintype.card_fin] at hb
      have hc : D.card + 1 ≤ 2^m := by have := one_le_pow₀ (by decide : 1 ≤ (2:ℕ)) (n := m); omega
      rw [le_sub_iff_add_le]
      exact_mod_cast hc
    have hcap := Real.rpow_le_rpow (Nat.cast_nonneg _) hcard h1m.le
    apply (claim_4_6 hm ord h0 h1 v w hv hw).trans
    have hs' : {U | selected ord (discount ϵ U) v ≠ selected ord (discount ϵ U) w} ⊆
        {U | selectedIndex ord i D (discount ϵ U) v ≠ selectedIndex ord i D (discount ϵ U) w} := by
      intro U hn h
      exact hn (selected_equal ord _ i v w hv hw he hδ h)
    apply le_trans (mul_le_mul_of_nonneg_left ((measureReal_mono hs').trans
      (lemma_4_8 hm ord h0 h1 i v w hv hw he hδ)) (by positivity))
    calc
      _ = 2 * (m : ℝ)^2 * (D.card : ℝ)^(1/(m:ℝ)) / ϵ * (deltaI v w i).toReal := by unfold D; ring
      _ ≤ _ := by gcongr
  · have hroot : ((2 : ℝ)^m-1) ^ (1/(m:ℝ)) < 2 := by
      have he : ((2 : ℝ)^m)^(1/(m:ℝ)) = (2 : ℝ) := by
        rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),mul_one_div_cancel hm'.ne',Real.rpow_one]
      exact (Real.rpow_lt_rpow hp (by linarith : (2:ℝ)^m-1 < (2:ℝ)^m) h1m).trans_eq he
    apply (div_lt_div_iff_of_pos_right h0).mpr
    nlinarith [mul_lt_mul_of_pos_left hroot (show 0 < (m : ℝ)^2 by positivity)]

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

private theorem lemma_4_3 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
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

private theorem conditional_welfare {n m : ℕ} (ord : LinearOrder (Alloc n m)) {ϵ : ℝ}
    (h0 : 0 < ϵ) (h1 : ϵ < 1) (v : Profile n m) (hv : IsProfile v) (U : Fin n → Finset (Fin m) → ℝ)
    (hU : ∀ j B, U j B ∈ Set.Icc (0 : ℝ) 1) :
    (1 - ϵ) * opt v ≤ ∫ C, welfare v (((randomDiscount ord ϵ).alloc v (U,C)).1)
      ∂(Measure.pi fun _ : Fin n => unitLaw) := by
  let a := discount ϵ U
  let T := selected ord a v
  let μ := Measure.pi fun _ : Fin n => unitLaw
  let f := fun i (C : Fin n → ℝ) => if C i < a i (T.1 i) then v i (T.1 i) else 0
  have hf : ∀ i, Integrable (f i) μ := by
    intro i
    have h : MeasurableSet {C : Fin n → ℝ | C i < a i (T.1 i)} :=
      measurableSet_lt (measurable_pi_apply i) measurable_const
    exact (integrable_const _).indicator h
  have he : ∀ C, welfare v (((randomDiscount ord ϵ).alloc v (U,C)).1) = ∑ i, f i C := by
    intro C
    apply Finset.sum_congr rfl
    intro i _
    simp only [randomDiscount,Alloc.restrict,deliveredSet,Finset.mem_filter,Finset.mem_univ,true_and,
      apply_ite (v i),show v i ∅ = 0 from (hv i).1]
    rfl
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  have hc : ∀ i, ∫ C, f i C ∂μ = a i (T.1 i)*v i (T.1 i) := by
    intro i
    have h := disc_bound h0 U hU i (T.1 i)
    exact coin_value i ⟨(sub_pos.mpr h1).le.trans h.1,h.2⟩ _
  simp_rw [hc]
  obtain ⟨S,_,hs⟩ := Finset.exists_max_image Finset.univ (fun S : Alloc n m => welfare v S.1) Finset.univ_nonempty
  have ho : opt v ≤ welfare v S.1 := by apply Finset.sup'_le; exact hs
  apply le_trans (mul_le_mul_of_nonneg_left ho (sub_pos.mpr h1).le)
  apply le_trans _ ((sel_opt ord a v).1 S)
  rw [welfare,Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  exact mul_le_mul_of_nonneg_right (disc_bound h0 U hU i _).1 (nonneg_val (hv i) _)

private theorem theorem_4_11 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (ϵ : ℝ) (h0 : 0 < ϵ) (h1 : ϵ < 1) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (M : Mechanism n m Ω),
      M.Measurable ∧ M.PayMeasurable ∧ M.IsTIE μ ∧ M.IsExPostIR μ ∧
        IsApprox (M.law μ) (1 - ϵ) ∧ IsLipschitz (M.law μ) (4 * (m : ℝ) ^ 2 / ϵ) := by
  let ord : LinearOrder (Alloc n m) := LinearOrder.lift'
    (Fintype.equivFin (Alloc n m)) (Fintype.equivFin (Alloc n m)).injective
  let M := randomDiscount ord ϵ
  let μ := discountSeedMeasure n m
  obtain ⟨hM,hL,hc⟩ := lemma_4_5 hm ord h0 h1
  refine ⟨DiscountSeed n m,inferInstance,μ,inferInstance,M,hM,measurable_disc_pay ord ϵ,
    lemma_4_3 hm ord h0 h1,(lemma_4_4 hm ord h0 h1).1,?_,?_⟩
  · intro v hv
    let f := fun ω => welfare v (M.alloc v ω).1
    have hi : Integrable f μ := law_int μ (hM v hv) (fun T => welfare v T.1)
    unfold expectedWelfare
    rw [← law_integral μ M (hM v hv) (fun T => welfare v T.1)]
    change (1-ϵ)*opt v ≤ ∫ ω, f ω ∂μ
    unfold μ discountSeedMeasure at hi ⊢
    rw [integral_prod _ hi]
    apply le_trans (le_of_eq (show (1-ϵ)*opt v = ∫ _U, (1-ϵ)*opt v ∂discountMeasure n m by simp))
    apply integral_mono_ae (integrable_const _) hi.integral_prod_left
    filter_upwards [disc_support n m] with U hU
    exact conditional_welfare ord h0 h1 v hv U hU
  · intro v w hv hw hfin
    exact (hL v w hv hw hfin).trans (mul_le_mul_of_nonneg_right hc.le ENNReal.toReal_nonneg)

end DiscountAuction

namespace Packing

open LipStableCA

open ComplementFreeCA.CFRounding
open Classical

private theorem gap_eq : entropyGap * Real.log 2 = (3 / 4) * Real.log 3 - Real.log 2 := by
  have ht := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have he : Real.log 4 = 2 * Real.log 2 := by
    simpa only [show (2 : ℝ) ^ 2 = 4 by norm_num, Nat.cast_ofNat] using Real.log_pow (2 : ℝ) 2
  unfold entropyGap Real.logb
  rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0),
    Real.log_div (by norm_num : (3 : ℝ) ≠ 0) (by norm_num : (4 : ℝ) ≠ 0), Real.log_one, he]
  field_simp
  ring

private theorem gap_lower : 1 / 8 ≤ entropyGap := by
  have hh := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have hp : Real.log ((2 : ℝ)^3) ≤ Real.log ((3 : ℝ)^2) :=
    Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at hp
  norm_num at hp
  apply le_of_mul_le_mul_right _ hh
  rw [gap_eq]
  linarith

private theorem length_bound {m : ℕ} (hm : 32 ≤ m) :
    2 ≤ (codeLength m : ℝ) ∧ entropyGap * pairCount m ≤ 2 * (codeLength m : ℝ) := by
  have h : (16 : ℝ) ≤ pairCount m := by
    exact_mod_cast (show 16 ≤ pairCount m by unfold pairCount; omega)
  have hg : 2 ≤ entropyGap * (pairCount m : ℝ) := by nlinarith [gap_lower]
  have ha : 2 ≤ codeLength m := by
    unfold codeLength
    apply Nat.le_floor
    simpa using hg
  have hb' : (2 : ℝ) ≤ codeLength m := by exact_mod_cast ha
  have hc : entropyGap * (pairCount m : ℝ) < (codeLength m : ℝ) + 1 := Nat.lt_floor_add_one _
  exact ⟨hb', by linarith⟩

private theorem length_pos {m : ℕ} (hm : 32 ≤ m) : 0 < (codeLength m : ℝ) := by
  linarith [(length_bound hm).1]

private def bitItem {m : ℕ} (s : Fin (pairCount m) → Bool) (l : Fin (pairCount m)) : Fin m :=
  ⟨2 * l.val + (if s l then 1 else 0), by
    have := l.isLt
    unfold pairCount at this
    split <;> omega⟩

private theorem bitItem_eq {m : ℕ} {s t : Fin (pairCount m) → Bool} {l j : Fin (pairCount m)}
    (h : bitItem s l = bitItem t j) : l = j ∧ s l = t j := by
  have h' := congrArg Fin.val h
  simp only [bitItem] at h'
  cases hs : s l <;> cases ht : t j <;> simp [hs, ht] at h' <;> first | omega | exact ⟨Fin.ext (by omega), rfl⟩

private theorem bundle_image {m : ℕ} (z : CodeMap m) (b : Code m) :
    codeBundle z b = Finset.univ.image (bitItem (z b)) := by
  ext j
  simp only [codeBundle, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
    ← Fin.val_inj, bitItem]
  exact exists_congr fun l => eq_comm

private theorem bundle_card {m : ℕ} (z : CodeMap m) (b : Code m) :
    (codeBundle z b).card = pairCount m := by
  rw [bundle_image, Finset.card_image_of_injective _ (fun _ _ h => (bitItem_eq h).1)]
  simp

private theorem item_in {m : ℕ} (z : CodeMap m) (b : Code m) (l : Fin (pairCount m)) :
    bitItem (z b) l ∈ codeBundle z b := by
  rw [bundle_image]
  exact Finset.mem_image_of_mem _ (Finset.mem_univ _)

private theorem item_out {m : ℕ} (z : CodeMap m) (b c : Code m) (l : Fin (pairCount m))
    (hl : z b l ≠ z c l) : bitItem (z b) l ∉ codeBundle z c := by
  rw [bundle_image]
  intro hin
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hin
  obtain ⟨rfl, he⟩ := bitItem_eq hj
  exact hl he.symm

private theorem bundle_inj {m : ℕ} {z : CodeMap m} (hz : IsCodeMap z) :
    Function.Injective (codeBundle z) := by
  intro b c he
  by_contra hn
  have hh : z b = z c := by
    funext l
    by_contra hl
    apply item_out z b c l hl
    rw [← he]
    exact item_in z b l
  have := hz b c hn
  rw [hh, hammingDist_self, Nat.cast_zero] at this
  exact (not_lt_of_ge (by positivity)) this

private theorem ham_le {m : ℕ} (b σ : Code m) : (hammingDist b σ : ℝ) ≤ (codeLength m : ℝ) := by
  exact_mod_cast (show hammingDist b σ ≤ codeLength m by
    simpa using (hammingDist_le_card_fintype (x := b) (y := σ)))

private theorem bonus_nn {m : ℕ} {ϵ : ℝ} (h0 : 0 < ϵ) (σ b : Code m) : 0 ≤ bonus ϵ σ b :=
  mul_nonneg (by positivity) (sub_nonneg.mpr (ham_le b σ))

private theorem bonus_exact {m : ℕ} (hm : 32 ≤ m) (ϵ : ℝ) (σ b : Code m) :
    bonus ϵ σ b = 16 * ϵ - 16 * ϵ / (codeLength m : ℝ) * (hammingDist b σ : ℝ) := by
  rw [bonus, mul_sub, div_mul_cancel₀ _ (length_pos hm).ne']

private theorem bonus_le {m : ℕ} (hm : 32 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) (σ b : Code m) :
    bonus ϵ σ b ≤ 16 * ϵ := by
  rw [bonus_exact hm]
  exact sub_le_self _ (by positivity)

private theorem observation_4_17 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16) (σ : Code m) :
    (∀ b, welfare (hardProfile z ϵ σ) (goodAlloc z b).1 = 2 + bonus ϵ σ b) ∧
    (∀ S : Alloc 2 m, ¬ IsGood z S → welfare (hardProfile z ϵ σ) S.1 ≤ 1 + 16 * ϵ) ∧
    opt (hardProfile z ϵ σ) = 2 + 16 * ϵ ∧
    (∀ S : Alloc 2 m, 16 * ϵ / (codeLength m : ℝ) * (hammingDist (decode z S) σ : ℝ) ≤
      opt (hardProfile z ϵ σ) - welfare (hardProfile z ϵ σ) S.1) ∧
    (∀ S : Alloc 2 m, ¬ IsGood z S → 1 ≤ opt (hardProfile z ϵ σ) - welfare (hardProfile z ϵ σ) S.1) := by
  have hg : ∀ b, welfare (hardProfile z ϵ σ) (goodAlloc z b).1 = 2 + bonus ϵ σ b := by
    intro b
    rw [welfare, Fin.sum_univ_two]
    change hardValuation₁ z ϵ σ (codeBundle z b) + hardValuation₂ z (Finset.univ \ codeBundle z b) = _
    have hw : ∃ c, codeBundle z b = codeBundle z c := ⟨b, rfl⟩
    have hw' : ∃ c, Finset.univ \ codeBundle z c ⊆ Finset.univ \ codeBundle z b := ⟨b, Finset.Subset.refl _⟩
    simp only [hardValuation₁, bundle_card, lt_self_iff_false, if_false, dif_pos hw,
      ← bundle_inj hz hw.choose_spec, hardValuation₂, if_pos hw']
    ring
  have hbad : ∀ S : Alloc 2 m, ¬ IsGood z S → welfare (hardProfile z ϵ σ) S.1 ≤ 1 + 16 * ϵ := by
    intro S hS
    rw [welfare, Fin.sum_univ_two]
    change hardValuation₁ z ϵ σ (S.1 0) + hardValuation₂ z (S.1 1) ≤ _
    unfold hardValuation₂
    split
    · next h =>
        obtain ⟨b, hb⟩ := h
        have dis := Finset.disjoint_left.mp (S.2 0 1 (by decide))
        have sub : S.1 0 ⊆ codeBundle z b := by
          intro j hj
          by_contra hn
          exact dis hj (hb (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hn⟩))
        have hlt : (S.1 0).card < pairCount m := by
          by_contra! hge
          have e : S.1 0 = codeBundle z b := Finset.eq_of_subset_of_card_le sub (by rwa [bundle_card])
          have e' : S.1 1 = Finset.univ \ codeBundle z b := by
            apply Finset.Subset.antisymm _ hb
            intro j hj
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hj' => dis (by rwa [e]) hj⟩
          apply hS
          refine ⟨b, Subtype.ext (funext ?_)⟩
          intro j
          fin_cases j
          · exact e
          · exact e'
        rw [hardValuation₁, if_pos hlt]
        linarith
    · rw [add_zero]
      unfold hardValuation₁
      split
      · linarith
      split
      · exact le_rfl
      split
      · exact add_le_add_right (bonus_le hm h0 σ _) _
      · linarith
  have ho : opt (hardProfile z ϵ σ) = 2 + 16 * ϵ := by
    apply le_antisymm
    · apply Finset.sup'_le; intro S _
      by_cases h : IsGood z S
      · obtain ⟨b,rfl⟩ := h
        rw [hg]
        exact add_le_add_right (bonus_le hm h0 σ _) _
      · linarith [hbad S h]
    · have h := Finset.le_sup' (f := fun S : Alloc 2 m => welfare (hardProfile z ϵ σ) S.1)
          (Finset.mem_univ (goodAlloc z σ))
      simp only [hg, bonus_exact hm, hammingDist_self, Nat.cast_zero, mul_zero, sub_zero] at h
      exact h
  refine ⟨hg, hbad, ho, ?_, ?_⟩
  · intro S
    rw [ho]
    by_cases h : IsGood z S
    · rw [decode, dif_pos h]
      have h' := hg h.choose
      rw [← h.choose_spec, bonus_exact hm] at h'
      linarith
    · have hh := bonus_nn h0 σ (decode z S)
      rw [bonus_exact hm] at hh
      linarith [hbad S h]
  · intro S hs
    rw [ho]
    linarith [hbad S hs]

private theorem valid_hard {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) {ϵ : ℝ} (h0 : 0 < ϵ) (σ : Code m) :
    IsProfile (hardProfile z ϵ σ) := by
  have hr : 0 < pairCount m := by unfold pairCount; omega
  intro i
  fin_cases i
  · change IsValuation (hardValuation₁ z ϵ σ)
    constructor
    · simp [IsNormalized, hardValuation₁, hr]
    · intro A B hAB
      by_cases h : A = B
      · rw [h]
      have hlt := Finset.card_lt_card (show A ⊂ B from ⟨hAB, fun hn => h (Finset.Subset.antisymm hAB hn)⟩)
      by_cases ha : A.card < pairCount m
      · rw [hardValuation₁, if_pos ha]
        unfold hardValuation₁
        split
        · exact le_rfl
        split
        · positivity
        split
        · exact add_nonneg zero_le_one (bonus_nn h0 σ _)
        · exact zero_le_one
      · have hb : pairCount m < B.card := by omega
        rw [hardValuation₁, if_neg ha, hardValuation₁, if_neg (not_lt_of_ge hb.le), if_pos hb]
        split
        · exact le_rfl
        split
        · exact add_le_add_right (bonus_le hm h0 σ _) _
        · linarith
  · change IsValuation (hardValuation₂ z)
    constructor
    · have hn : ¬ ∃ b, Finset.univ \ codeBundle z b ⊆ (∅ : Finset (Fin m)) := by
        rintro ⟨b,hb⟩
        have hh := Finset.card_le_card hb
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
          bundle_card, Finset.card_empty] at hh
        unfold pairCount at hh
        omega
      exact if_neg hn
    · intro A B hAB
      unfold hardValuation₂
      split
      · next h =>
          obtain ⟨b,hb⟩ := h
          rw [if_pos (show ∃ b, Finset.univ \ codeBundle z b ⊆ B from ⟨b,hb.trans hAB⟩)]
      · split <;> norm_num

private theorem claim_4_18 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) (σ : Code m) :
    ∑ S, (if IsGood z S then 0 else P (hardProfile z ϵ σ) S) ≤ 3 * ϵ ∧
      ∑ l, decodeError z (P (hardProfile z ϵ σ)) σ l ≤ 3 * (codeLength m : ℝ) / 16 := by
  let v := hardProfile z ϵ σ
  have hv : IsProfile v := valid_hard hm z h0 σ
  obtain ⟨hp,hmass⟩ := hP v hv
  obtain ⟨_,_,ho,hdec,hbad⟩ := observation_4_17 hm z hz h0 h1 σ
  change opt v = _ at ho
  have hloss : ∑ S : Alloc 2 m, P v S * (opt v - welfare v S.1) ≤ 3 * ϵ := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hmass, one_mul]
    have h := happ v hv
    unfold expectedWelfare at h
    rw [ho] at h ⊢
    nlinarith [mul_le_mul_of_nonneg_right h1 h0.le]
  constructor
  · apply le_trans _ hloss
    apply Finset.sum_le_sum
    intro S _
    split
    · apply mul_nonneg (hp S)
      apply sub_nonneg.mpr
      exact Finset.le_sup' (f := fun T : Alloc 2 m => welfare v T.1) (Finset.mem_univ S)
    · next hS => exact le_mul_of_one_le_right (hp S) (hbad S hS)
  · have hk := length_pos hm
    have hc : 0 < 16 * ϵ / (codeLength m : ℝ) := by positivity
    apply le_of_mul_le_mul_left _ hc
    have he : 16 * ϵ / (codeLength m : ℝ) * (3 * (codeLength m : ℝ) / 16) = 3 * ϵ := by
      field_simp
    rw [he]
    apply le_trans _ hloss
    unfold decodeError
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    change _ * ((hammingDist (decode z S) σ : ℝ) * P v S) ≤ _
    rw [← mul_assoc, mul_comm _ (P v S)]
    exact mul_le_mul_of_nonneg_left (hdec S) (hp S)

private theorem emd_ge {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (f g : Alloc n m → ℝ) (h : ∀ S T, f S + g T ≤ l1Dist S T) :
    (∑ S, p S * f S) + (∑ T, q T * g T) ≤ emd p q := by
  apply le_csInf
  · refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
    · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
    · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]
  · rintro _ ⟨γ, hγ, rfl⟩
    have hf : (∑ x : Alloc n m × Alloc n m, γ x * f x.1) = ∑ S, p S * f S := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul, hγ.2.1]
    have hg : (∑ x : Alloc n m × Alloc n m, γ x * g x.2) = ∑ T, q T * g T := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← Finset.sum_mul, hγ.2.2]
    rw [← hf, ← hg, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h _ _) (hγ.1 _)

private theorem separated {m : ℕ} {z : CodeMap m} (hz : IsCodeMap z) (b c : Code m) (hne : b ≠ c) :
    (pairCount m : ℝ) ≤ l1Dist (goodAlloc z b) (goodAlloc z c) := by
  let D := Finset.univ.filter fun l => z b l ≠ z c l
  let B := D.image (bitItem (z b))
  let C := D.image (bitItem (z c))
  have hB : ∀ j ∈ B, j ∈ codeBundle z b ∧ j ∉ codeBundle z c := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨item_in z b l, item_out z b c l (Finset.mem_filter.mp hl).2⟩
  have hC : ∀ j ∈ C, j ∈ codeBundle z c ∧ j ∉ codeBundle z b := by
    intro j hj
    obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hj
    exact ⟨item_in z c l, item_out z c b l (Finset.mem_filter.mp hl).2.symm⟩
  have hdis : Disjoint B C := Finset.disjoint_left.mpr fun j hj h => (hB j hj).2 (hC j h).1
  have hcard : (B ∪ C).card = hammingDist (z b) (z c) + hammingDist (z b) (z c) := by
    rw [Finset.card_union_of_disjoint hdis]
    unfold B C
    rw [Finset.card_image_of_injective _ (fun _ _ h => (bitItem_eq h).1),
      Finset.card_image_of_injective _ (fun _ _ h => (bitItem_eq h).1)]
    rfl
  have hrow : ∀ i : Fin 2, ((B ∪ C).card : ℝ) ≤
      ∑ j, |incidence (goodAlloc z b) i j - incidence (goodAlloc z c) i j| := by
    intro i
    calc
      _ = ∑ _j ∈ B ∪ C, (1 : ℝ) := by simp
      _ ≤ _ := by
        refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ (B ∪ C)) (fun _ _ _ => abs_nonneg _))
        apply Finset.sum_le_sum
        intro j hj
        rcases Finset.mem_union.mp hj with hj|hj
        · obtain ⟨a,d⟩ := hB j hj
          fin_cases i <;> simp [incidence, goodAlloc, a, d]
        · obtain ⟨a,d⟩ := hC j hj
          fin_cases i <;> simp [incidence, goodAlloc, a, d]
  rw [l1Dist, Fin.sum_univ_two]
  rw [hcard, Nat.cast_add] at hrow
  linarith [hrow 0, hrow 1, hz b c hne]

private theorem claim_4_19 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) :
    ∃ (l : Fin (codeLength m)) (σ σ' : Code m), σ l ≠ σ' l ∧ (∀ j, j ≠ l → σ j = σ' j) ∧
      decodeError z (P (hardProfile z ϵ σ)) σ l + decodeError z (P (hardProfile z ϵ σ')) σ' l ≤ 3 / 8 := by
  classical
  let e := fun (l : Fin (codeLength m)) (σ : Code m) => decodeError z (P (hardProfile z ϵ σ)) σ l
  let flip := fun (l : Fin (codeLength m)) (σ : Code m) => Function.update σ l (!σ l)
  have invol : ∀ l, Function.Involutive (flip l) := by
    intro l σ
    simp [flip]
  have hf : ∀ l, ∑ σ, e l (flip l σ) = ∑ σ, e l σ := by
    intro l
    exact Equiv.sum_comp (Function.Involutive.toPerm (flip l) (invol l)) (e l)
  have hk : 0 < codeLength m := by exact_mod_cast length_pos hm
  letI : Nonempty (Fin (codeLength m)) := ⟨⟨0,hk⟩⟩
  by_contra hn
  have hstrict : ∀ l σ, (3 : ℝ) / 8 < e l σ + e l (flip l σ) := by
    intro l σ
    apply lt_of_not_ge
    intro h
    apply hn
    refine ⟨l, σ, flip l σ, ?_, ?_, h⟩
    · simp [flip]
    · intro j hj; simp [flip,hj]
  have hlt : (∑ _l : Fin (codeLength m), ∑ _σ : Code m, (3 : ℝ) / 8) <
      ∑ l, ∑ σ, (e l σ + e l (flip l σ)) := by
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    intro l _
    apply Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty
    exact fun σ _ => hstrict l σ
  simp only [Finset.sum_add_distrib, hf] at hlt
  have ht : (∑ l, ∑ σ, e l σ) ≤ ∑ _σ : Code m, 3 * (codeLength m : ℝ) / 16 := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum (fun σ _ => (claim_4_18 hm z hz h0 h1 P hP happ σ).2)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ht hlt
  linarith

private theorem claim_4_20 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) (l : Fin (codeLength m)) (σ σ' : Code m)
    (hne : σ l ≠ σ' l) (heq : ∀ j, j ≠ l → σ j = σ' j)
    (hsum : decodeError z (P (hardProfile z ϵ σ)) σ l + decodeError z (P (hardProfile z ϵ σ')) σ' l ≤ 3 / 8) :
    (pairCount m : ℝ) / 4 ≤ emd (P (hardProfile z ϵ σ)) (P (hardProfile z ϵ σ')) := by
  let p := fun τ => P (hardProfile z ϵ τ)
  let r := (pairCount m : ℝ)
  have hr : 0 ≤ r := Nat.cast_nonneg _
  have hp : ∀ τ, IsLaw (p τ) := fun τ => hP _ (valid_hard hm z h0 τ)
  let f := fun (τ : Code m) (S : Alloc 2 m) =>
    (if IsGood z S then (0 : ℝ) else 1) + (if decode z S l ≠ τ l then (1 : ℝ) else 0)
  have hf : ∀ τ, (∑ S, p τ S * f τ S) ≤ 3 * ϵ + decodeError z (p τ) τ l := by
    intro τ
    simp only [f, mul_add, mul_ite, mul_zero, mul_one, Finset.sum_add_distrib]
    exact add_le_add_left (claim_4_18 hm z hz h0 h1 P hP happ τ).1 _
  have hf0 : ∀ τ S, 0 ≤ f τ S := by intro τ S; unfold f; split_ifs <;> norm_num
  have hf1 : ∀ τ S, f τ S < 1 → IsGood z S ∧ decode z S l = τ l := by
    intro τ S
    unfold f
    split_ifs <;> norm_num <;> aesop
  have hd : ∀ S T, r - f σ S * r + -(f σ' T * r) ≤ l1Dist S T := by
    intro S T
    by_cases h : 1 ≤ f σ S + f σ' T
    · have hnn : 0 ≤ l1Dist S T := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right h hr]
    · obtain ⟨hs, hes⟩ := hf1 σ S (by linarith [hf0 σ' T])
      obtain ⟨ht, het⟩ := hf1 σ' T (by linarith [hf0 σ S])
      have dn : decode z S ≠ decode z T := fun he => hne (hes.symm.trans ((congrFun he l).trans het))
      have sep' := separated hz _ _ dn
      have gs : goodAlloc z (decode z S) = S := by rw [decode, dif_pos hs]; exact hs.choose_spec.symm
      have gt : goodAlloc z (decode z T) = T := by rw [decode, dif_pos ht]; exact ht.choose_spec.symm
      rw [gs,gt] at sep'
      apply le_trans _ sep'
      change _ ≤ r
      linarith [mul_nonneg (hf0 σ S) hr, mul_nonneg (hf0 σ' T) hr]
  apply le_trans _ (emd_ge (hp σ) (hp σ') (fun S => r - f σ S * r) (fun T => -(f σ' T * r)) hd)
  simp only [mul_sub, mul_neg, ← mul_assoc, Finset.sum_sub_distrib, Finset.sum_neg_distrib,
    ← Finset.sum_mul, (hp σ).2, one_mul]
  change decodeError z (p σ) σ l + decodeError z (p σ') σ' l ≤ _ at hsum
  have h : (∑ S, p σ S * f σ S) + (∑ T, p σ' T * f σ' T) ≤ 3 / 4 := by
    linarith [hf σ, hf σ']
  change r / 4 ≤ _
  nlinarith [mul_le_mul_of_nonneg_right h hr]

private theorem ld_same {x : ℝ} (hx : 0 ≤ x) : ld x x = 0 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, ld]
  · simp [ld, h.ne', h]

private theorem ld_bound {x y d : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (hd : 0 ≤ d) (hxy : x - y ≤ d) (hyx : y - x ≤ d) : ld x y ≤ ENNReal.ofReal d := by
  have xp : 0 < x := by linarith
  have yp : 0 < y := by linarith
  simp only [ld, xp.ne', false_and, xp, yp, and_self, if_false, if_true]
  apply ENNReal.ofReal_le_ofReal
  have h : ∀ a b : ℝ, 1 ≤ a → 1 ≤ b → a - b ≤ d → Real.log (a / b) ≤ d := by
    intro a b ha hb hab
    have hap : 0 < a := by linarith
    have hbp : 0 < b := by linarith
    apply (Real.log_le_sub_one_of_pos (div_pos hap hbp)).trans
    rw [sub_le_iff_le_add, div_le_iff₀ hbp]
    nlinarith
  apply abs_le.mpr
  refine ⟨?_, h x y hx hy hxy⟩
  have ht := h y x hy hx hyx
  rw [Real.log_div yp.ne' xp.ne'] at ht
  rw [Real.log_div xp.ne' yp.ne']
  linarith

private theorem claim_4_16 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16) (σ σ' : Code m) (l : Fin (codeLength m))
    (hne : σ l ≠ σ' l) (heq : ∀ j, j ≠ l → σ j = σ' j) :
    profileDist (hardProfile z ϵ σ) (hardProfile z ϵ σ') ≤
      ENNReal.ofReal (16 * ϵ / (codeLength m : ℝ)) := by
  have hpos : 0 ≤ 16 * ϵ / (codeLength m : ℝ) := by positivity
  have hham : hammingDist σ σ' = 1 := by
    unfold hammingDist
    have h : (Finset.univ.filter fun j => σ j ≠ σ' j) = {l} := by
      ext j
      by_cases hj : j = l
      · simp [hj, hne]
      · simp [hj, heq j hj]
    rw [h, Finset.card_singleton]
  have hz2 : deltaI (hardProfile z ϵ σ) (hardProfile z ϵ σ') 1 ≤ 0 := by
    apply iSup_le; intro B; apply iSup_le; intro _
    change ld (hardValuation₂ z B) (hardValuation₂ z B) ≤ 0
    exact (ld_same (by unfold hardValuation₂; split <;> norm_num)).le
  rw [profileDist, Fin.sum_univ_two, le_antisymm hz2 bot_le, add_zero]
  apply iSup_le; intro B; apply iSup_le; intro _
  change ld (hardValuation₁ z ϵ σ B) (hardValuation₁ z ϵ σ' B) ≤ _
  unfold hardValuation₁
  split
  · rw [ld_same le_rfl]; exact bot_le
  split
  · rw [ld_same (by positivity)]; exact bot_le
  split
  · next h =>
      let b := h.choose
      have h1' : (hammingDist b σ : ℝ) ≤ hammingDist b σ' + (1 : ℝ) := by
        exact_mod_cast (show hammingDist b σ ≤ hammingDist b σ' + 1 by
          simpa only [hammingDist_comm σ' σ, hham] using hammingDist_triangle b σ' σ)
      have h2' : (hammingDist b σ' : ℝ) ≤ hammingDist b σ + (1 : ℝ) := by
        exact_mod_cast (show hammingDist b σ' ≤ hammingDist b σ + 1 by
          simpa only [hham] using hammingDist_triangle b σ σ')
      apply ld_bound (le_add_of_nonneg_right (bonus_nn h0 σ b))
        (le_add_of_nonneg_right (bonus_nn h0 σ' b)) hpos
      · unfold bonus; nlinarith [mul_le_mul_of_nonneg_left h2' hpos]
      · unfold bonus; nlinarith [mul_le_mul_of_nonneg_left h1' hpos]
  · rw [ld_same zero_le_one]; exact bot_le

private theorem claim_4_21 {m : ℕ} (hm : 32 ≤ m) (z : CodeMap m) (hz : IsCodeMap z) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile 2 m → Alloc 2 m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v))
    (happ : IsApprox P (1 - ϵ)) (K : ℝ) (hK : IsLipschitz P K) :
    (pairCount m : ℝ) * (codeLength m : ℝ) / (64 * ϵ) ≤ K := by
  obtain ⟨l,σ,σ',hne,heq,hsum⟩ := claim_4_19 hm z hz h0 h1 P hP happ
  have hup := claim_4_16 hm z hz h0 h1 σ σ' l hne heq
  have hlow := claim_4_20 hm z hz h0 h1 P hP happ l σ σ' hne heq hsum
  have hfin := ne_of_lt (lt_of_le_of_lt hup ENNReal.ofReal_lt_top)
  have hdist := hK _ _ (valid_hard hm z h0 σ) (valid_hard hm z h0 σ') hfin
  have hr : 0 < (pairCount m : ℝ) := by exact_mod_cast (show 0 < pairCount m by unfold pairCount; omega)
  have hk := length_pos hm
  have hK0 : 0 ≤ K := by
    by_contra! hneg
    have hn := le_trans hlow hdist
    exact (not_lt_of_ge (le_trans hn (mul_nonpos_of_nonpos_of_nonneg hneg.le ENNReal.toReal_nonneg))) (by positivity)
  have hm' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hup
  rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 16 * ϵ / (codeLength m : ℝ))] at hm'
  have h := hlow.trans (hdist.trans (mul_le_mul_of_nonneg_left hm' hK0))
  field_simp at h ⊢
  linarith

private theorem weight_sum {r : ℕ} (x : Fin r → Bool) :
    ∑ y : Fin r → Bool, (3 : ℝ) ^ (r - hammingDist x y) = 4 ^ r := by
  let f := fun i b => if x i = b then (3 : ℝ) else 1
  have hs : ∀ i, ∑ b, f i b = 4 := by
    intro i
    cases h : x i <;> norm_num [Fintype.sum_bool, f, h]
  have ht : ∀ y : Fin r → Bool, (3 : ℝ) ^ (r - hammingDist x y) = ∏ i, f i (y i) := by
    intro y
    have he : (Finset.univ.filter (fun i => x i = y i)).card = r - hammingDist x y := by
      have h := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => x i = y i)
      rw [Finset.card_univ, Fintype.card_fin] at h
      unfold hammingDist
      exact Nat.eq_sub_of_add_eq h
    simp only [f, ← Finset.prod_filter, Finset.prod_const, he]
  simp only [ht, ← Fintype.prod_sum f, hs, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem weight_lb {m d : ℕ} (hd : (d : ℝ) ≤ (pairCount m : ℝ) / 4) :
    (2 : ℝ) ^ (codeLength m) * 2 ^ (pairCount m) ≤ 3 ^ (pairCount m - d) := by
  have hd' : d ≤ pairCount m := by
    exact_mod_cast (show (d : ℝ) ≤ pairCount m by linarith [Nat.cast_nonneg (α := ℝ) d])
  have hg : 0 ≤ entropyGap := by linarith [gap_lower]
  have hk : (codeLength m : ℝ) ≤ entropyGap * (pairCount m : ℝ) := Nat.floor_le (by positivity)
  have hl := mul_le_mul_of_nonneg_right hk (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le
  have hh := mul_le_mul_of_nonneg_right hd (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow,
    Nat.cast_sub hd']
  linarith [congrArg (fun t : ℝ => t * (pairCount m : ℝ)) gap_eq]

private theorem make_code (m : ℕ) : ∃ z : CodeMap m, IsCodeMap z := by
  classical
  let r := pairCount m
  let sep := fun S : Finset (Fin r → Bool) =>
    ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (r : ℝ) / 4 < (hammingDist x y : ℝ)
  let A := Finset.univ.filter sep
  have ha : A.Nonempty := ⟨∅, by simp [A,sep]⟩
  obtain ⟨S,hS,hmax⟩ := Finset.exists_max_image A Finset.card ha
  have hs := (Finset.mem_filter.mp hS).2
  have cover : ∀ y : Fin r → Bool, ∃ x ∈ S, (hammingDist x y : ℝ) ≤ (r : ℝ) / 4 := by
    intro y
    by_contra! hn
    have hnot : y ∉ S := by
      intro hy
      have h := hn y hy
      rw [hammingDist_self, Nat.cast_zero] at h
      exact (not_lt_of_ge (by positivity)) h
    have hi : insert y S ∈ A := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with ha'|ha' <;> rcases Finset.mem_insert.mp hb with hb'|hb'
      · exact (hab (ha'.trans hb'.symm)).elim
      · rw [ha', hammingDist_comm]; exact hn b hb'
      · rw [hb']; exact hn a ha'
      · exact hs a ha' b hb' hab
    simpa [Finset.card_insert_of_notMem hnot] using hmax (insert y S) hi
  have hc : (2 : ℝ)^codeLength m ≤ S.card := by
    have ht : (∑ _y : Fin r → Bool, (2 : ℝ)^codeLength m * 2^r) ≤
        ∑ y : Fin r → Bool, ∑ x ∈ S, (3 : ℝ) ^ (r - hammingDist x y) := by
      apply Finset.sum_le_sum
      intro y _
      obtain ⟨x,hx,hxy⟩ := cover y
      exact (weight_lb (m := m) hxy).trans (Finset.single_le_sum (f := fun x => (3 : ℝ) ^ (r - hammingDist x y))
        (fun _ _ => by positivity) hx)
    rw [Finset.sum_comm (s := Finset.univ) (t := S)] at ht
    simp only [weight_sum, Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at ht
    apply le_of_mul_le_mul_right _ (by positivity : 0 < (4 : ℝ)^r)
    rw [show (4 : ℝ)^r = 2^r * 2^r by rw [← mul_pow]; norm_num] at ht ⊢
    linarith
  have he : Fintype.card (Code m) ≤ Fintype.card (↥S) := by
    simp only [Code, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_coe]
    exact_mod_cast hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  refine ⟨fun b => (e b).val, ?_⟩
  intro b c hbc
  exact hs _ (e b).property _ (e c).property (fun h => hbc (e.injective (Subtype.ext h)))

private theorem theorem_4_12 :
    0 < entropyGap ∧ ∀ (m : ℕ), 32 ≤ m → ∀ ϵ : ℝ, 0 < ϵ → ϵ ≤ 1 / 16 →
      ∀ P : Profile 2 m → Alloc 2 m → ℝ, (∀ v, IsProfile v → IsLaw (P v)) → IsApprox P (1 - ϵ) →
        ∀ K : ℝ, IsLipschitz P K → entropyGap * (m : ℝ) ^ 2 / (1152 * ϵ) ≤ K := by
  have hg : 0 < entropyGap := by linarith [gap_lower]
  refine ⟨hg, ?_⟩
  intro m hm ϵ h0 h1 P hP happ K hK
  obtain ⟨z,hz⟩ := make_code m
  apply le_trans _ (claim_4_21 hm z hz h0 h1 P hP happ K hK)
  have hr : (m : ℝ) ≤ 3 * (pairCount m : ℝ) := by
    exact_mod_cast (show m ≤ 3 * pairCount m by unfold pairCount; omega)
  have hm' := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) m) hr 2
  have ha := mul_le_mul_of_nonneg_left hm' hg.le
  have hb := mul_le_mul_of_nonneg_left (length_bound hm).2 (Nat.cast_nonneg (α := ℝ) (pairCount m))
  field_simp
  linarith

private theorem costs_nonneg {n m : ℕ} (p q : Alloc n m → ℝ) :
    BddBelow {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hγ.1 x) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem costs_ne {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    Set.Nonempty {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
  · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
  · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]

private theorem activeSum {n q : ℕ} {R : Type} [AddCommMonoid R] (hqn : q ≤ n) (f : Fin n → R)
    (hf : ∀ i : Fin n, q ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ i : Fin q, f (Fin.castLE hqn i) := by
  let e := Fin.castLE hqn
  have hi : Function.Injective e := fun i j h => Fin.ext (congrArg (@Fin.val n) h)
  rw [← Finset.sum_image hi.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  apply hf
  by_contra! hl
  exact h (Finset.mem_image.mpr ⟨⟨i.val,hl⟩,Finset.mem_univ _,rfl⟩)

private noncomputable def pushMass {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (b : B) := ∑ a, if f a = b then p a else 0

private theorem pushSum {A B : Type} [Fintype A] [Fintype B] [DecidableEq B]
    (f : A → B) (p : A → ℝ) (g : B → ℝ) :
    (∑ b, pushMass f p b * g b) = ∑ a, p a * g (f a) := by
  simp only [pushMass, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

private theorem pushNN {A B : Type} [Fintype A] [DecidableEq B]
    (f : A → B) {p : A → ℝ} (hp : ∀ a, 0 ≤ p a) (b : B) : 0 ≤ pushMass f p b :=
  Finset.sum_nonneg fun a _ => by split <;> simp [hp]

private theorem pushLaw {n m : ℕ} {p : Alloc n m → ℝ} (hp : IsLaw p) (f : Alloc n m → Alloc 2 m) :
    IsLaw (pushMass f p) := by
  refine ⟨pushNN f hp.1, ?_⟩
  simpa [hp.2] using pushSum f p (fun _ => 1)

private theorem pushEMD {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (f : Alloc n m → Alloc 2 m) (hf : ∀ S T, l1Dist (f S) (f T) ≤ l1Dist S T) :
    emd (pushMass f p) (pushMass f q) ≤ emd p q := by
  apply le_csInf (costs_ne hp hq)
  rintro _ ⟨γ,hγ,rfl⟩
  let F := fun x : Alloc n m × Alloc n m => (f x.1, f x.2)
  let γ' := pushMass F γ
  have hγ' : IsCoupling (pushMass f p) (pushMass f q) γ' := by
    refine ⟨pushNN F hγ.1, ?_, ?_⟩
    · intro S
      have h := pushSum F γ (fun x => if x.1 = S then 1 else 0)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
      simp only [F, ← Finset.sum_mul] at h
      simpa [γ', pushMass, F, mul_ite, hγ.2.1] using h
    · intro T
      have h := pushSum F γ (fun x => if x.2 = T then 1 else 0)
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm,
        Finset.sum_comm (s := (Finset.univ : Finset (Alloc n m)))] at h
      simp only [F, ← Finset.sum_mul] at h
      simpa [γ', pushMass, F, mul_ite, hγ.2.2] using h
  apply le_trans (csInf_le (costs_nonneg _ _) ⟨γ',hγ',rfl⟩)
  unfold couplingCost γ'
  rw [pushSum]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hf _ _) (hγ.1 _)

private def pad {m n : ℕ} (v : Profile 2 m) : Profile n m :=
  fun i => if h : i.val < 2 then v ⟨i.val,h⟩ else fun _ => 0

private theorem valid_pad {m n : ℕ} {v : Profile 2 m} (hv : IsProfile v) : IsProfile (pad v : Profile n m) := by
  intro i
  unfold pad
  split
  · exact hv _
  · exact ⟨rfl, fun _ _ _ => le_rfl⟩

private def proj {n m : ℕ} (hn : 2 ≤ n) (T : Alloc n m) : Alloc 2 m :=
  ⟨fun i => T.1 (Fin.castLE hn i), fun _ _ h => T.2 _ _ (fun he => h (Fin.ext (congrArg (@Fin.val n) he)))⟩

private theorem pad_welfare {n m : ℕ} (hn : 2 ≤ n) (v : Profile 2 m) (T : Alloc n m) :
    welfare (pad v) T.1 = welfare v (proj hn T).1 := by
  rw [welfare, activeSum hn]
  · apply Finset.sum_congr rfl
    intro i _
    simp [pad, proj, i.isLt]
  · intro i hi
    simp [pad, not_lt_of_ge hi]

private theorem pad_opt {n m : ℕ} (hn : 2 ≤ n) (v : Profile 2 m) :
    opt (pad v : Profile n m) = opt v := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro T _
    rw [pad_welfare hn]
    exact Finset.le_sup' (f := fun S : Alloc 2 m => welfare v S.1) (Finset.mem_univ _)
  · apply Finset.sup'_le
    intro S _
    let T : Alloc n m := ⟨fun i => if hi : i.val < 2 then S.1 ⟨i.val,hi⟩ else ∅, by
      intro i j h
      dsimp only
      split_ifs
      · exact S.2 _ _ (fun he => h (Fin.ext (congrArg (@Fin.val 2) he)))
      all_goals simp⟩
    have he : proj hn T = S := by
      apply Subtype.ext
      funext i
      change (if hi : i.val < 2 then S.1 ⟨i.val,hi⟩ else ∅) = S.1 i
      rw [dif_pos i.isLt]
    have ht := Finset.le_sup' (f := fun T : Alloc n m => welfare (pad v) T.1) (Finset.mem_univ T)
    rw [pad_welfare hn, he] at ht
    exact ht

private theorem pad_dist {n m : ℕ} (hn : 2 ≤ n) (v w : Profile 2 m) :
    profileDist (pad v : Profile n m) (pad w) = profileDist v w := by
  rw [profileDist, activeSum hn]
  · apply Finset.sum_congr rfl
    intro i _
    simp [deltaI, pad, i.isLt]
  · intro i hi
    simp [deltaI, pad, not_lt_of_ge hi, ld]

private theorem proj_dist {n m : ℕ} (hn : 2 ≤ n) (S T : Alloc n m) :
    l1Dist (proj hn S) (proj hn T) ≤ l1Dist S T := by
  let e := Fin.castLE hn
  have hi : Function.Injective e := fun _ _ he => Fin.ext (congrArg (@Fin.val n) he)
  let f := fun i => ∑ j, |incidence S i j - incidence T i j|
  change ∑ i : Fin 2, f (e i) ≤ ∑ i, f i
  have h := Finset.sum_le_sum_of_subset_of_nonneg (f := f) (Finset.subset_univ (Finset.univ.image e))
    (fun i _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _)
  rw [Finset.sum_image hi.injOn] at h
  exact h

private theorem lower_bound_every_n (n m : ℕ) (hn : 2 ≤ n) (hm : 32 ≤ m) (ϵ : ℝ) (h0 : 0 < ϵ) (h1 : ϵ ≤ 1 / 16)
    (P : Profile n m → Alloc n m → ℝ) (hP : ∀ v, IsProfile v → IsLaw (P v)) (happ : IsApprox P (1 - ϵ))
    (K : ℝ) (hK : IsLipschitz P K) : entropyGap * (m : ℝ) ^ 2 / (1152 * ϵ) ≤ K := by
  let Q := fun v : Profile 2 m => pushMass (proj hn) (P (pad v))
  refine theorem_4_12.2 m hm ϵ h0 h1 Q ?law ?approx K ?lip
  case lip =>
    intro v w hv hw hfin
    have hf := pad_dist hn v w
    have h := hK _ _ (valid_pad hv) (valid_pad hw) (by rwa [hf])
    rw [hf] at h
    exact (pushEMD (hP _ (valid_pad hv)) (hP _ (valid_pad hw)) _ (proj_dist hn)).trans h
  case law =>
    intro v hv
    exact pushLaw (hP _ (valid_pad hv)) _
  case approx =>
    intro v hv
    have h := happ _ (valid_pad hv)
    rw [pad_opt hn] at h
    unfold expectedWelfare Q
    rw [pushSum]
    simp only [expectedWelfare, pad_welfare hn] at h
    exact h

end Packing

namespace Rigidity

open MeasureTheory ComplementFreeCA.CFRounding Classical

open LipStableCA

private theorem valid_update {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u : Finset (Fin m) → ℝ} (hu : IsValuation u) : IsProfile (Function.update v i u) := by
  intro j
  by_cases h : j = i
  · simpa [h] using hu
  · simpa [h] using hv j

private theorem law_integral {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v))
    (f : Alloc n m → ℝ) : (∫ ω, f (M.alloc v ω) ∂μ) = ∑ T, M.law μ v T * f T := by
  rw [← integral_map hv.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hv (measurableSet_singleton _)]
  rfl

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

private theorem law_valid {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v)) :
    IsLaw (M.law μ v) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  simpa using (law_integral μ M hv (fun _ => 1)).symm

private theorem emd_ge {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (f g : Alloc n m → ℝ) (h : ∀ S T, f S + g T ≤ l1Dist S T) :
    (∑ S, p S * f S) + (∑ T, q T * g T) ≤ emd p q := by
  apply le_csInf
  · refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
    · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
    · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]
  · rintro _ ⟨γ, hγ, rfl⟩
    have hf : (∑ x : Alloc n m × Alloc n m, γ x * f x.1) = ∑ S, p S * f S := by
      rw [Fintype.sum_prod_type]
      simp only [← Finset.sum_mul, hγ.2.1]
    have hg : (∑ x : Alloc n m × Alloc n m, γ x * g x.2) = ∑ T, q T * g T := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [← Finset.sum_mul, hγ.2.2]
    rw [← hf, ← hg, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h _ _) (hγ.1 _)

private theorem ld_same {x : ℝ} (hx : 0 ≤ x) : ld x x = 0 := by
  rcases hx.eq_or_lt with h|h
  · simp [← h, ld]
  · simp [ld, h.ne', h]

private noncomputable def flat {m : ℕ} (t : ℝ) (Q : Finset (Fin m)) : ℝ := if Q = ∅ then 0 else t * t

private noncomputable def bump {m : ℕ} (t : ℝ) (j : Fin m) (Q : Finset (Fin m)) : ℝ :=
  flat t Q + if j ∈ Q then t else 0

private theorem valid_flat {m : ℕ} (t : ℝ) : IsValuation (flat (m := m) t) := by
  refine ⟨if_pos rfl, ?_⟩
  intro A B h
  by_cases ha : A = ∅
  · simp only [flat, if_pos ha]; split <;> nlinarith [sq_nonneg t]
  · have hb := Finset.nonempty_iff_ne_empty.mp ((Finset.nonempty_iff_ne_empty.mpr ha).mono h)
    simp [flat,ha,hb]

private theorem valid_bump {m : ℕ} {t : ℝ} (ht : 0 < t) (j : Fin m) : IsValuation (bump t j) := by
  constructor
  · change bump t j ∅ = 0
    simp [bump,flat]
  · intro A B h
    apply add_le_add ((valid_flat t).2 A B h)
    by_cases ha : j ∈ A
    · simp [ha,h ha]
    · rw [if_neg ha]
      split
      · exact ht.le
      · exact le_rfl

private theorem flat_dist {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (i : Fin n) {t : ℝ} (ht : 0 < t)
    (j : Fin m) : profileDist (Function.update v i (flat t)) (Function.update v i (bump t j)) ≤
      ENNReal.ofReal (1 / t) := by
  rw [profileDist, Finset.sum_eq_single i]
  · apply iSup_le; intro B; apply iSup_le; intro hb
    simp only [Function.update_self, bump, flat, if_neg hb]
    by_cases hj : j ∈ B
    · rw [if_pos hj]
      have hp : 0 < t*t := by positivity
      have hp' : 0 < t*t + t := by positivity
      simp only [ld,hp.ne',false_and,if_false,hp,hp',and_self,if_true]
      apply ENNReal.ofReal_le_ofReal
      rw [Real.log_div hp.ne' hp'.ne', abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr
        (Real.log_le_log hp (le_add_of_nonneg_right ht.le))), ← Real.log_div hp'.ne' hp.ne']
      apply (Real.log_le_sub_one_of_pos (div_pos hp' hp)).trans
      apply le_of_eq
      field_simp
      <;> ring
    · rw [if_neg hj, add_zero, ld_same (by positivity)]
      exact bot_le
  · intro k _ hki
    apply le_antisymm _ bot_le
    apply iSup_le; intro B; apply iSup_le; intro _
    have hn := (hv k).2 ∅ B (Finset.empty_subset _)
    rw [(hv k).1] at hn
    simp [hki, ld_same hn]
  · simp

private theorem ic_update {n m : ℕ} {S : Profile n m → Alloc n m} {p : Profile n m → Fin n → ℝ}
    (hs : IsTruthful S p) {v : Profile n m} (hv : IsProfile v) (i : Fin n)
    {u w : Finset (Fin m) → ℝ} (hu : IsValuation u) (hw : IsValuation w) :
    u ((S (Function.update v i w)).1 i) - p (Function.update v i w) i ≤
      u ((S (Function.update v i u)).1 i) - p (Function.update v i u) i := by
  simpa using hs i _ w (valid_update hv i hu) hw

private theorem gain_bound {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ) {K : ℝ} (hK : IsLipschitz (M.law μ) K)
    (i : Fin n) (v : Profile n m) (hv : IsProfile v) {t : ℝ} (ht : 0 < t) (j : Fin m) :
    μ.real {ω | j ∈ (M.alloc (Function.update v i (bump t j)) ω).1 i ∧
      j ∉ (M.alloc (Function.update v i (flat t)) ω).1 i} ≤ |K| * (1/t) := by
  let u := Function.update v i (flat t)
  let w := Function.update v i (bump t j)
  have hu : IsProfile u := valid_update hv i (valid_flat t)
  have hw : IsProfile w := valid_update hv i (valid_bump ht j)
  let E := {ω | j ∈ (M.alloc w ω).1 i ∧ j ∉ (M.alloc u ω).1 i}
  have hE : MeasurableSet E := by
    have hs : MeasurableSet {T : Alloc n m | j ∈ T.1 i} := Set.toFinite _ |>.measurableSet
    exact ((hM w hw) hs).inter ((hM u hu) hs).compl
  let f := fun T : Alloc n m => incidence T i j
  have he : μ.real E = (∫ ω, f (M.alloc w ω) ∂μ) - (∫ ω, f (M.alloc u ω) ∂μ) := by
    rw [← integral_sub (law_int μ (hM w hw) f) (law_int μ (hM u hu) f), ← integral_indicator_one hE]
    apply integral_congr_ae
    filter_upwards [hUT] with ω hω
    have h₁ := ic_update hω hv i (valid_flat t) (valid_bump ht j)
    have h₂ := ic_update hω hv i (valid_bump ht j) (valid_flat t)
    change flat t ((M.alloc w ω).1 i) - M.pay w ω i ≤ flat t ((M.alloc u ω).1 i) - M.pay u ω i at h₁
    change bump t j ((M.alloc u ω).1 i) - M.pay u ω i ≤ bump t j ((M.alloc w ω).1 i) - M.pay w ω i at h₂
    by_cases a : j ∈ (M.alloc w ω).1 i <;> by_cases b : j ∈ (M.alloc u ω).1 i
    all_goals simp [Set.indicator, E, f, incidence, a, b]
    simp only [bump, if_neg a, if_pos b] at h₂
    linarith
  change μ.real E ≤ _
  rw [he, law_integral μ M (hM w hw) f, law_integral μ M (hM u hu) f]
  have hd : ∀ S T, -f S + f T ≤ l1Dist S T := by
    intro S T
    rw [neg_add_eq_sub]
    apply le_trans (le_abs_self _)
    rw [abs_sub_comm]
    unfold l1Dist
    apply le_trans _ (Finset.single_le_sum (f := fun k => ∑ l, |incidence S k l - incidence T k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))
    exact Finset.single_le_sum (f := fun l => |incidence S i l - incidence T i l|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  have hb := emd_ge (law_valid μ M (hM u hu)) (law_valid μ M (hM w hw)) (fun T => -f T) f hd
  simp only [mul_neg, Finset.sum_neg_distrib, neg_add_eq_sub] at hb
  have hdist : profileDist u w ≤ ENNReal.ofReal (1 / t) := flat_dist v hv i ht j
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hdist
  rw [ENNReal.toReal_ofReal (by positivity)] at hreal
  exact hb.trans ((hK _ _ hu hw (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hdist)).trans
    (mul_le_mul (le_abs_self K) hreal ENNReal.toReal_nonneg (abs_nonneg _)))

private theorem rigid_seed {n m : ℕ} (S : Profile n m → Alloc n m) (p : Profile n m → Fin n → ℝ)
    (hs : IsTruthful S p) (i : Fin n) (v : Profile n m) (hv : IsProfile v)
    (good : ∀ N : ℕ, ∃ t : ℝ, (N : ℝ) < t ∧ ∀ j : Fin m,
      j ∈ (S (Function.update v i (bump t j))).1 i → j ∈ (S (Function.update v i (flat t))).1 i) :
    (offerBundle S i v ≠ ∅ → ∃ u₀, IsValuation u₀ ∧
      (S (Function.update v i u₀)).1 i = offerBundle S i v ∧
      ∀ u, IsValuation u → (S (Function.update v i u)).1 i ≠ ∅ →
        p (Function.update v i u₀) i ≤ p (Function.update v i u) i) ∧
    (∀ u, IsValuation u → IsStrictlyMonotone u →
      (S (Function.update v i u)).1 i = offerBundle S i v ∨ (S (Function.update v i u)).1 i = ∅) := by
  classical
  let B := offerBundle S i v
  let A := fun u => (S (Function.update v i u)).1 i
  let P := fun u => p (Function.update v i u) i
  have sub : ∀ u, IsValuation u → A u ⊆ B := by
    intro u hu j hj
    have hn : A u ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j,hj⟩
    exact Finset.mem_biUnion.mpr ⟨A u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn, u, hu, rfl⟩,hj⟩
  have att : ∀ j ∈ B, ∃ u, IsValuation u ∧ j ∈ A u := by
    intro j hj
    obtain ⟨Q,hQ,hjQ⟩ := Finset.mem_biUnion.mp hj
    obtain ⟨u,hu,he⟩ := (Finset.mem_filter.mp hQ).2.2
    exact ⟨u,hu,by unfold A; rw [he]; exact hjQ⟩
  have core : B ≠ ∅ → ∃ u₀, IsValuation u₀ ∧ A u₀ = B ∧
      ∀ u, IsValuation u → A u ≠ ∅ → P u₀ ≤ P u := by
    intro hn
    let zero : Finset (Fin m) → ℝ := fun _ => 0
    have hzero : IsValuation zero := ⟨rfl,fun _ _ _ => le_rfl⟩
    have ev : ∀ᶠ N : ℕ in Filter.atTop, ∀ j ∈ B, ∃ u, IsValuation u ∧ j ∈ A u ∧ P u - P zero < (N : ℝ) := by
      apply Filter.eventually_all.mpr
      intro j
      by_cases hj : j ∈ B
      · obtain ⟨u,hu,hju⟩ := att j hj
        obtain ⟨N,hN⟩ := exists_nat_gt (P u - P zero)
        filter_upwards [Filter.eventually_ge_atTop N] with k hk
        exact fun _ => ⟨u,hu,hju,hN.trans_le (by exact_mod_cast hk)⟩
      · exact Filter.Eventually.of_forall (fun _ h => (hj h).elim)
    obtain ⟨N,hN⟩ := ev.exists
    obtain ⟨t,ht,hgood⟩ := good N
    have ht0 : 0 < t := lt_of_le_of_lt (by positivity) ht
    have hb : A (flat t) = B := by
      apply Finset.Subset.antisymm (sub _ (valid_flat t))
      intro j hj
      obtain ⟨u,hu,hju,hpu⟩ := hN j hj
      apply hgood j
      by_contra hnot
      have hnn : A u ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ⟨j,hju⟩
      have hic : bump t j (A u) - P u ≤ bump t j (A (bump t j)) - P (bump t j) :=
        ic_update hs hv i (valid_bump ht0 j) hu
      have hp : 0 - P (bump t j) ≤ 0 - P zero := ic_update hs hv i hzero (valid_bump ht0 j)
      change j ∉ A (bump t j) at hnot
      simp only [bump, flat, if_neg hnn, if_pos hju, if_neg hnot, add_zero] at hic
      split at hic <;> nlinarith [sq_nonneg t]
    refine ⟨flat t,valid_flat t,hb,?_⟩
    intro u hu hnu
    have hic : flat t (A u) - P u ≤ flat t (A (flat t)) - P (flat t) := ic_update hs hv i (valid_flat t) hu
    rw [hb,flat,if_neg hnu,flat,if_neg hn] at hic
    linarith
  refine ⟨core, ?_⟩
  intro u hu hstrict
  change A u = B ∨ A u = ∅
  by_cases he : A u = ∅
  · exact Or.inr he
  left
  have hsub := sub u hu
  have hn : B ≠ ∅ := Finset.nonempty_iff_ne_empty.mp ((Finset.nonempty_iff_ne_empty.mpr he).mono hsub)
  obtain ⟨w,hw,hew,hpw⟩ := core hn
  by_contra hne
  have hlt := hstrict _ _ (show A u ⊂ B from ⟨hsub,fun hb => hne (Finset.Subset.antisymm hsub hb)⟩)
  have hic : u (A w) - P w ≤ u (A u) - P u := ic_update hs hv i hu hw
  rw [hew] at hic
  linarith [hpw u hu he]

private theorem lemma_5_4 {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ) (hLip : ∃ K, IsLipschitz (M.law μ) K)
    (i : Fin n) (v : Profile n m) (hv : IsProfile v) :
    ∀ᵐ ω ∂μ,
      (offerBundle (fun u => M.alloc u ω) i v ≠ ∅ →
        ∃ u₀, IsValuation u₀ ∧
          (M.alloc (Function.update v i u₀) ω).1 i = offerBundle (fun u => M.alloc u ω) i v ∧
          ∀ u, IsValuation u → (M.alloc (Function.update v i u) ω).1 i ≠ ∅ →
            M.pay (Function.update v i u₀) ω i ≤ M.pay (Function.update v i u) ω i) ∧
      (∀ u, IsValuation u → IsStrictlyMonotone u →
        (M.alloc (Function.update v i u) ω).1 i = offerBundle (fun u => M.alloc u ω) i v ∨
          (M.alloc (Function.update v i u) ω).1 i = ∅) := by
  obtain ⟨K,hK⟩ := hLip
  let E := fun (t : ℝ) (j : Fin m) => {ω | j ∈ (M.alloc (Function.update v i (bump t j)) ω).1 i ∧
    j ∉ (M.alloc (Function.update v i (flat t)) ω).1 i}
  have hg : ∀ᵐ ω ∂μ, ∀ N : ℕ, ∃ t : ℝ, (N : ℝ) < t ∧ ω ∉ ⋃ j, E t j := by
    rw [ae_all_iff]
    intro N
    rw [ae_iff, ← measureReal_eq_zero_iff]
    let F := {ω | ¬ ∃ t : ℝ, (N : ℝ) < t ∧ ω ∉ ⋃ j, E t j}
    change μ.real F = 0
    by_contra hn
    have hp : 0 < μ.real F := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
    obtain ⟨t,ht⟩ := exists_gt (max (N : ℝ) (m * |K| / μ.real F))
    have hN : (N : ℝ) < t := (le_max_left _ _).trans_lt ht
    have ht0 : 0 < t := (Nat.cast_nonneg N).trans_lt hN
    have hs : F ⊆ ⋃ j, E t j := fun ω hω => by
      by_contra h
      exact hω ⟨t,hN,h⟩
    have hle := (measureReal_mono (μ := μ) hs).trans ((measureReal_iUnion_fintype_le (μ := μ) (E t)).trans
      (Finset.sum_le_sum (fun j _ => gain_bound μ M hM hUT hK i v hv ht0 j)))
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, ← mul_div_assoc,
      mul_one, le_div_iff₀ ht0] at hle
    have hlt := (div_lt_iff₀ hp).mp ((le_max_right _ _).trans_lt ht)
    linarith
  filter_upwards [hUT,hg] with ω hω hgω
  apply rigid_seed _ _ hω i v hv
  intro N
  obtain ⟨t,ht,hg'⟩ := hgω N
  refine ⟨t,ht,?_⟩
  intro j hj
  by_contra hn
  exact hg' (Set.mem_iUnion.mpr ⟨j,hj,hn⟩)

private theorem activeSum {n q : ℕ} {R : Type} [AddCommMonoid R] (hqn : q ≤ n) (f : Fin n → R)
    (hf : ∀ i : Fin n, q ≤ i.val → f i = 0) :
    (∑ i, f i) = ∑ i : Fin q, f (Fin.castLE hqn i) := by
  let e := Fin.castLE hqn
  have hi : Function.Injective e := fun i j h => Fin.ext (congrArg (@Fin.val n) h)
  rw [← Finset.sum_image hi.injOn]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ h
  apply hf
  by_contra! hl
  exact h (Finset.mem_image.mpr ⟨⟨i.val,hl⟩,Finset.mem_univ _,rfl⟩)

private theorem target_props {m q k : ℕ} {Y : Fin q → Finset (Fin m)} (hY : Y ∈ targetTuples q k m) :
    (∀ a, (Y a).card = k) ∧ ∀ a b, a ≠ b → Disjoint (Y a) (Y b) := (Finset.mem_filter.mp hY).2

private theorem active_card {n m q : ℕ} (hqn : q ≤ n) (S : Alloc n m) :
    (∑ a : Fin q, (S.1 (Fin.castLE hqn a)).card) =
      (Finset.univ.biUnion (fun a : Fin q => S.1 (Fin.castLE hqn a))).card := by
  symm
  apply Finset.card_biUnion
  intro a _ b _ hab
  exact S.2 _ _ (fun he => hab (Fin.ext (congrArg (@Fin.val n) he)))

private noncomputable def hits {n m q : ℕ} (hqn : q ≤ n) (Y : Fin q → Finset (Fin m)) (S : Alloc n m) :=
  (Finset.univ.filter fun a : Fin q => Y a ⊆ S.1 (Fin.castLE hqn a)).card

private theorem target_sum {n m q : ℕ} (hqn : q ≤ n) (Y : Fin q → Finset (Fin m)) (S : Alloc n m) :
    welfare (targetProfile Y : Profile n m) S.1 = (hits hqn Y S : ℝ) +
      ((Finset.univ.biUnion (fun a : Fin q => S.1 (Fin.castLE hqn a))).card : ℝ) / m := by
  rw [welfare, activeSum hqn]
  · simp only [targetProfile, Fin.coe_castLE, Fin.isLt, dif_pos, Finset.sum_add_distrib,
      ← Finset.sum_div, ← Nat.cast_sum, active_card, hits, ← Finset.sum_filter, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  · intro i hi; simp [targetProfile, not_lt_of_ge hi]

private theorem observation_5_5 {n m q k : ℕ} (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k) (hqk : 2 * (q * k) ≤ m)
    (Y : Fin q → Finset (Fin m)) (hY : Y ∈ targetTuples q k m) :
    IsProfile (targetProfile Y : Profile n m) ∧
    (∀ i : Fin n, i.val < q → IsStrictlyMonotone ((targetProfile Y : Profile n m) i)) ∧
    opt (targetProfile Y : Profile n m) = (q : ℝ) + 1 ∧
    ∀ S : Alloc n m, welfare (targetProfile Y : Profile n m) S.1 ≤
      ((Finset.univ.filter fun a : Fin q => Y a ⊆ S.1 (Fin.castLE hqn a)).card : ℝ) + 1 := by
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by nlinarith)
  obtain ⟨hcard,hdis⟩ := target_props hY
  have strict : ∀ i : Fin n, i.val < q → IsStrictlyMonotone ((targetProfile Y : Profile n m) i) := by
    intro i hi A B hAB
    simp only [targetProfile,dif_pos hi]
    apply add_lt_add_of_le_of_lt
    · split
      · next h => rw [if_pos (h.trans hAB.1)]
      · split <;> norm_num
    · exact div_lt_div_of_pos_right (by exact_mod_cast Finset.card_lt_card hAB) hm
  have val : IsProfile (targetProfile Y : Profile n m) := by
    intro i
    by_cases hi : i.val < q
    · constructor
      · have hn : ¬ Y ⟨i.val,hi⟩ ⊆ ∅ := by
          intro h
          have := Finset.card_le_card h
          rw [hcard, Finset.card_empty] at this
          omega
        simp [IsNormalized, targetProfile, hi, hn]
      · intro A B h
        by_cases hh : A = B
        · rw [hh]
        exact (strict i hi _ _ ⟨h,fun h' => hh (Finset.Subset.antisymm h h')⟩).le
    · simp [IsValuation, IsNormalized, IsMonotone, targetProfile, hi]
  have upper : ∀ S : Alloc n m, welfare (targetProfile Y : Profile n m) S.1 ≤ (hits hqn Y S : ℝ) + 1 := by
    intro S
    rw [target_sum hqn]
    apply add_le_add_right
    apply (div_le_one hm).mpr
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  refine ⟨val, strict, le_antisymm ?_ ?_, upper⟩
  · apply Finset.sup'_le
    intro S _
    apply (upper S).trans
    apply add_le_add_left
    unfold hits
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin q)
  · let a₀ : Fin q := ⟨0,hq⟩
    let U := Finset.univ.biUnion Y
    let A := fun a => Y a ∪ (if a = a₀ then Finset.univ \ U else ∅)
    have hsub : ∀ a, Y a ⊆ A a := fun _ => Finset.subset_union_left
    have hzero : ∀ a, Disjoint (Y a) (Finset.univ \ U) := by
      intro a
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      exact (Finset.mem_sdiff.mp hj').2 (Finset.mem_biUnion.mpr ⟨a,Finset.mem_univ _,hj⟩)
    have hA : ∀ a b, a ≠ b → Disjoint (A a) (A b) := by
      intro a b hab
      by_cases ha : a = a₀ <;> by_cases hb : b = a₀
      · exact (hab (ha.trans hb.symm)).elim
      · unfold A; rw [if_pos ha, if_neg hb, Finset.union_empty, Finset.disjoint_union_left]
        exact ⟨hdis a b hab,(hzero b).symm⟩
      · unfold A; rw [if_neg ha, if_pos hb, Finset.union_empty, Finset.disjoint_union_right]
        exact ⟨hdis a b hab,hzero a⟩
      · unfold A; rw [if_neg ha, if_neg hb, Finset.union_empty, Finset.union_empty]
        exact hdis a b hab
    let S : Alloc n m := ⟨fun i => if hi : i.val < q then A ⟨i.val,hi⟩ else ∅,by
      intro i j h
      dsimp only
      split_ifs
      · exact hA _ _ (fun he => h (Fin.ext (congrArg (@Fin.val q) he)))
      all_goals simp⟩
    have he : ∀ a, S.1 (Fin.castLE hqn a) = A a := by
      intro a
      change (if hi : a.val < q then A ⟨a.val,hi⟩ else ∅) = A a
      rw [dif_pos a.isLt]
    have hall : Finset.univ.biUnion A = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro j
      by_cases hj : j ∈ U
      · obtain ⟨a,ha,hja⟩ := Finset.mem_biUnion.mp hj
        exact Finset.mem_biUnion.mpr ⟨a,ha,hsub a hja⟩
      · exact Finset.mem_biUnion.mpr ⟨a₀,Finset.mem_univ _,by simp [A,hj]⟩
    have hsum := target_sum hqn Y S
    simp only [hits,he,hsub,Finset.filter_true,hall,Finset.card_univ,Fintype.card_fin,div_self hm.ne'] at hsum
    rw [← hsum]
    exact Finset.le_sup' (f := fun T : Alloc n m => welfare (targetProfile Y) T.1) (Finset.mem_univ S)

private theorem binom_half {a b : ℕ} (hab : 2*a ≤ b) (k : ℕ) :
    2 ^ k * a.choose k ≤ b.choose k := by
  induction k with
  | zero => simp
  | succ k ih =>
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < k+1)
    rw [mul_assoc, Nat.choose_succ_right_eq, Nat.choose_succ_right_eq]
    have h : 2 * (a - k) ≤ b - k := by omega
    calc
      _ = (2 ^ k * a.choose k) * (2 * (a-k)) := by ring
      _ ≤ _ := Nat.mul_le_mul ih h

private def sameRest {q m : ℕ} (a : Fin q) (Y Z : Fin q → Finset (Fin m)) := ∀ b, b ≠ a → Y b = Z b

private theorem rest_inj {q m : ℕ} {a : Fin q} {Y Z W : Fin q → Finset (Fin m)}
    (hz : sameRest a Y Z) (hw : sameRest a Y W) (he : Z a = W a) : Z = W := by
  funext b
  by_cases hb : b = a
  · rwa [hb]
  · exact (hz b hb).symm.trans (hw b hb)

private theorem rest_card {m q k : ℕ} {Y : Fin q → Finset (Fin m)} (hY : Y ∈ targetTuples q k m) (a : Fin q) :
    ((targetTuples q k m).filter (sameRest a Y)).card = (m - (q-1)*k).choose k := by
  obtain ⟨hc,hd⟩ := target_props hY
  let D := Finset.univ.erase a
  let R := Finset.univ \ D.biUnion Y
  have hr : R.card = m - (q-1)*k := by
    have hdis : Set.PairwiseDisjoint (D : Set (Fin q)) Y := fun i _ j _ h => hd i j h
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_biUnion hdis]
    simp [D,hc]
  rw [← hr, ← Finset.card_powersetCard]
  apply Finset.card_bij (fun Z _ => Z a)
  · intro Z hZ
    obtain ⟨hZ,hs⟩ := Finset.mem_filter.mp hZ
    obtain ⟨hz,hdz⟩ := target_props hZ
    refine Finset.mem_powersetCard.mpr ⟨?_,hz a⟩
    intro j hj
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
    intro hj'
    obtain ⟨b,hb,hbj⟩ := Finset.mem_biUnion.mp hj'
    have hne := (Finset.mem_erase.mp hb).1
    rw [hs b hne] at hbj
    exact Finset.disjoint_left.mp (hdz b a hne) hbj hj
  · intro Z hZ W hW he
    exact rest_inj (Finset.mem_filter.mp hZ).2 (Finset.mem_filter.mp hW).2 he
  · intro B hB
    obtain ⟨hsub,hb⟩ := Finset.mem_powersetCard.mp hB
    have hdis : ∀ b, b ≠ a → Disjoint B (Y b) := by
      intro b hne
      apply Finset.disjoint_left.mpr
      intro j hj hj'
      exact (Finset.mem_sdiff.mp (hsub hj)).2 (Finset.mem_biUnion.mpr
        ⟨b, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,hj'⟩)
    refine ⟨Function.update Y a B, Finset.mem_filter.mpr ⟨?_, ?_⟩, Function.update_self _ _ _⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
      · intro b; by_cases h : b = a <;> simp [h,hc,hb]
      · intro b c h
        by_cases hba : b = a
        · subst b; simpa [Ne.symm h] using hdis c h.symm
        by_cases hca : c = a
        · subst c; simpa [hba] using (hdis b hba).symm
        simpa [hba,hca] using hd b c h
    · intro b h; simp [h]

private theorem count_small {q m k : ℕ} (hk : 1 ≤ k) (hqk : 2 * (q * k) ≤ m)
    (a : Fin q)
    (H : (Fin q → Finset (Fin m)) → Prop) [DecidablePred H]
    (h : ∀ Y ∈ targetTuples q k m, ∃ B : Finset (Fin m), 4 * B.card ≤ m ∧
      ∀ Z ∈ targetTuples q k m, sameRest a Y Z → H Z → Z a ⊆ B) :
    2^k * ((targetTuples q k m).filter H).card ≤ (targetTuples q k m).card := by
  let U := targetTuples q k m
  let p := m - (q-1)*k
  have hp : 0 < p.choose k := by
    apply Nat.choose_pos
    have hq : 1 ≤ q := by have := a.isLt; omega
    have hmul : (q-1)*k + k = q*k := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hq]
    unfold p; omega
  let g := fun Y Z => if sameRest a Y Z ∧ H Z then (1 : ℕ) else 0
  have bound : ∀ Y ∈ U, 2^k * (∑ Z ∈ U, g Y Z) ≤ p.choose k := by
    intro Y hY
    obtain ⟨B,hB,hw⟩ := h Y hY
    have hmul : (q-1)*k ≤ q*k := Nat.mul_le_mul_right _ (by omega)
    have ht : 2 * B.card ≤ p := by unfold p; omega
    apply le_trans _ (binom_half ht k)
    apply Nat.mul_le_mul_left
    simp only [g, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    rw [← Finset.card_powersetCard]
    apply Finset.card_le_card_of_injOn (fun Z => Z a)
    · intro Z hZ
      obtain ⟨hz,hr,hH⟩ := Finset.mem_filter.mp hZ
      exact Finset.mem_powersetCard.mpr ⟨hw Z hz hr hH,(target_props hz).1 a⟩
    · intro Z hZ W hW he
      exact rest_inj (Finset.mem_filter.mp hZ).2.1 (Finset.mem_filter.mp hW).2.1 he
  have he : ∀ Z ∈ U, (∑ Y ∈ U, g Y Z) = if H Z then p.choose k else 0 := by
    intro Z hZ
    by_cases hz : H Z
    · have hs : ∀ Y, sameRest a Y Z ↔ sameRest a Z Y := fun Y =>
        ⟨fun h b hb => (h b hb).symm,fun h b hb => (h b hb).symm⟩
      simp only [g,hz,and_true,if_true, hs, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      exact rest_card hZ a
    · simp [g,hz]
  have ht := Finset.sum_le_sum bound
  rw [← Finset.mul_sum, Finset.sum_comm, Finset.sum_congr rfl he, ← Finset.sum_filter,
    Finset.sum_const, Finset.sum_const, smul_eq_mul, smul_eq_mul, ← mul_assoc] at ht
  exact Nat.le_of_mul_le_mul_right ht hp

private theorem large_hits {n m q : ℕ} (hqn : q ≤ n) (S : Alloc n m) :
    (Finset.univ.filter (fun a : Fin q => m < 4 * (S.1 (Fin.castLE hqn a)).card)).card ≤ 3 := by
  let f := fun a : Fin q => (S.1 (Fin.castLE hqn a)).card
  let T := Finset.univ.filter fun a => m < 4 * f a
  have ht : ∑ a ∈ T, f a ≤ m := by
    apply le_trans (Finset.sum_le_sum_of_subset (Finset.subset_univ T))
    unfold f
    rw [active_card]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin m)
  have hb : T.card * (m + 1) ≤ 4 * ∑ a ∈ T, f a := by
    rw [Finset.mul_sum]
    have h := Finset.sum_le_sum (s := T) (f := fun _ => m + 1) (g := fun a => 4 * f a)
      (fun a h => (Finset.mem_filter.mp h).2)
    simpa using h
  change T.card ≤ 3
  by_contra! h
  have hx := Nat.mul_le_mul_right (m+1) (show 4 ≤ T.card by omega)
  omega

private theorem change_target {n m q : ℕ} (hqn : q ≤ n) {a : Fin q}
    {Y Z : Fin q → Finset (Fin m)} (h : sameRest a Y Z) :
    Function.update (targetProfile Y : Profile n m) (Fin.castLE hqn a)
      ((targetProfile Z : Profile n m) (Fin.castLE hqn a)) = targetProfile Z := by
  funext i
  by_cases hi : i = Fin.castLE hqn a
  · simp [hi]
  rw [Function.update_of_ne hi]
  funext Q
  unfold targetProfile
  split
  · next hlt =>
      have hn : (⟨i.val,hlt⟩ : Fin q) ≠ a := fun he => hi (Fin.ext (congrArg (@Fin.val q) he))
      rw [h _ hn]
  · rfl

private theorem count_hits {n m q k : ℕ} {Ω : Type*} (M : Mechanism n m Ω) (hqn : q ≤ n) (ω : Ω) :
    targetCount M hqn k ω = ∑ Y ∈ targetTuples q k m, hits hqn Y (M.alloc (targetProfile Y) ω) := by
  unfold targetCount hits
  rw [Finset.card_filter, Finset.sum_product, Finset.sum_comm]
  simp only [Finset.card_filter]

private theorem lemma_5_6 {n m q k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ)
    (hLip : ∃ K, IsLipschitz (M.law μ) K) (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k)
    (hqk : 2 * (q * k) ≤ m) :
    ∀ᵐ ω ∂μ, (targetCount M hqn k ω : ℝ) ≤
      (3 + (q : ℝ) * (2 : ℝ) ^ (-(k : ℤ))) * ((targetTuples q k m).card : ℝ) := by
  let U := targetTuples q k m
  let v := fun Y : Fin q → Finset (Fin m) => (targetProfile Y : Profile n m)
  let i := Fin.castLE hqn
  have hv : ∀ Y ∈ U, IsProfile (v Y) := fun Y h => (observation_5_5 hq hqn hk hqk Y h).1
  have hR : ∀ᵐ ω ∂μ, ∀ a : Fin q, ∀ Y ∈ U, ∀ u, IsValuation u → IsStrictlyMonotone u →
      (M.alloc (Function.update (v Y) (i a) u) ω).1 (i a) =
        offerBundle (fun x => M.alloc x ω) (i a) (v Y) ∨
      (M.alloc (Function.update (v Y) (i a) u) ω).1 (i a) = ∅ := by
    apply ae_all_iff.mpr; intro a
    apply ae_all_iff.mpr; intro Y
    by_cases hY : Y ∈ U
    · filter_upwards [lemma_5_4 μ M hM hUT hLip (i a) (v Y) (hv Y hY)] with ω hω
      exact fun _ => hω.2
    · exact Filter.Eventually.of_forall (fun _ h => (hY h).elim)
  filter_upwards [hR] with ω hω
  let S := fun Y => M.alloc (v Y) ω
  let A := fun a Y => (S Y).1 (i a)
  let H := fun (a : Fin q) (Y : Fin q → Finset (Fin m)) => Y a ⊆ A a Y ∧ 4 * (A a Y).card ≤ m
  have small : ∀ a, 2^k * (U.filter (H a)).card ≤ U.card := by
    intro a
    apply count_small hk hqk a
    intro Y hY
    let B := offerBundle (fun x => M.alloc x ω) (i a) (v Y)
    have he : ∀ Z ∈ U, sameRest a Y Z → H a Z → A a Z = B := by
      intro Z hZ hs hh
      have hst : IsStrictlyMonotone ((v Z) (i a)) := (observation_5_5 hq hqn hk hqk Z hZ).2.1 _ a.isLt
      have ho := hω a Y hY _ (hv Z hZ (i a)) hst
      have hup : Function.update (v Y) (i a) ((v Z) (i a)) = v Z := change_target hqn hs
      rw [hup] at ho
      rcases ho with h|h
      · exact h
      · have hc := Finset.card_le_card hh.1
        change A a Z = ∅ at h
        rw [(target_props hZ).1, h, Finset.card_empty] at hc
        omega
    by_cases hb : 4 * B.card ≤ m
    · refine ⟨B,hb,?_⟩
      intro Z hZ hs hh
      rw [← he Z hZ hs hh]
      exact hh.1
    · refine ⟨∅, by simp, ?_⟩
      intro Z hZ hs hh
      apply False.elim
      apply hb
      rw [← he Z hZ hs hh]
      exact hh.2
  have bound : targetCount M hqn k ω ≤ 3 * U.card + ∑ a, (U.filter (H a)).card := by
    rw [count_hits]
    have hpoint : ∀ Y ∈ U, hits hqn Y (S Y) ≤ 3 + ∑ a, if H a Y then 1 else 0 := by
      intro Y _
      have hlg : (∑ a, if m < 4 * (A a Y).card then (1 : ℕ) else 0) ≤ 3 := by
        rw [Finset.sum_boole]
        exact large_hits hqn (S Y)
      apply le_trans _ (Nat.add_le_add_right hlg _)
      rw [← Finset.sum_add_distrib, hits, Finset.card_filter]
      apply Finset.sum_le_sum
      intro a _
      by_cases h : Y a ⊆ A a Y
      · by_cases hg : 4 * (A a Y).card ≤ m
        · rw [if_pos (show H a Y from ⟨h,hg⟩)]; split_ifs <;> omega
        · rw [if_pos (not_le.mp hg)]; split_ifs <;> omega
      · rw [if_neg h]; exact Nat.zero_le _
    apply le_trans (Finset.sum_le_sum hpoint)
    rw [Finset.sum_add_distrib, Finset.sum_comm (s := U) (t := Finset.univ)]
    rw [Finset.sum_const, smul_eq_mul, mul_comm U.card]
    simp only [Finset.card_filter, le_refl]
  have hsmall : (∑ a, (U.filter (H a)).card : ℕ) * 2^k ≤ q * U.card := by
    have h := Finset.sum_le_sum (s := Finset.univ) (fun a _ => small a)
    rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    rwa [mul_comm]
  have hr : ((∑ a, (U.filter (H a)).card : ℕ) : ℝ) ≤ (q : ℝ) * (U.card : ℝ) / (2 : ℝ)^k := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast hsmall
  have hb := Nat.cast_le (α := ℝ) |>.mpr bound
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at hb
  rw [zpow_neg,zpow_natCast]
  apply le_trans hb
  unfold U at *
  rw [div_eq_mul_inv] at hr
  linarith

private theorem tuple_exists {q k m : ℕ} (h : 2*(q*k) ≤ m) : (targetTuples q k m).Nonempty := by
  let f := fun (a : Fin q) (b : Fin k) => (⟨a.val*k+b.val,by
    have hx := Nat.mul_le_mul_right k (show a.val+1 ≤ q from a.isLt)
    rw [Nat.add_mul,one_mul] at hx
    omega⟩ : Fin m)
  refine ⟨fun a => Finset.univ.image (f a), Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩⟩
  · intro a
    have hi : Function.Injective (f a) := by
      intro b c he
      have he' := congrArg (@Fin.val m) he
      simp [f] at he'
      exact Fin.ext he'
    rw [Finset.card_image_of_injective _ hi, Finset.card_univ, Fintype.card_fin]
  · intro a b hab
    apply Finset.disjoint_left.mpr
    intro j hj hj'
    obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨d,_,he⟩ := Finset.mem_image.mp hj'
    have he' := congrArg (@Fin.val m) he
    simp only [f] at he'
    rcases lt_or_gt_of_ne hab with hlt|hlt
    · have hh := Nat.mul_le_mul_right k (show a.val+1 ≤ b.val from hlt)
      rw [Nat.add_mul,one_mul] at hh
      omega
    · have hh := Nat.mul_le_mul_right k (show b.val+1 ≤ a.val from hlt)
      rw [Nat.add_mul,one_mul] at hh
      omega

private theorem approx_one {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Mechanism n m Ω) (hM : M.Measurable) {α : ℝ}
    (hα : IsApprox (M.law μ) α) : α ≤ 1 := by
  let v : Profile n m := fun _ Q => Q.card
  have hv : IsProfile v := by
    intro i
    refine ⟨by simp [IsNormalized, v],?_⟩
    intro A B h
    unfold v
    exact_mod_cast Finset.card_le_card h
  let i : Fin n := ⟨0,hn⟩
  let S : Alloc n m := ⟨fun j => if j = i then Finset.univ else ∅, by
    intro a b h
    by_cases ha : a = i <;> by_cases hb : b = i
    · exact (h (ha.trans hb.symm)).elim
    all_goals simp [ha,hb]⟩
  have hp : 0 < opt v := by
    apply lt_of_lt_of_le _ (Finset.le_sup' (f := fun T : Alloc n m => welfare v T.1) (Finset.mem_univ S))
    have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    apply lt_of_lt_of_le _ (Finset.single_le_sum (f := fun j => v j (S.1 j))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ i))
    simpa [v,S] using hm'
  apply le_of_mul_le_mul_right _ hp
  rw [one_mul]
  apply (hα v hv).trans
  obtain ⟨hpos,hmass⟩ := law_valid μ M (hM v hv)
  calc
    _ ≤ ∑ S, M.law μ v S * opt v := Finset.sum_le_sum fun S _ =>
      mul_le_mul_of_nonneg_left (Finset.le_sup' (f := fun T : Alloc n m => welfare v T.1)
        (Finset.mem_univ S)) (hpos S)
    _ = opt v := by rw [← Finset.sum_mul, hmass, one_mul]

private theorem target_average {n m q k : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ)
    (hLip : ∃ K, IsLipschitz (M.law μ) K) {α : ℝ} (hα : IsApprox (M.law μ) α)
    (hq : 1 ≤ q) (hqn : q ≤ n) (hk : 1 ≤ k) (hqk : 2 * (q * k) ≤ m) :
    α * (q + 1 : ℝ) ≤ 4 + (q : ℝ) * (2 : ℝ)^(-(k : ℤ)) := by
  let U := targetTuples q k m
  let v := fun Y : Fin q → Finset (Fin m) => (targetProfile Y : Profile n m)
  let F := fun Y ω => welfare (v Y) (M.alloc (v Y) ω).1
  have hv : ∀ Y ∈ U, IsProfile (v Y) := fun Y hY => (observation_5_5 hq hqn hk hqk Y hY).1
  have hi : ∀ Y ∈ U, Integrable (F Y) μ := fun Y hY =>
    law_int μ (hM _ (hv Y hY)) (fun S => welfare (v Y) S.1)
  have ht : ∀ Y ∈ U, α * (q + 1 : ℝ) ≤ ∫ ω, F Y ω ∂μ := by
    intro Y hY
    have h := hα _ (hv Y hY)
    have ho : opt (v Y) = (q : ℝ) + 1 := (observation_5_5 hq hqn hk hqk Y hY).2.2.1
    rw [ho] at h
    unfold F
    rw [law_integral μ M (hM (v Y) (hv Y hY)) (fun S => welfare (v Y) S.1)]
    exact h
  let C := 4 + (q : ℝ) * (2 : ℝ)^(-(k : ℤ))
  have htot : (∫ ω, ∑ Y ∈ U, F Y ω ∂μ) ≤ C * U.card := by
    apply le_trans _ (le_of_eq (integral_const (μ := μ) (C * U.card) |>.trans (by simp)))
    apply integral_mono_ae (integrable_finsetSum _ hi) (integrable_const _)
    filter_upwards [lemma_5_6 μ M hM hUT hLip hq hqn hk hqk] with ω hω
    have hpt : ∀ Y ∈ U, F Y ω ≤ (hits hqn Y (M.alloc (v Y) ω) : ℝ) + 1 :=
      fun Y hY => (observation_5_5 hq hqn hk hqk Y hY).2.2.2 _
    apply (Finset.sum_le_sum hpt).trans
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_sum]
    rw [count_hits] at hω
    unfold C U v
    linarith
  have hsum := Finset.sum_le_sum ht
  rw [Finset.sum_const,nsmul_eq_mul,← integral_finsetSum _ hi] at hsum
  rw [mul_comm C] at htot
  have hp : 0 < (U.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr (tuple_exists hqk)
  exact le_of_mul_le_mul_left (hsum.trans htot) hp

private theorem theorem_5_1 {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) (hM : M.Measurable) (hUT : M.IsUT μ)
    (hLip : ∃ K, IsLipschitz (M.law μ) K) (α : ℝ) (hα : IsApprox (M.law μ) α) :
    α ≤ 48 / ratioParam n m := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  let L := Real.log ((m : ℝ)+1)
  have h2 : 1 / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    linarith
  have hL : 1 / 2 ≤ L := h2.trans (Real.log_le_log (by norm_num) (by linarith))
  have hLp : 0 < L := by linarith
  have hr : 0 < ratioParam n m := lt_min (by linarith) (div_pos (by linarith) hLp)
  let k := ⌈2 * L⌉₊
  have hk' : 2 * L ≤ (k : ℝ) := Nat.le_ceil _
  have hk : 1 ≤ k := by exact_mod_cast (show (1 : ℝ) ≤ k by linarith)
  have hkp : (0 : ℝ) < k := by linarith
  have hku : (k : ℝ) ≤ 4 * L := by
    have h : (k : ℝ) < 2 * L + 1 := Nat.ceil_lt_add_one (by positivity)
    linarith
  have hm2 : (m : ℝ) ≤ (2 : ℝ)^k := by
    apply le_trans (le_add_of_nonneg_right zero_le_one)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow]
    change L ≤ _
    nlinarith
  let x := (m : ℝ) / (2 * (k : ℝ))
  let q := min n ⌊x⌋₊
  have hqn : q ≤ n := min_le_left _ _
  have hqx : (q : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right n ⌊x⌋₊)).trans (Nat.floor_le (by unfold x; positivity))
  have hqk : 2 * (q * k) ≤ m := by
    have h := (le_div_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mp hqx
    exact_mod_cast (show (2 : ℝ) * (q * (k : ℝ)) ≤ m by linarith)
  have hratio : ratioParam n m ≤ 8 * ((q : ℝ)+1) := by
    rcases le_total n ⌊x⌋₊ with h|h
    · have he : q = n := min_eq_left h
      rw [he]
      exact (min_le_left _ _).trans (by linarith)
    · have he : q = ⌊x⌋₊ := min_eq_right h
      have hx : x < (q : ℝ) + 1 := by rw [he]; exact Nat.lt_floor_add_one _
      have ht := (div_lt_iff₀ (by positivity : 0 < 2 * (k : ℝ))).mp hx
      apply (min_le_right _ _).trans
      apply (div_le_iff₀ hLp).mpr
      nlinarith [mul_le_mul_of_nonneg_left hku (show 0 ≤ (q : ℝ) + 1 by positivity)]
  rw [le_div_iff₀ hr]
  by_cases ha : α ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg ha hr.le).trans (by norm_num)
  have hmul := mul_le_mul_of_nonneg_left hratio (not_le.mp ha).le
  by_cases hq : 1 ≤ q
  · have ht := target_average μ M hM hUT hLip hα hq hqn hk hqk
    have hqm : q ≤ m := by nlinarith
    have hl : (q : ℝ) ≤ (2 : ℝ)^k := (Nat.cast_le.mpr hqm).trans hm2
    rw [zpow_neg, zpow_natCast, ← div_eq_mul_inv] at ht
    linarith [(div_le_one (by positivity : 0 < (2 : ℝ)^k)).mpr hl]
  · have he : q = 0 := by omega
    rw [he,Nat.cast_zero] at hmul
    linarith [approx_one hn hm μ M hM hα]

end Rigidity

namespace BlockAuction

open MeasureTheory

open LipStableCA

open LipStableCA

open MeasureTheory
open ComplementFreeCA.CFRounding
open Classical

open LipStableCA

open MeasureTheory ProbabilityTheory ComplementFreeCA.CFRounding Classical

private abbrev Assign (n m : ℕ) := (Fin m → Fin (2 ^ blockLevel m)) × (Fin n → Fin (2 ^ blockLevel m))
private abbrev Level (m : ℕ) := Fin (blockLevel m + 1)
private noncomputable def seed {n m : ℕ} (l : Level m) (D : Assign n m) : BlockSeed n m :=
  (l,D,fun _ => 0)

private noncomputable def avg {A : Type} [Fintype A] (f : A → ℝ) := (Fintype.card A : ℝ)⁻¹ * ∑ a, f a

private theorem avg_mono {A : Type} [Fintype A] {f g : A → ℝ} (h : ∀ a, f a ≤ g a) : avg f ≤ avg g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun a _ => h a)) (by positivity)

private theorem avg_const {A : Type} [Fintype A] [Nonempty A] (x : ℝ) : avg (fun _ : A => x) = x := by
  simp only [avg,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact inv_mul_cancel_left₀ (by positivity) _

private theorem avg_sum {A B : Type} [Fintype A] (s : Finset B) (f : B → A → ℝ) :
    avg (fun a => ∑ b ∈ s, f b a) = ∑ b ∈ s, avg (f b) := by
  unfold avg
  rw [Finset.sum_comm,Finset.mul_sum]

private theorem avg_mul {A : Type} [Fintype A] (c : ℝ) (f : A → ℝ) :
    avg (fun a => c * f a) = c * avg f := by unfold avg; rw [← Finset.mul_sum]; ring

private theorem avg_add {A : Type} [Fintype A] (f g : A → ℝ) :
    avg (fun a => f a + g a) = avg f + avg g := by unfold avg; rw [Finset.sum_add_distrib,mul_add]

open MeasureTheory

private theorem weight_nn (z : ℝ) : 0 ≤ weightDensity z := by
  unfold weightDensity; split <;> positivity

private theorem density_cap (z : ℝ) : weightDensity z ≤ 15 / 16 := by
  unfold weightDensity
  split
  · next hz =>
      have h : z^2 ≤ 1 := by nlinarith [hz.1,hz.2]
      nlinarith [sq_nonneg z, mul_nonneg (sq_nonneg z) (sub_nonneg.mpr h)]
  · norm_num

private theorem weight_prob : IsProbabilityMeasure weightLaw := by
  let f := fun z : ℝ => (15 : ℝ)/16 * (1 - z^2)^2
  have hf : Continuous f := by unfold f; fun_prop
  have hp : (∫ z in (-1 : ℝ)..1, f z) = 1 := by
    have he : f = fun z : ℝ => (15 : ℝ)/16 * (1 - 2 * z^2 + z^4) := by funext z; unfold f; ring
    rw [he,intervalIntegral.integral_const_mul,intervalIntegral.integral_add,
      intervalIntegral.integral_sub,intervalIntegral.integral_const_mul,integral_pow,integral_pow,
      intervalIntegral.integral_const]
    · norm_num
    all_goals apply Continuous.intervalIntegrable; fun_prop
  have hd : (fun z => ENNReal.ofReal (weightDensity z)) =
      (Set.Icc (-1:ℝ) 1).indicator (fun z => ENNReal.ofReal (f z)) := by
    funext z; simp [weightDensity,f,Set.indicator]; split <;> simp
  constructor
  rw [weightLaw,hd,withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_indicator measurableSet_Icc,← ofReal_integral_eq_lintegral_ofReal hf.integrableOn_Icc
      (Filter.Eventually.of_forall (fun z => by change 0 ≤ f z; unfold f; positivity)),integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),hp,ENNReal.ofReal_one]

local instance wprob : IsProbabilityMeasure weightLaw := weight_prob

local instance wmeasure_prob (n : ℕ) : IsProbabilityMeasure (weightMeasure n) := by
  unfold weightMeasure; infer_instance

private theorem level_nn (L l : ℕ) : 0 ≤ levelProb L l := by unfold levelProb; split <;> positivity

private theorem level_simple (L l : ℕ) :
    levelProb L l = (if l=0 then (1:ℝ) / 2^(L+1) else 0) + 1 / 2^(l+1) := by
  unfold levelProb
  rw [show ((l:ℤ)+1) = ↑(l+1 : ℕ) by simp,show ((L:ℤ)+1) = ↑(L+1 : ℕ) by simp]
  simp only [zpow_neg,zpow_natCast]
  by_cases h : l = 0
  · simp [h,one_div,add_comm]
  · simp [h,one_div]

private theorem level_sum (L : ℕ) : ∑ l : Fin (L+1), levelProb L l.val = 1 := by
  have ht : ∀ j : ℕ, ∑ l ∈ Finset.range j, (1:ℝ) / 2^(l+1) = 1 - 1 / 2^j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [Finset.sum_range_succ,ih,pow_succ]; field_simp; ring
  rw [Fin.sum_univ_eq_sum_range]
  simp only [level_simple, Finset.sum_add_distrib, ht, Finset.sum_ite_eq',Finset.mem_range,
    Nat.succ_pos,if_true]
  ring

private theorem level_atom (m : ℕ) (l : Level m) :
    levelLaw m {l} = ENNReal.ofReal (levelProb (blockLevel m) l.val) := by
  simp [levelLaw,Measure.finsetSum_apply,Measure.smul_apply,Measure.dirac_apply',Pi.single_apply]

local instance level_prob (m : ℕ) : IsProbabilityMeasure (levelLaw m) := by
  constructor
  rw [levelLaw, Measure.finsetSum_apply]
  simp only [Measure.smul_apply,smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun (l : Level m) _ => level_nn (blockLevel m) l.val),
    level_sum,ENNReal.ofReal_one]

local instance block_prob (n m : ℕ) : IsProbabilityMeasure (blockMeasure n m) := by
  unfold blockMeasure; infer_instance

private theorem avg_eq {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] (f : A → ℝ) : (∫ a, f a ∂uniformOn Set.univ) = avg f := by
  rw [integral_fintype Integrable.of_finite]
  simp [measureReal_def, uniformOn_univ, Measure.count_singleton,avg,Finset.mul_sum]

private theorem block_integral {n m : ℕ} (f : BlockSeed n m → ℝ) (hi : Integrable f (blockMeasure n m))
    (hj : ∀ l, Integrable (fun p : Assign n m × (Fin n → ℝ) => f (l,p))
        ((uniformOn Set.univ).prod (weightMeasure n))) :
    (∫ ω, f ω ∂blockMeasure n m) = ∑ l : Level m, levelProb (blockLevel m) l.val *
        avg (fun D : Assign n m => ∫ z, f (l,D,z) ∂weightMeasure n) := by
  unfold blockMeasure at hi ⊢
  rw [integral_prod _ hi, integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl; intro l _
  rw [smul_eq_mul,measureReal_def,level_atom,ENNReal.toReal_ofReal (level_nn _ _),
      integral_prod _ (hj l),avg_eq]

private theorem block_discrete {n m : ℕ} (f : Level m → Assign n m → ℝ) :
    Integrable (fun ω : BlockSeed n m => f ω.1 ω.2.1) (blockMeasure n m) ∧
    (∫ ω : BlockSeed n m, f ω.1 ω.2.1 ∂blockMeasure n m) =
       ∑ l : Level m, levelProb (blockLevel m) l.val * avg (f l) := by
  have hd : Measurable (fun ω : BlockSeed n m => (ω.1,ω.2.1)) := by fun_prop
  have hi : Integrable (fun ω : BlockSeed n m => f ω.1 ω.2.1) (blockMeasure n m) :=
    (integrable_map_measure (measurable_of_finite (fun p : Level m × Assign n m => f p.1 p.2)).aestronglyMeasurable
      hd.aemeasurable).mp Integrable.of_finite
  refine ⟨hi,?_⟩
  rw [block_integral _ hi]
  · simp
  · intro l
    exact (integrable_map_measure (measurable_of_finite (f l)).aestronglyMeasurable
      measurable_fst.aemeasurable).mp Integrable.of_finite

private theorem residues (L l b : ℕ) (hl : l ≤ L) (hb : b < 2^l) :
    (Finset.univ.filter (fun x : Fin (2^L) => x.val % (2^l) = b)).card = 2^(L-l) := by
  let k := 2^l
  have hk : 0 < k := by unfold k; positivity
  have he : 2^L = k * 2^(L-l) := by unfold k; rw [← pow_add, Nat.add_sub_of_le hl]
  symm
  rw [← Finset.card_range (2^(L-l))]
  let f := fun (j : ℕ) (hj : j ∈ Finset.range (2^(L-l))) => (⟨k*j + b, by
    have h₁ := Nat.mul_le_mul_left k (show j + 1 ≤ 2^(L-l) from Finset.mem_range.mp hj)
    rw [Nat.mul_add,mul_one] at h₁
    change b < k at hb
    omega⟩ : Fin (2^L))
  apply Finset.card_bij f
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩
    change (k*j + b) % k = b
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
  · intro i hi j hj hij
    have := congrArg Fin.val hij
    change k*i+b = k*j+b at this
    exact Nat.eq_of_mul_eq_mul_left hk (Nat.add_right_cancel this)
  · intro x hx
    have hmod : x.val % k = b := (Finset.mem_filter.mp hx).2
    have hdiv : x.val / k < 2^(L-l) := (Nat.div_lt_iff_lt_mul hk).mpr (by rw [mul_comm,←he]; exact x.isLt)
    refine ⟨x.val/k, Finset.mem_range.mpr hdiv, Fin.ext ?_⟩
    change k*(x.val/k) + b = x.val
    rw [← hmod, Nat.div_add_mod]

private theorem prob_coords {r L l b : ℕ} (hl : l ≤ L) (hb : b < 2^l) (S : Finset (Fin r)) :
    avg (fun f : Fin r → Fin (2^L) => if ∀ j ∈ S, (f j).val % (2^l) = b then (1 : ℝ) else 0) =
      ((2:ℝ)^l)⁻¹ ^ S.card := by
  let g := fun (j : Fin r) (x : Fin (2^L)) => if j ∈ S → x.val % (2^l) = b then (1 : ℝ) else 0
  have hg : ∀ f : Fin r → Fin (2^L), (if ∀ j ∈ S, (f j).val % (2^l) = b then (1 : ℝ) else 0) =
      ∏ j, g j (f j) := by
    intro f
    split
    · next h => symm; apply Finset.prod_eq_one; intro j _; exact if_pos (h j)
    · next h =>
        push Not at h
        obtain ⟨j,hj,hn⟩ := h
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact if_neg (fun h' => hn (h' hj))
  have hsum : ∀ j, ∑ x, g j x = (2:ℝ)^L * (if j ∈ S then ((2:ℝ)^l)⁻¹ else 1) := by
    intro j
    by_cases hj : j ∈ S
    · simp only [g, hj, true_implies, if_true,Finset.sum_boole,residues L l b hl hb,Nat.cast_pow,Nat.cast_ofNat]
      rw [← div_eq_mul_inv,eq_div_iff (by positivity),← pow_add, Nat.sub_add_cancel hl]
    · simp [g,hj]
  unfold avg
  simp only [hg, ← Fintype.prod_sum g, hsum, Finset.prod_mul_distrib, ← Finset.prod_filter,
    Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Fintype.card_fun, Nat.cast_pow, Nat.cast_ofNat]
  rw [inv_mul_cancel_left₀ (by positivity)]

private theorem prob_both {n m : ℕ} (l : Level m) {b : ℕ} (hb : b < 2^l.val)
    (S : Finset (Fin m)) (T : Finset (Fin n)) :
    avg (fun D : Assign n m => if S ⊆ itemBlock (seed l D) b ∧ (∀ i ∈ T, bidderBlock (seed l D) i = b)
      then (1:ℝ) else 0) = ((2:ℝ)^l.val)⁻¹ ^ (S.card + T.card) := by
  let f := fun x : Fin m → Fin (2 ^ blockLevel m) => if ∀ j ∈ S, (x j).val % (2^l.val) = b then (1:ℝ) else 0
  let g := fun x : Fin n → Fin (2 ^ blockLevel m) => if ∀ j ∈ T, (x j).val % (2^l.val) = b then (1:ℝ) else 0
  have hh : avg (fun D : Assign n m => if S ⊆ itemBlock (seed l D) b ∧ (∀ i ∈ T, bidderBlock (seed l D) i = b)
      then (1:ℝ) else 0) = avg (fun D : Assign n m => f D.1 * g D.2) := by
    congr 1; funext D
    have he : S ⊆ itemBlock (seed l D) b ↔ ∀ j ∈ S, (D.1 j).val % (2^l.val) = b := by
      exact ⟨fun h j hj => (Finset.mem_filter.mp (h hj)).2,
        fun h j hj => Finset.mem_filter.mpr ⟨Finset.mem_univ _,h j hj⟩⟩
    rw [if_congr (and_congr he Iff.rfl) rfl rfl]
    have hand (P Q : Prop) [Decidable P] [Decidable Q] :
        (if P ∧ Q then (1:ℝ) else 0) = (if P then 1 else 0) * (if Q then 1 else 0) := by
      by_cases h : P <;> simp [h]
    exact hand _ _
  rw [hh,pow_add,← prob_coords (L := blockLevel m) (Nat.le_of_lt_succ l.isLt) hb S,
    ← prob_coords (L := blockLevel m) (Nat.le_of_lt_succ l.isLt) hb T]
  change avg (fun D : Assign n m => f D.1 * g D.2) = avg f * avg g
  unfold avg Assign
  rw [Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,mul_inv]
  simp only [← Finset.mul_sum,← Finset.sum_mul]
  ring

open LipStableCA

open ComplementFreeCA.CFRounding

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

private theorem winner_spec {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v : Fin n → ℝ) :
    winnerSet ord Q J τ z v ∈ feasibleFamily Q J ∧
    ∀ I ∈ feasibleFamily Q J, weightedValue τ z v I ≤ weightedValue τ z v (winnerSet ord Q J τ z v) := by
  have h := first_spec ord (feasibleFamily Q J) ⟨∅,empty_mem_feasibleFamily Q J⟩ (weightedValue τ z v)
  exact ⟨h.1,h.2.1⟩

private theorem feasible_erase {n m : ℕ} {Q : Fin n → Finset (Fin m)} {J I : Finset (Fin n)}
    (hI : I ∈ feasibleFamily Q J) (i : Fin n) : I.erase i ∈ feasibleFamily Q J := by
  classical
  obtain ⟨hsub,hd⟩ := Finset.mem_filter.mp hI
  exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans
    (Finset.mem_powerset.mp hsub)), fun a ha b hb => hd a (Finset.mem_of_mem_erase ha) b (Finset.mem_of_mem_erase hb)⟩

private noncomputable def noBid {n m : ℕ} (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    (τ : ℝ) (z v : Fin n → ℝ) (i : Fin n) :=
  ((feasibleFamily Q J).filter fun I => i ∉ I).sup'
    ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleFamily Q J, by simp⟩⟩ (weightedValue τ z v)

private theorem scal_identity {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v w : Fin n → ℝ) (i : Fin n)
    (he : ∀ j, j ≠ i → w j = v j) :
    Real.exp (τ*z i) * ((if i ∈ winnerSet ord Q J τ z w then v i else 0) - scalarPay ord Q J τ z w i) =
      weightedValue τ z v (winnerSet ord Q J τ z w) - noBid Q J τ z v i := by
  have hx : ∀ I : Finset (Fin n), i ∉ I → weightedValue τ z w I = weightedValue τ z v I := by
    intro I hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [he j (by rintro rfl; contradiction)]
  have hnb : noBid Q J τ z w i = noBid Q J τ z v i := by
    unfold noBid
    apply Finset.sup'_congr _ rfl
    exact fun I hI => hx _ (Finset.mem_filter.mp hI).2
  let I := winnerSet ord Q J τ z w
  have hw := winner_spec ord Q J τ z w
  by_cases hi : i ∈ I
  · have hu : weightedValue τ z v I = Real.exp (τ*z i)*v i + weightedValue τ z v (I.erase i) :=
      (Finset.add_sum_erase I (fun j => Real.exp (τ*z j) * v j) hi).symm
    change Real.exp (τ*z i) * ((if i ∈ I then v i else 0) - _) = weightedValue τ z v I - _
    rw [if_pos hi, scalarPay, if_pos hi]
    change _ * (v i - _ * (noBid Q J τ z w i - weightedValue τ z w (I.erase i))) = _
    rw [hnb,hx _ (Finset.notMem_erase _ _),hu,mul_sub,← mul_assoc,mul_inv_cancel₀ (Real.exp_pos _).ne', one_mul]
    ring
  · have ho : noBid Q J τ z w i = weightedValue τ z w I := by
      apply le_antisymm
      · apply Finset.sup'_le
        exact fun J hJ => hw.2 J (Finset.mem_filter.mp hJ).1
      · exact Finset.le_sup' (f := weightedValue τ z w) (Finset.mem_filter.mpr ⟨hw.1,hi⟩)
    rw [scalarPay,if_neg hi,if_neg hi,← hnb,ho,hx I hi]
    simp [I]

private theorem lemma_3_2 {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n))
    {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (z : Fin n → ℝ) :
    ScalarTruthful (fun v => winnerSet ord Q J (tauOf ϵ) z v) (fun v => scalarPay ord Q J (tauOf ϵ) z v) ∧
    ∀ v : Fin n → ℝ, (∀ h, 0 ≤ v h) → ∀ i,
      0 ≤ (if i ∈ winnerSet ord Q J (tauOf ϵ) z v then v i else 0) - scalarPay ord Q J (tauOf ϵ) z v i ∧
        0 ≤ scalarPay ord Q J (tauOf ϵ) z v i := by
  let τ := tauOf ϵ
  constructor
  · intro i v x _ _
    apply le_of_mul_le_mul_left _ (Real.exp_pos (τ*z i))
    rw [scal_identity ord Q J τ z v (Function.update v i x) i (by intro j hj; simp [hj]),
      scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
    apply sub_le_sub
    · exact (winner_spec ord Q J τ z v).2 _ (winner_spec ord Q J τ z (Function.update v i x)).1
    · exact le_rfl
  · intro v _ i
    have hw := winner_spec ord Q J τ z v
    constructor
    · apply nonneg_of_mul_nonneg_right _ (Real.exp_pos (τ*z i))
      rw [scal_identity ord Q J τ z v v i (fun _ _ => rfl)]
      apply sub_nonneg.mpr
      apply Finset.sup'_le
      exact fun I hI => hw.2 _ (Finset.mem_filter.mp hI).1
    · unfold scalarPay
      split
      · apply mul_nonneg (by positivity)
        apply sub_nonneg.mpr
        exact Finset.le_sup' (f := weightedValue τ z v) (Finset.mem_filter.mpr
          ⟨feasible_erase hw.1 i, Finset.notMem_erase _ _⟩)
      · exact le_rfl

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

private theorem measurable_weighted {n : ℕ} (τ : ℝ) (v : Fin n → ℝ) (I : Finset (Fin n)) :
    Measurable (fun z => weightedValue τ z v I) := by
  unfold weightedValue
  fun_prop

private theorem measurable_winner {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (v : Fin n → ℝ) :
    Measurable (fun z => winnerSet ord Q J τ z v) :=
  meas_first ord _ _ (fun z => weightedValue τ z v) (measurable_weighted τ v)

private theorem measurable_scalarpay {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (v : Fin n → ℝ) (i : Fin n) :
    Measurable (fun z => scalarPay ord Q J τ z v i) := by
  let F := (feasibleFamily Q J).filter fun I => i ∉ I
  have hF : F.Nonempty := ⟨∅, Finset.mem_filter.mpr ⟨empty_mem_feasibleFamily Q J,by simp⟩⟩
  have hsup : Measurable (fun z => F.sup' hF (weightedValue τ z v)) := by
    have h := F.measurable_sup' hF (f := fun I z => weightedValue τ z v I)
      (fun I _ => measurable_weighted τ v I)
    convert h using 1
    funext z
    simp only [Finset.sup'_apply]
  unfold scalarPay
  let f := fun (z : Fin n → ℝ) (I : Finset (Fin n)) => if i ∈ I then
    (Real.exp (τ * z i))⁻¹ * (F.sup' hF (weightedValue τ z v) - weightedValue τ z v (I.erase i)) else 0
  apply measurable_cases (measurable_winner ord Q J τ v) f
  intro I
  by_cases h : i ∈ I
  · simp only [f, if_pos h]
    exact Measurable.mul (by fun_prop) (hsup.sub (measurable_weighted τ v _))
  · simp only [f, if_neg h]; exact measurable_const

private theorem rb_rule {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (ω : BlockSeed n m) (i : Fin n) :
    ((randomBlock ord).alloc v ω).1 i =
      if (blockOffer ω i).Nonempty ∧ i ∈ blockWinners ord v ω i then blockOffer ω i else ∅ := by
  classical
  let A := fun h => if (blockOffer ω h).Nonempty ∧ h ∈ blockWinners ord v ω h then blockOffer ω h else ∅
  have ha : IsAllocation A := by
    intro a b hab
    unfold A
    split_ifs
    · next hx hy =>
        by_cases he : bidderBlock ω a = bidderBlock ω b
        · have hwin : blockWinners ord v ω a = blockWinners ord v ω b := by
            simp only [blockWinners, blockParticipants, blockOffer, he]
          have h := (winner_spec ord (fun _ => blockOffer ω a) (blockParticipants ω a)
            (tauOf (1/2)) ω.2.2 (fun j => v j (blockOffer ω a))).1
          have hdis := (Finset.mem_filter.mp h).2 a hx.2 b (by change b ∈ blockWinners ord v ω a; rw [hwin]; exact hy.2) hab
          have hq : blockOffer ω b = blockOffer ω a := by simp only [blockOffer,he]
          rw [hq]
          exact hdis
        · apply Finset.disjoint_left.mpr
          intro j hj hj'
          exact he ((Finset.mem_filter.mp hj).2.symm.trans (Finset.mem_filter.mp hj').2)
    all_goals simp
  change (toAlloc A).1 i = A i
  have he : toAlloc A = ⟨A,ha⟩ := by
    change (if h : IsAllocation A then (⟨A,h⟩ : Alloc n m) else Alloc.empty n m) = _
    exact dif_pos ha
  rw [he]

private theorem lemma_5_7 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) :
    (randomBlock ord : Mechanism n m (BlockSeed n m)).Measurable ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).PayMeasurable ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).IsUT (blockMeasure n m) ∧
    (randomBlock ord : Mechanism n m (BlockSeed n m)).IsExPostIR (blockMeasure n m) := by
  let D := Fin (blockLevel m+1) × ((Fin m → Fin (2^blockLevel m)) × (Fin n → Fin (2^blockLevel m)))
  let d := fun ω : BlockSeed n m => (ω.1,ω.2.1)
  have hd : Measurable d := by unfold d; fun_prop
  let repl := fun (ω : BlockSeed n m) (a : D) => ((a.1,a.2,ω.2.2) : BlockSeed n m)
  have hv0 : ∀ (v : Profile n m), IsProfile v → ∀ j B, 0 ≤ v j B := by
    intro v hv j B
    have h := (hv j).2 ∅ B (Finset.empty_subset _)
    rwa [(hv j).1] at h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v _
    apply measurable_cases hd (fun ω a => (randomBlock ord).alloc v (repl ω a))
    intro a
    apply (measurable_of_finite (toAlloc (n := n) (m := m))).comp
    apply measurable_pi_lambda; intro i
    let w : BlockSeed n m := (a.1,a.2,fun _ => 0)
    have hw := measurable_winner ord (fun _ => blockOffer w i) (blockParticipants w i)
        (tauOf (1/2)) (fun j => v j (blockOffer w i))
    let f := fun I : Finset (Fin n) => if (blockOffer w i).Nonempty ∧ i ∈ I then blockOffer w i else ∅
    have hz : Measurable (fun ω : BlockSeed n m => ω.2.2) := by fun_prop
    exact (measurable_of_finite f).comp (hw.comp hz)
  · intro v _ i
    apply measurable_cases hd (fun ω a => (randomBlock ord).pay v (repl ω a) i)
    intro a
    let w : BlockSeed n m := (a.1,a.2,fun _ => 0)
    change Measurable (fun ω : BlockSeed n m => if (blockOffer w i).Nonempty then
      scalarPay ord (fun _ => blockOffer w i) (blockParticipants w i) (tauOf (1/2)) ω.2.2
        (fun j => v j (blockOffer w i)) i else 0)
    by_cases h : (blockOffer w i).Nonempty
    · simp only [if_pos h]
      exact (measurable_scalarpay _ _ _ _ _ _).comp (measurable_snd.comp measurable_snd)
    · simp [h]
  · apply Filter.Eventually.of_forall
    intro ω i v u hv hu
    rw [rb_rule,rb_rule]
    by_cases h : (blockOffer ω i).Nonempty
    · let V := fun j => v j (blockOffer ω i)
      have he : (fun j => Function.update v i u j (blockOffer ω i)) =
          Function.update V i (u (blockOffer ω i)) := by
        funext j; by_cases hj : j = i <;> simp [hj,V]
      have hn := hu.2 ∅ (blockOffer ω i) (Finset.empty_subset _)
      rw [hu.1] at hn
      have ht := (lemma_3_2 ord (fun _ => blockOffer ω i) (blockParticipants ω i)
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num) ω.2.2).1 i V _ (fun j => hv0 v hv j _) hn
      simp only [randomBlock,blockWinners,h, true_and, if_pos, he, apply_ite (v i), show v i ∅ = 0 from (hv i).1]
      exact ht
    · simp [randomBlock,h]
  · intro v hv i
    apply Filter.Eventually.of_forall
    intro ω
    rw [rb_rule]
    by_cases h : (blockOffer ω i).Nonempty
    · have ht := (lemma_3_2 ord (fun _ => blockOffer ω i) (blockParticipants ω i)
        (by norm_num : (0 : ℝ) < 1/2) (by norm_num) ω.2.2).2
          (fun j => v j (blockOffer ω i)) (fun j => hv0 v hv j _) i
      simp only [randomBlock,blockWinners,h, true_and, if_pos, apply_ite (v i), show v i ∅ = 0 from (hv i).1]
      exact ht.1
    · simp [randomBlock,h,show v i ∅ = 0 from (hv i).1]
private theorem tau_pos {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) : 0 < tauOf ϵ := by
  have h := Real.log_neg (by linarith : 0 < 1-ϵ) (by linarith)
  unfold tauOf
  linarith

private theorem weighted_guarantee {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1)
    (z : Fin n → ℝ) (hz : ∀ i, z i ∈ Set.Icc (-1 : ℝ) 1) (v : Fin n → ℝ) (hv : ∀ i, 0 ≤ v i)
    (I : Finset (Fin n)) (hI : I ∈ feasibleFamily Q J) :
    (1-ϵ) * ∑ i ∈ I, v i ≤ ∑ i ∈ winnerSet ord Q J (tauOf ϵ) z v, v i := by
  let τ := tauOf ϵ
  have ht : 0 < τ := tau_pos h0 h1
  have he : Real.exp τ * (1-ϵ) = Real.exp (-τ) := by
    conv_lhs => rhs; rw [← Real.exp_log (by linarith : 0 < 1-ϵ)]
    rw [← Real.exp_add]
    congr 1
    unfold τ tauOf; ring
  apply le_of_mul_le_mul_left _ (Real.exp_pos τ)
  rw [← mul_assoc,he,Finset.mul_sum,Finset.mul_sum]
  have hw := (winner_spec ord Q J τ z v).2 I hI
  apply le_trans _ (le_trans hw _)
  · apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact Real.exp_le_exp.mpr (by nlinarith [(hz i).1])
  · apply Finset.sum_le_sum; intro i _
    apply mul_le_mul_of_nonneg_right _ (hv i)
    exact Real.exp_le_exp.mpr (by nlinarith [(hz i).2])

private theorem weight_interval {a b : ℝ} (h : a ≤ b) :
    weightLaw.real (Set.Icc a b) ≤ 15/16 * (b-a) := by
  have hle : weightLaw (Set.Icc a b) ≤ ENNReal.ofReal (15/16) * ENNReal.ofReal (b-a) := by
    rw [weightLaw,withDensity_apply _ measurableSet_Icc, ← Real.volume_Icc]
    apply le_trans (lintegral_mono (g := fun _ : ℝ => ENNReal.ofReal (15/16))
      (fun z => ENNReal.ofReal_le_ofReal (density_cap z)))
    simp
  have hh := ENNReal.toReal_mono (by finiteness : ENNReal.ofReal (15/16) * ENNReal.ofReal (b-a) ≠ ⊤) hle
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by norm_num : (0:ℝ) ≤ 15/16),
    ENNReal.toReal_ofReal (sub_nonneg.mpr h)] at hh

private theorem resample {I A : Type} [Fintype I] [DecidableEq I] [MeasurableSpace A]
    (μ : Measure A) [IsProbabilityMeasure μ] (i : I) :
    MeasurePreserving (fun p : (I → A) × A => Function.update p.1 i p.2)
      ((Measure.pi fun _ : I => μ).prod μ) (Measure.pi fun _ : I => μ) := by
  let f := fun p : (I → A) × A => Function.update p.1 i p.2
  have hf : Measurable f := by
    apply measurable_pi_lambda; intro j
    by_cases h : j = i
    · simp [f,h]; exact measurable_snd
    · simp [f,h]; exact (measurable_pi_apply j).comp measurable_fst
  refine ⟨hf,Eq.symm (Measure.pi_eq ?_)⟩
  intro s hs
  let t := Function.update s i Set.univ
  have he : f ⁻¹' Set.univ.pi s = (Set.univ.pi t) ×ˢ s i := by
    ext p
    change (∀ j ∈ Set.univ, Function.update p.1 i p.2 j ∈ s j) ↔ (∀ j ∈ Set.univ,p.1 j ∈ t j) ∧ p.2 ∈ s i
    constructor
    · intro h
      refine ⟨?_,by simpa using h i (Set.mem_univ _)⟩
      intro j _
      by_cases hj : j = i
      · simp [t,hj]
      · simpa [t,hj] using h j (Set.mem_univ _)
    · rintro ⟨h,h'⟩ j _
      by_cases hj : j = i
      · subst j; simpa using h'
      · simpa [t,hj] using h j (Set.mem_univ _)
  rw [Measure.map_apply hf (MeasurableSet.univ_pi hs), he,Measure.prod_prod,Measure.pi_pi]
  rw [← Finset.prod_erase_mul Finset.univ (fun j => μ (t j)) (Finset.mem_univ i),
      ← Finset.prod_erase_mul Finset.univ (fun j => μ (s j)) (Finset.mem_univ i)]
  have hh : μ (t i) = 1 := by simp [t]
  rw [hh,mul_one]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  simp [t,(Finset.mem_erase.mp hj).1]

private theorem cond_mass {Ω X A : Type} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace A]
    {μ : Measure Ω} {ν : Measure X} {ρ : Measure A} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {f : Ω × X → A} (hf : MeasurePreserving f (μ.prod ν) ρ) {E : Set A} (he : MeasurableSet E) :
    Integrable (fun ω => ν.real {x | f (ω,x) ∈ E}) μ ∧
      ρ.real E = ∫ ω, ν.real {x | f (ω,x) ∈ E} ∂μ := by
  let D := f ⁻¹' E
  have hd : MeasurableSet D := hf.measurable he
  have hi := (integrable_const (μ := μ.prod ν) (1:ℝ)).indicator hd
  have hx : (fun ω => ∫ x, D.indicator (fun _ => (1:ℝ)) (ω,x) ∂ν) =
      (fun ω => ν.real {x | f (ω,x) ∈ E}) := by
    funext ω
    exact integral_indicator_one (μ := ν) (measurable_prodMk_left hd)
  refine ⟨hx ▸ hi.integral_prod_left,?_⟩
  rw [← hx, ← integral_prod _ hi, integral_indicator_const _ hd,smul_eq_mul,mul_one,
    measureReal_def,measureReal_def]
  exact congrArg ENNReal.toReal (hf.measure_preimage he.nullMeasurableSet).symm

private theorem unique_max_change {α : Type} (ord : LinearOrder α) (D : Finset α) (hD : D.Nonempty)
    (f g : α → ℝ) (h : firstMaximizerOn ord D hD f ≠ firstMaximizerOn ord D hD g) :
    g (firstMaximizerOn ord D hD f) - f (firstMaximizerOn ord D hD f) <
    g (firstMaximizerOn ord D hD g) - f (firstMaximizerOn ord D hD g) := by
  letI := ord
  by_contra! hn
  obtain ⟨hx,hf,hf'⟩ := first_spec ord D hD f
  obtain ⟨hy,hg,hg'⟩ := first_spec ord D hD g
  have hf0 := hf _ hy
  have hg0 := hg _ hx
  apply h
  apply le_antisymm
  · exact hf' _ hy (fun X hX => by linarith [hf X hX])
  · exact hg' _ hx (fun X hX => by linarith [hg X hX])

private theorem noise_window {τ d a b x : ℝ} (ht : 0 < τ) (ha : 0 < a) (hb : 0 < b)
    (h₁ : Real.exp (τ*x)*a ≤ d) (h₂ : d ≤ Real.exp (τ*x)*b) :
    x ∈ Set.Icc ((Real.log d - Real.log b) / τ) ((Real.log d - Real.log a) / τ) := by
  have hd := (mul_pos (Real.exp_pos _) ha).trans_le h₁
  have hu := Real.log_le_log (mul_pos (Real.exp_pos _) ha) h₁
  have hl := Real.log_le_log hd h₂
  rw [Real.log_mul (Real.exp_pos _).ne' ha.ne',Real.log_exp] at hu
  rw [Real.log_mul (Real.exp_pos _).ne' hb.ne',Real.log_exp] at hl
  exact ⟨(div_le_iff₀ ht).mpr (by linarith),(le_div_iff₀ ht).mpr (by linarith)⟩

private theorem weight_switch {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m))
    (J : Finset (Fin n)) {τ : ℝ} (ht : 0 < τ) (v w : Fin n → ℝ) (i : Fin n) (hi : i ∈ J)
    (he : ∀ j, j ≠ i → v j = w j) (hv : 0 < v i) (hw : 0 < w i) (z : Fin n → ℝ) :
    weightLaw.real {x | winnerSet ord Q J τ (Function.update z i x) v ≠
      winnerSet ord Q J τ (Function.update z i x) w} ≤ 15/(16*τ) * (ld (v i) (w i)).toReal := by
  let D := feasibleFamily Q J
  let F := D.filter fun I => i ∈ I
  let G := D.filter fun I => i ∉ I
  let f := fun I : Finset (Fin n) => weightedValue τ z v (I.erase i)
  have hF : F.Nonempty := ⟨{i},by simp [F,D,feasibleFamily,hi]⟩
  have hG : G.Nonempty := ⟨∅,by simp [G,D,feasibleFamily]⟩
  obtain ⟨P,hP,hp⟩ := Finset.exists_max_image F f hF
  obtain ⟨R,hR,hr⟩ := Finset.exists_max_image G f hG
  let d := f R - f P
  let L := (Real.log d - Real.log (max (v i) (w i))) / τ
  let H := (Real.log d - Real.log (min (v i) (w i))) / τ
  have hm : 0 < min (v i) (w i) := lt_min hv hw
  have hM : 0 < max (v i) (w i) := hv.trans_le (le_max_left _ _)
  have hLH : L ≤ H := div_le_div_of_nonneg_right (by
    have h := Real.log_le_log hm (min_le_max : min (v i) (w i) ≤ max (v i) (w i))
    linarith) ht.le
  have hsub : {x | winnerSet ord Q J τ (Function.update z i x) v ≠
      winnerSet ord Q J τ (Function.update z i x) w} ⊆ Set.Icc L H := by
    intro x hx
    let Z := Function.update z i x
    let A := winnerSet ord Q J τ Z v
    let B := winnerSet ord Q J τ Z w
    have hA := winner_spec ord Q J τ Z v
    have hB := winner_spec ord Q J τ Z w
    have hstrict : weightedValue τ Z w A - weightedValue τ Z v A <
        weightedValue τ Z w B - weightedValue τ Z v B :=
      unique_max_change ord D ⟨∅,empty_mem_feasibleFamily Q J⟩ (weightedValue τ Z v) (weightedValue τ Z w) hx
    have hf : ∀ (u : Fin n → ℝ), (∀ j, j ≠ i → v j = u j) → ∀ I,
        weightedValue τ Z u I = f I + if i ∈ I then Real.exp (τ*x) * u i else 0 := by
      intro u hu I
      have h' : weightedValue τ Z u (I.erase i) = f I := by
        apply Finset.sum_congr rfl
        intro j hj
        have hn := (Finset.mem_erase.mp hj).1
        rw [← hu j hn]
        simp [Z,hn]
      rw [← h']
      by_cases h : i ∈ I
      · rw [if_pos h]
        have hsum := Finset.sum_erase_add I (fun j => Real.exp (τ * Z j) * u j) h
        simpa [Z,weightedValue] using hsum.symm
      · simp [h]
    have hv' := hf v (fun _ _ => rfl)
    have hw' := hf w he
    rw [hv',hv',hw',hw'] at hstrict
    have h1 : weightedValue τ Z v R ≤ weightedValue τ Z v A := hA.2 R (Finset.mem_filter.mp hR).1
    have h2 : weightedValue τ Z v P ≤ weightedValue τ Z v A := hA.2 P (Finset.mem_filter.mp hP).1
    have h3 : weightedValue τ Z w R ≤ weightedValue τ Z w B := hB.2 R (Finset.mem_filter.mp hR).1
    have h4 : weightedValue τ Z w P ≤ weightedValue τ Z w B := hB.2 P (Finset.mem_filter.mp hP).1
    simp only [hv',hw',if_pos (Finset.mem_filter.mp hP).2,if_neg (Finset.mem_filter.mp hR).2,add_zero] at h1 h2 h3 h4
    apply noise_window ht hm hM
    all_goals
      unfold d
      have hm1 := mul_le_mul_of_nonneg_left (min_le_left (v i) (w i)) (Real.exp_pos (τ*x)).le
      have hm2 := mul_le_mul_of_nonneg_left (min_le_right (v i) (w i)) (Real.exp_pos (τ*x)).le
      have hM1 := mul_le_mul_of_nonneg_left (le_max_left (v i) (w i)) (Real.exp_pos (τ*x)).le
      have hM2 := mul_le_mul_of_nonneg_left (le_max_right (v i) (w i)) (Real.exp_pos (τ*x)).le
      by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp only [ha,hb,if_true,if_false] at hstrict h1 h2 h3 h4
      · linarith
      · have hpa := hp A (Finset.mem_filter.mpr ⟨hA.1,ha⟩)
        have hrb := hr B (Finset.mem_filter.mpr ⟨hB.1,hb⟩)
        linarith
      · have hra := hr A (Finset.mem_filter.mpr ⟨hA.1,ha⟩)
        have hpb := hp B (Finset.mem_filter.mpr ⟨hB.1,hb⟩)
        linarith
      · linarith
  apply (measureReal_mono hsub).trans
  apply (weight_interval hLH).trans
  simp only [ld,hv.ne',false_and,if_false,hv,hw,and_self,if_true,ENNReal.toReal_ofReal (abs_nonneg _),
    Real.log_div hv.ne' hw.ne']
  unfold H L
  rcases le_total (v i) (w i) with h|h
  · rw [min_eq_left h,max_eq_right h,abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log hv h))]
    exact le_of_eq (by field_simp;ring)
  · rw [min_eq_right h,max_eq_left h,abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hw h))]
    exact le_of_eq (by field_simp;ring)

private theorem changes_one {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (Q : Fin n → Finset (Fin m))
    (J : Finset (Fin n)) {τ : ℝ} (ht : 0 < τ) (v w : Fin n → ℝ) (i : Fin n) (hi : i ∈ J)
    (he : ∀ j, j ≠ i → v j = w j) (hf : ld (v i) (w i) ≠ ⊤) :
    (weightMeasure n).real {z | winnerSet ord Q J τ z v ≠ winnerSet ord Q J τ z w} ≤
      15/(16*τ) * (ld (v i) (w i)).toReal := by
  by_cases h : v i = 0 ∧ w i = 0
  · have hh : v = w := by
      funext j
      by_cases hj : j = i
      · rw [hj,h.1,h.2]
      · exact he _ hj
    rw [hh]
    simp only [ne_eq,not_true_eq_false,Set.setOf_false,measureReal_empty]
    positivity
  have hpos : 0 < v i ∧ 0 < w i := by
    by_contra hn
    simp [ld,h,hn] at hf
  have hm := (measurableSet_eq_fun (measurable_winner ord Q J τ v) (measurable_winner ord Q J τ w)).compl
  obtain ⟨hint,hval⟩ := cond_mass (resample weightLaw i) hm
  apply le_trans (le_of_eq hval)
  apply le_trans (integral_mono hint (integrable_const _) (fun z => weight_switch ord Q J ht v w i hi he hpos.1 hpos.2 z))
  simp

private theorem costs_nonneg {n m : ℕ} (p q : Alloc n m → ℝ) :
    BddBelow {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨0, ?_⟩
  rintro _ ⟨γ,hγ,rfl⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hγ.1 x) (Finset.sum_nonneg fun _ _ =>
    Finset.sum_nonneg fun _ _ => abs_nonneg _)

private theorem costs_ne {n m : ℕ} {p q : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    Set.Nonempty {c | ∃ γ, IsCoupling p q γ ∧ c = couplingCost γ} := by
  refine ⟨_, fun x => p x.1 * q x.2, ⟨fun x => mul_nonneg (hp.1 _) (hq.1 _), ?_, ?_⟩, rfl⟩
  · intro S; simp only [← Finset.mul_sum, hq.2, mul_one]
  · intro T; simp only [← Finset.sum_mul, hp.2, one_mul]

private theorem emd_triangle {n m : ℕ} {p q r : Alloc n m → ℝ} (hp : IsLaw p) (hq : IsLaw q) (hr : IsLaw r) :
    emd p r ≤ emd p q + emd q r := by
  rw [← sub_le_iff_le_add]
  apply le_csInf (costs_ne hp hq)
  rintro _ ⟨γ,hγ,rfl⟩
  rw [sub_le_iff_le_add, ← sub_le_iff_le_add']
  apply le_csInf (costs_ne hq hr)
  rintro _ ⟨δ,hδ,rfl⟩
  rw [sub_le_iff_le_add]
  let g := fun S U T => γ (S,U) * δ (U,T) / q U
  have gn : ∀ S U T, 0 ≤ g S U T := fun S U T => div_nonneg (mul_nonneg (hγ.1 _) (hδ.1 _)) (hq.1 _)
  have grow : ∀ S U, ∑ T, g S U T = γ (S,U) := by
    intro S U
    simp only [g, ← Finset.sum_div, ← Finset.mul_sum, hδ.2.1]
    by_cases h : q U = 0
    · have hb := Finset.single_le_sum (f := fun S => γ (S,U)) (fun _ _ => hγ.1 _) (Finset.mem_univ S)
      rw [hγ.2.2,h] at hb
      simp [h,le_antisymm hb (hγ.1 _)]
    · exact mul_div_cancel_right₀ _ h
  have gcol : ∀ U T, ∑ S, g S U T = δ (U,T) := by
    intro U T
    simp only [g, ← Finset.sum_div, ← Finset.sum_mul, hγ.2.2]
    by_cases h : q U = 0
    · have hb := Finset.single_le_sum (f := fun T => δ (U,T)) (fun _ _ => hδ.1 _) (Finset.mem_univ T)
      rw [hδ.2.1,h] at hb
      simp [h,le_antisymm hb (hδ.1 _)]
    · rw [mul_comm, mul_div_cancel_right₀ _ h]
  let η := fun x : Alloc n m × Alloc n m => ∑ U, g x.1 U x.2
  have he : IsCoupling p r η := by
    refine ⟨fun _ => Finset.sum_nonneg (fun _ _ => gn _ _ _), ?_, ?_⟩
    · intro S
      change ∑ T, ∑ U, g S U T = _
      rw [Finset.sum_comm]
      simp only [grow, hγ.2.1]
    · intro T
      change ∑ S, ∑ U, g S U T = _
      rw [Finset.sum_comm]
      simp only [gcol, hδ.2.2]
  apply le_trans (csInf_le (costs_nonneg p r) ⟨η,he,rfl⟩)
  have ht : ∀ S U T : Alloc n m, l1Dist S T ≤ l1Dist S U + l1Dist U T := by
    intro S U T
    simp only [l1Dist, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => Finset.sum_le_sum fun _ _ => abs_sub_le _ _ _
  calc
    _ ≤ ∑ S, ∑ T, ∑ U, g S U T * (l1Dist U T + l1Dist S U) := by
      rw [couplingCost,Fintype.sum_prod_type]
      simp only [η, Finset.sum_mul]
      apply Finset.sum_le_sum; intro S _
      apply Finset.sum_le_sum; intro T _
      apply Finset.sum_le_sum; intro U _
      rw [add_comm]
      exact mul_le_mul_of_nonneg_left (ht _ _ _) (gn _ _ _)
    _ = _ := by
      simp only [mul_add, Finset.sum_add_distrib, couplingCost, Fintype.sum_prod_type]
      congr 1
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext T; rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, gcol]
        rw [Finset.sum_comm]
      · conv_lhs => arg 2; ext S; rw [Finset.sum_comm]
        simp only [← Finset.sum_mul, grow]

private theorem emd_diag {n m : ℕ} {p : Alloc n m → ℝ} (hp : IsLaw p) : emd p p ≤ 0 := by
  let γ := fun x : Alloc n m × Alloc n m => if x.1 = x.2 then p x.1 else 0
  have hγ : IsCoupling p p γ := by
    refine ⟨fun x => ?_, ?_, ?_⟩
    · unfold γ; split; exact hp.1 _; exact le_rfl
    · intro S; simp [γ]
    · intro T; simp [γ]
  apply csInf_le (costs_nonneg p p)
  exact ⟨γ,hγ,by simp [couplingCost,Fintype.sum_prod_type,γ,ite_mul,l1Dist]⟩

private theorem lemma_2_8_part_3 {n m : ℕ} (P : Profile n m → Alloc n m → ℝ)
    (hP : ∀ v, IsProfile v → IsLaw (P v)) (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ (i : Fin n) (v w : Profile n m), IsProfile v → IsProfile w → (∀ h, h ≠ i → v h = w h) →
      deltaI v w i ≠ ⊤ → emd (P v) (P w) ≤ K * (deltaI v w i).toReal) :
    IsLipschitz P K := by
  intro v w hv hw hfin
  have hδ : ∀ i, deltaI v w i ≠ ⊤ := fun i => ne_top_of_le_ne_top hfin
    (Finset.single_le_sum (f := deltaI v w) (fun _ _ => bot_le) (Finset.mem_univ i))
  let u := fun (A : Finset (Fin n)) (i : Fin n) => if i ∈ A then w i else v i
  have hu : ∀ A, IsProfile (u A) := by
    intro A i
    unfold u
    split
    · exact hw i
    · exact hv i
  have step : ∀ A, emd (P v) (P (u A)) ≤ K * ∑ i ∈ A, (deltaI v w i).toReal := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa [u] using emd_diag (hP _ hv)
    | @insert i A hi ih =>
      have he : deltaI (u A) (u (insert i A)) i = deltaI v w i := by simp [deltaI,u,hi]
      have hd := h i _ _ (hu A) (hu (insert i A)) (fun j hj => by simp [u,hj]) (by rw [he]; exact hδ i)
      rw [he] at hd
      rw [Finset.sum_insert hi, add_comm, mul_add]
      exact (emd_triangle (hP _ hv) (hP _ (hu A)) (hP _ (hu (insert i A)))).trans (add_le_add ih hd)
  rw [profileDist, ENNReal.toReal_sum (fun i _ => hδ i)]
  simpa [u] using step Finset.univ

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

private theorem law_integral {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v))
    (f : Alloc n m → ℝ) : (∫ ω, f (M.alloc v ω) ∂μ) = ∑ T, M.law μ v T * f T := by
  rw [← integral_map hv.aemeasurable (measurable_of_finite f).aestronglyMeasurable,
    integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro T _
  rw [smul_eq_mul, measureReal_def, Measure.map_apply hv (measurableSet_singleton _)]
  rfl

private theorem law_int {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {A : Ω → Alloc n m} (hA : Measurable A) (f : Alloc n m → ℝ) :
    Integrable (fun ω => f (A ω)) μ :=
  (integrable_map_measure (measurable_of_finite f).aestronglyMeasurable hA.aemeasurable).mp Integrable.of_finite

private theorem law_valid {n m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (M : Mechanism n m Ω) {v : Profile n m} (hv : Measurable (M.alloc v)) :
    IsLaw (M.law μ v) := by
  refine ⟨fun _ => measureReal_nonneg, ?_⟩
  simpa using (law_integral μ M hv (fun _ => 1)).symm

private theorem block_size_avg {n m : ℕ} (l : Level m) (i : Fin n) :
    avg (fun D : Assign n m => ((blockOffer (seed l D) i).card : ℝ)) = (m:ℝ)*((2:ℝ)^l.val)⁻¹ := by
  let k := 2^l.val
  have hk : 0 < (2:ℝ)^l.val := by positivity
  let g := fun (b : ℕ) (j : Fin m) (D : Assign n m) => if {j} ⊆ itemBlock (seed l D) b ∧
    (∀ a ∈ ({i} : Finset (Fin n)), bidderBlock (seed l D) a = b) then (1:ℝ) else 0
  have he : (fun D : Assign n m => ((blockOffer (seed l D) i).card : ℝ)) =
      fun D => ∑ j : Fin m, ∑ b ∈ Finset.range k, g b j D := by
    funext D
    have hb : bidderBlock (seed l D) i < k := Nat.mod_lt _ (by unfold blockCount; positivity)
    have hpt : ∀ j, ∑ b ∈ Finset.range k, g b j D =
        if j ∈ blockOffer (seed l D) i then (1:ℝ) else 0 := by
      intro j
      rw [Finset.sum_eq_single (bidderBlock (seed l D) i)]
      · by_cases hj : j ∈ itemBlock (seed l D) (bidderBlock (seed l D) i) <;>
          simp [g,blockOffer,hj]
      · intro b _ hne; simp [g,Ne.symm hne]
      · simp [hb]
    simp only [hpt,Finset.sum_boole,Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [he,avg_sum _ (fun j D => ∑ b ∈ Finset.range k, g b j D)]
  have hj : ∀ j, avg (fun D => ∑ b ∈ Finset.range k, g b j D) = ((2:ℝ)^l.val)⁻¹ := by
    intro j
    rw [avg_sum _ (fun b => g b j)]
    have h : ∀ b ∈ Finset.range k, avg (g b j) = ((2:ℝ)^l.val)⁻¹ ^ 2 := by
      intro b hb
      simpa only [Finset.card_singleton] using prob_both l (Finset.mem_range.mp hb) {j} {i}
    rw [Finset.sum_congr rfl h,Finset.sum_const,nsmul_eq_mul,Finset.card_range]
    unfold k; push_cast; field_simp
  simp only [hj, Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]

private theorem phi_sum (m : ℕ) :
    ∑ l : Level m, levelProb (blockLevel m) l.val * ((2:ℝ)^l.val)⁻¹ = phiM m := by
  let L := blockLevel m
  have hgeom : ∀ j : ℕ, ∑ l ∈ Finset.range j, (1:ℝ)/(2*4^l) = 2/3 - (2:ℝ)/(3*4^j) := by
    intro j
    induction j with
    | zero => norm_num
    | succ j ih => rw [Finset.sum_range_succ,ih,pow_succ]; field_simp; ring
  have hs : ∀ l, levelProb L l * ((2:ℝ)^l)⁻¹ = (if l=0 then (1:ℝ)/2^(L+1) else 0) + 1/(2*4^l) := by
    intro l
    rw [level_simple]
    by_cases h : l = 0
    · simp [h]
    · rw [if_neg h,zero_add,zero_add,pow_succ,show (4:ℝ)^l=2^l*2^l by rw [←mul_pow]; norm_num]
      field_simp
  change (∑ l : Fin (L+1), levelProb L l.val * ((2:ℝ)^l.val)⁻¹) = _
  rw [Fin.sum_univ_eq_sum_range (fun j => levelProb L j * ((2:ℝ)^j)⁻¹)]
  simp only [hs,Finset.sum_add_distrib,hgeom,Finset.sum_ite_eq',Finset.mem_range,Nat.succ_pos,if_true]
  unfold phiM
  rw [show ((blockLevel m:ℤ)+1) = ↑(L+1:ℕ) by simp [L],zpow_neg,zpow_neg,zpow_natCast,zpow_natCast]
  change _ = 2/3 + ((2:ℝ)^(L+1))⁻¹ - ((4:ℝ)^L)⁻¹ / 6
  rw [pow_succ (4:ℝ)]
  field_simp
  <;> ring

private theorem wins_congr {n m : ℕ} (ord : LinearOrder (Finset (Fin n)))
    (Q : Fin n → Finset (Fin m)) (J : Finset (Fin n)) (τ : ℝ) (z v w : Fin n → ℝ)
    (h : ∀ j ∈ J, v j = w j) : winnerSet ord Q J τ z v = winnerSet ord Q J τ z w := by
  by_contra hn
  have he : ∀ I ∈ feasibleFamily Q J, weightedValue τ z w I - weightedValue τ z v I = 0 := by
    intro I hi
    apply sub_eq_zero.mpr
    apply Finset.sum_congr rfl
    intro j hj
    rw [h j (Finset.mem_powerset.mp (Finset.mem_filter.mp hi).1 hj)]
  have hstrict := unique_max_change ord (feasibleFamily Q J) ⟨∅,empty_mem_feasibleFamily Q J⟩
    (weightedValue τ z v) (weightedValue τ z w) hn
  exact (not_lt_of_ge ((he _ (winner_spec ord Q J τ z w).1).le.trans
    (he _ (winner_spec ord Q J τ z v).1).ge)) hstrict

private theorem block_cost {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (v w : Profile n m) (i : Fin n)
    (he : ∀ j, j ≠ i → v j = w j) (ω : BlockSeed n m) :
    l1Dist ((randomBlock ord).alloc v ω) ((randomBlock ord).alloc w ω) ≤
      if blockWinners ord v ω i ≠ blockWinners ord w ω i then 2 * ((blockOffer ω i).card : ℝ) else 0 := by
  let S := (randomBlock ord).alloc v ω
  let T := (randomBlock ord).alloc w ω
  let J := blockParticipants ω i
  have same : ∀ j ∉ J, S.1 j = T.1 j := by
    intro j hj
    have hneq : bidderBlock ω j ≠ bidderBlock ω i := fun h => hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    have hh : blockWinners ord v ω j = blockWinners ord w ω j := by
      apply wins_congr
      intro a ha
      have hne : a ≠ i := by
        intro h; subst a; exact hneq (Finset.mem_filter.mp ha).2.symm
      rw [he a hne]
    unfold S T
    rw [rb_rule,rb_rule,hh]
  split
  · have cap : ∀ u : Profile n m, ∑ j, ((((randomBlock ord).alloc u ω).restrict J).1 j).card ≤
        (blockOffer ω i).card := by
      intro u
      let A := ((randomBlock ord).alloc u ω).restrict J
      change ∑ j, (A.1 j).card ≤ _
      rw [← Finset.card_biUnion (show Set.PairwiseDisjoint (Finset.univ : Finset (Fin n)) A.1 from
        fun a _ b _ => A.2 a b)]
      apply Finset.card_le_card
      intro x hx
      obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hx
      change x ∈ (if j ∈ J then ((randomBlock ord).alloc u ω).1 j else ∅) at hj
      split at hj
      · next h =>
          have hb := (Finset.mem_filter.mp h).2
          rw [rb_rule] at hj
          split at hj
          · simpa [blockOffer,hb] using hj
          · contradiction
      · contradiction
    apply le_trans _ (cost_cap _ _ (cap v) (cap w))
    unfold l1Dist
    apply Finset.sum_le_sum; intro j _
    apply Finset.sum_le_sum; intro x _
    by_cases hj : j ∈ J
    · simp [Alloc.restrict,incidence,hj]
    · change |incidence S j x - incidence T j x| ≤ _
      simp [incidence,same j hj]
  · next hn =>
      have hh : S = T := by
        apply Subtype.ext; funext j
        by_cases hj : j ∈ J
        · have hb := (Finset.mem_filter.mp hj).2
          have hw' : ∀ u : Profile n m, blockWinners ord u ω j = blockWinners ord u ω i := by
            intro u; simp only [blockWinners,blockParticipants,blockOffer,hb]
          unfold S T
          rw [rb_rule,rb_rule,hw',hw',not_ne_iff.mp hn]
        · exact same j hj
      change l1Dist S T ≤ 0
      simp [hh,l1Dist]

private theorem block_conditional {n m : ℕ} (ord : LinearOrder (Finset (Fin n))) (v w : Profile n m)
    (hv : IsProfile v) (hw : IsProfile w) (i : Fin n) (he : ∀ j, j ≠ i → v j = w j) (hδ : deltaI v w i ≠ ⊤)
    (l : Level m) (D : Assign n m) :
    (∫ z, l1Dist ((randomBlock ord).alloc v (l,D,z)) ((randomBlock ord).alloc w (l,D,z)) ∂weightMeasure n) ≤
      (15 / (8 * tauOf (1/2)) * (deltaI v w i).toReal) * ((blockOffer (seed l D) i).card : ℝ) := by
  let B := blockOffer (seed l D) i
  let Q := fun _ : Fin n => B
  let J := blockParticipants (seed l D) i
  let V := fun j => v j B
  let W := fun j => w j B
  let τ := tauOf (1/2)
  let E := {z | winnerSet ord Q J τ z V ≠ winnerSet ord Q J τ z W}
  have ht : 0 < τ := tau_pos (by norm_num) (by norm_num)
  have hi : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl⟩
  have hld : ld (V i) (W i) ≤ deltaI v w i := by
    by_cases h : B = ∅
    · unfold V W; rw [h,(hv i).1,(hw i).1]; simp [ld]
    · exact le_iSup_of_le B (le_iSup_of_le h le_rfl)
  have hmE : MeasurableSet E := (measurableSet_eq_fun (measurable_winner ord Q J τ V)
    (measurable_winner ord Q J τ W)).compl
  have hh := changes_one ord Q J ht V W i hi (by intro j hj; simp [V,W,he j hj])
    (ne_top_of_le_ne_top hδ hld)
  let F := fun z => l1Dist ((randomBlock ord).alloc v (l,D,z)) ((randomBlock ord).alloc w (l,D,z))
  change (∫ z, F z ∂weightMeasure n) ≤ _
  calc
    _ ≤ ∫ z, E.indicator (fun _ => 2 * (B.card:ℝ)) z ∂weightMeasure n := by
      apply integral_mono_of_nonneg
      · exact Filter.Eventually.of_forall (fun _ => Finset.sum_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => abs_nonneg _)
      · exact (integrable_const _).indicator hmE
      · apply Filter.Eventually.of_forall
        intro z
        have hc := block_cost ord v w i he (l,D,z)
        by_cases hz : z ∈ E
        · rw [Set.indicator_of_mem hz]
          rw [if_pos (show blockWinners ord v (l,D,z) i ≠ blockWinners ord w (l,D,z) i from hz)] at hc
          exact hc
        · rw [Set.indicator_of_notMem hz]
          rw [if_neg (show ¬ blockWinners ord v (l,D,z) i ≠ blockWinners ord w (l,D,z) i from hz)] at hc
          exact hc
    _ ≤ _ := by
      rw [integral_indicator_const _ hmE,smul_eq_mul]
      apply le_trans (mul_le_mul_of_nonneg_right (hh.trans (mul_le_mul_of_nonneg_left
        (ENNReal.toReal_mono hδ hld) (by positivity))) (by positivity : 0 ≤ 2*(B.card:ℝ)))
      unfold B τ; exact le_of_eq (by ring)

private theorem lemma_5_8 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) :
    ∑ l : Fin (blockLevel m + 1), levelProb (blockLevel m) l.val * ((2 : ℝ) ^ l.val)⁻¹ = phiM m ∧
    IsLipschitz ((randomBlock ord : Mechanism n m (BlockSeed n m)).law (blockMeasure n m))
      (15 * (m : ℝ) / (8 * (1 / 2 * Real.log 2)) * phiM m) ∧
    15 * (m : ℝ) / (8 * (1 / 2 * Real.log 2)) * phiM m = 15 * phiM m / (4 * Real.log 2) * (m : ℝ) ∧
    15 * phiM m / (4 * Real.log 2) * (m : ℝ) < 6 * (m : ℝ) := by
  have hs := phi_sum m
  have hphi : 0 ≤ phiM m := by
    rw [←hs]; exact Finset.sum_nonneg fun l _ => mul_nonneg (level_nn _ _) (by positivity)
  have hphi' : phiM m ≤ 1 := by
    rw [←hs]
    apply le_trans _ (le_of_eq (level_sum (blockLevel m)))
    apply Finset.sum_le_sum; intro l _
    apply mul_le_of_le_one_right (level_nn _ _)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
  have ht : tauOf (1/2) = 1/2 * Real.log 2 := by
    rw [tauOf,show (1:ℝ)-1/2=2⁻¹ by norm_num,Real.log_inv]
    ring
  have hp := Real.log_pos (by norm_num : (1:ℝ) < 2)
  refine ⟨hs,?_,by ring,?_⟩
  · let M := (randomBlock ord : Mechanism n m (BlockSeed n m))
    let μ := blockMeasure n m
    have hmec := (lemma_5_7 hm ord).1
    have hlaw : ∀ v, IsProfile v → IsLaw (M.law μ v) := fun v hv => law_valid μ M (hmec v hv)
    apply lemma_2_8_part_3 _ hlaw _ (by positivity)
    intro i v w hv hw he hδ
    let C := 15 / (8 * tauOf (1/2)) * (deltaI v w i).toReal
    let F := fun ω => l1Dist (M.alloc v ω) (M.alloc w ω)
    let A := fun ω => (M.alloc v ω,M.alloc w ω)
    have ha : Measurable A := (hmec v hv).prodMk (hmec w hw)
    have hcost := measurable_of_finite (fun p : Alloc n m × Alloc n m => l1Dist p.1 p.2)
    have hi : Integrable F μ := (integrable_map_measure hcost.aestronglyMeasurable ha.aemeasurable).mp
      Integrable.of_finite
    have hj : ∀ l, Integrable (fun p : Assign n m × (Fin n → ℝ) => F (l,p))
        ((uniformOn Set.univ).prod (weightMeasure n)) := by
      intro l
      have hg : Measurable (fun p : Assign n m × (Fin n → ℝ) => A (l,p)) := ha.comp measurable_prodMk_left
      exact (integrable_map_measure hcost.aestronglyMeasurable hg.aemeasurable).mp Integrable.of_finite
    apply le_trans (joint_cost (μ := μ) _ _ (hmec v hv) (hmec w hw))
    change (∫ ω, F ω ∂μ) ≤ _
    rw [block_integral _ hi hj]
    have hpt : ∀ l : Level m, avg (fun D : Assign n m => ∫ z, F (l,D,z) ∂weightMeasure n) ≤
        C * ((m:ℝ) * ((2:ℝ)^l.val)⁻¹) := by
      intro l
      rw [←block_size_avg l i,← avg_mul]
      exact avg_mono (fun D => block_conditional ord v w hv hw i he hδ l D)
    apply le_trans (Finset.sum_le_sum (fun l _ => mul_le_mul_of_nonneg_left (hpt l) (level_nn _ _)))
    calc
      _ = C * (m:ℝ) * (∑ l : Level m, levelProb (blockLevel m) l.val * ((2:ℝ)^l.val)⁻¹) := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
      _ ≤ _ := by rw [hs];unfold C;rw [ht];exact le_of_eq (by ring)
  · have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
    apply mul_lt_mul_of_pos_right _ hm'
    apply (div_lt_iff₀ (by positivity : 0 < 4 * Real.log 2)).mpr
    linarith [Real.log_two_gt_d9]
private theorem hit_prob {A I : Type} [Fintype A] [Nonempty A] (H : Finset I) (E : I → A → ℝ)
    (w : I → ℝ) (Y : A → ℝ) (hy : ∀ a, Y a = 0 ∨ Y a = 1)
    (he : ∀ i ∈ H, ∀ a, E i a = 0 ∨ (E i a = 1 ∧ Y a = 1))
    (hw : ∀ i ∈ H, avg (E i) = w i) (hp : ∀ i ∈ H, ∀ j ∈ H, i ≠ j →
      avg (fun a => E i a * E j a) = w i * w j) (hs : 1 ≤ ∑ i ∈ H, w i) : 1/2 ≤ avg Y := by
  classical
  let X := fun a => ∑ i ∈ H, E i a
  let s := ∑ i ∈ H, w i
  have hx : avg X = s := (avg_sum H E).trans (Finset.sum_congr rfl hw)
  have hw0 : ∀ i ∈ H, 0 ≤ w i := by
    intro i hi
    rw [←hw i hi, ← avg_const (A := A) 0]
    apply avg_mono; intro a
    rcases he i hi a with h|⟨h,_⟩ <;> rw [h] <;> norm_num
  have h2 : avg (fun a => X a * X a) ≤ s*s+s := by
    have hex : (fun a => X a * X a) = fun a => ∑ i ∈ H, ∑ j ∈ H, E i a * E j a := by
      funext a; unfold X; rw [Finset.sum_mul]; simp only [Finset.mul_sum]
    rw [hex,avg_sum H (fun i a => ∑ j ∈ H, E i a * E j a)]
    unfold s
    rw [Finset.sum_mul,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro i hi
    rw [avg_sum H (fun j a => E i a * E j a), Finset.mul_sum]
    have hd : ∑ j ∈ H, (if i = j then w i else (0:ℝ)) = w i := by simp [hi]
    apply le_trans _ (le_of_eq (congrArg (fun t => (∑ j ∈ H, w i * w j)+t) hd))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro j hj
    by_cases hij : i = j
    · subst j
      have heq : (fun a => E i a * E i a) = E i := by
        funext a; rcases he i hi a with h|⟨h,_⟩ <;> simp [h]
      rw [heq,hw _ hi,if_pos rfl]
      nlinarith
    · rw [hp _ hi _ hj hij,if_neg hij,add_zero]
  have hpt : avg (fun a => (2*(s+1))*X a) ≤ avg (fun a => X a * X a + (s+1)^2 * Y a) := by
    apply avg_mono; intro a
    rcases hy a with hy'|hy'
    · have hz : X a = 0 := by
        apply Finset.sum_eq_zero
        intro i hi; exact (he i hi a).resolve_right fun h => zero_ne_one (hy'.symm.trans h.2)
      simp [hz,hy']
    · rw [hy']; nlinarith [sq_nonneg (X a - (s+1))]
  rw [avg_mul, hx, avg_add (fun a => X a * X a) (fun a => (s+1)^2 * Y a), avg_mul] at hpt
  change 1 ≤ s at hs
  apply le_of_mul_le_mul_left _ (show 0 < (s+1)^2 by positivity)
  nlinarith [sq_nonneg (s-1)]

private theorem covering_log {m h : ℕ} (hh : 1 ≤ h) (hm : h ≤ m) {l : ℕ}
    (hl : (l:ℝ) < (h:ℝ) * Real.log ((m:ℝ)+1) / (2*m)) :
    ((m:ℝ) / h + 1) * Real.log ((2:ℝ)^l) ≤ Real.log h := by
  have hh' : (1:ℝ) ≤ h := by exact_mod_cast hh
  have hm' : (h:ℝ) ≤ m := by exact_mod_cast hm
  have hp : (0:ℝ) < h := by linarith
  have hmp : (0:ℝ) < m := by linarith
  by_cases hz : l=0
  · simp [hz,Real.log_nonneg hh']
  have hℓ : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  let r := (m:ℝ)/h
  let x := Real.log ((m:ℝ)+1)
  have hr : 1 ≤ r := (one_le_div hp).mpr hm'
  have hxr : 2*r*l < x := by
    unfold r x
    rw [lt_div_iff₀ (by positivity)] at hl
    field_simp
    linarith
  have hlog : x ≤ m := by
    unfold x
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < (m:ℝ)+1)]
  have hh2 : (2:ℝ) ≤ h := by
    by_contra! hlt
    have hx : h < 2 := by exact_mod_cast hlt
    have h1 : h = 1 := by omega
    unfold r at hxr
    rw [h1,Nat.cast_one,div_one] at hxr
    nlinarith
  have hsub : x - Real.log h ≤ r-1/2 := by
    have hu := Real.log_le_sub_one_of_pos (show 0 < ((m:ℝ)+1)/h by positivity)
    rw [Real.log_div (by positivity) hp.ne',add_div] at hu
    have hdiv : 1/(h:ℝ) ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) hh2
    unfold x r; linarith
  rw [Real.log_pow]
  have hmul : (r+1) * (l * Real.log 2) ≤ (r+1) * (l * (3/4:ℝ)) := by
    have h2 : Real.log 2 ≤ 3/4 := by linarith [Real.log_two_lt_d9]
    gcongr
  change (r+1) * (l * Real.log 2) ≤ _
  apply hmul.trans
  nlinarith [mul_nonneg (show 0 ≤ 5*r-3 by linarith) (sub_nonneg.mpr hℓ)]

private theorem sum_hit {n m : ℕ} (H : Finset (Fin n)) (hH : H.Nonempty) (S : Alloc n m)
    (hm : ∑ i ∈ H, (S.1 i).card ≤ m) (l : ℕ)
    (hc : ((m:ℝ) / H.card + 1) * Real.log ((2:ℝ)^l) ≤ Real.log H.card) :
    1 ≤ ∑ i ∈ H, (((2:ℝ)^l)⁻¹)^((S.1 i).card+1) := by
  have hp : 0 < (H.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hH
  let r := (m:ℝ) / H.card
  let x := Real.log ((2:ℝ)^l)
  have hx : 0 ≤ x := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hpt : ∀ i ∈ H, 1 + (r - (S.1 i).card) * x ≤
      (H.card:ℝ) * (((2:ℝ)^l)⁻¹)^((S.1 i).card+1) := by
    intro i _
    let c := (S.1 i).card
    have ha : (r - c) * x ≤ Real.log H.card + (c+1 : ℝ) * (-x) := by
      change (r + 1) * x ≤ _ at hc
      linarith
    have he := (Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr ha)
    rw [Real.exp_add,Real.exp_log hp,← Nat.cast_one (R := ℝ),← Nat.cast_add,Real.exp_nat_mul,
      Real.exp_neg,Real.exp_log (by positivity : 0 < (2:ℝ)^l)] at he
    rw [add_comm]
    rw [Nat.cast_one] at he
    exact he
  have hs := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,mul_one,← Finset.sum_mul,
    Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,← Nat.cast_sum,← Finset.mul_sum] at hs
  have he : (H.card:ℝ)*r = m := by unfold r; field_simp
  rw [he] at hs
  apply le_of_mul_le_mul_left _ hp
  have hh : ((∑ i ∈ H, (S.1 i).card : ℕ) : ℝ) ≤ m := by exact_mod_cast hm
  linarith [mul_nonneg (sub_nonneg.mpr hh) hx]

private noncomputable def atLeast {n m : ℕ} (v : Profile n m) (l : Level m) (b : ℕ) (t : ℝ)
    (D : Assign n m) := if t ≤ blockValue v (seed l D) b then (1 : ℝ) else 0

private theorem single_block {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (t : ℝ) (ht : 0 < t)
    (S : Alloc n m) (H : Finset (Fin n)) (hH : ∀ i ∈ H, t ≤ v i (S.1 i)) (l : Level m)
    {b : ℕ} (hb : b < 2^l.val) (hs : 1 ≤ ∑ i ∈ H, (((2:ℝ)^l.val)⁻¹)^((S.1 i).card+1)) :
    1/2 ≤ avg (atLeast v l b t) := by
  let E := fun (i : Fin n) (D : Assign n m) => if S.1 i ⊆ itemBlock (seed l D) b ∧
    bidderBlock (seed l D) i = b then (1:ℝ) else 0
  let w := fun i => (((2:ℝ)^l.val)⁻¹)^((S.1 i).card+1)
  apply hit_prob H E w _ _ _ _ _ hs
  · intro D; unfold atLeast; split <;> simp
  · intro i hi D
    unfold E
    split
    · next h =>
        right
        refine ⟨rfl,if_pos ?_⟩
        let ω := seed l D
        have hn : (S.1 i).Nonempty := by
          by_contra! hz
          have hu := hH i hi
          rw [hz,(hv i).1] at hu
          linarith
        have hmem : i ∈ Finset.univ.filter (fun j => bidderBlock ω j = b) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2⟩
        rw [blockValue,dif_pos (show (itemBlock ω b).Nonempty ∧
            (Finset.univ.filter fun j => bidderBlock ω j = b).Nonempty from ⟨hn.mono h.1,i,hmem⟩)]
        exact ((hH i hi).trans ((hv i).2 _ _ h.1)).trans (Finset.le_sup' (fun j => v j (itemBlock ω b)) hmem)
    · exact Or.inl rfl
  · intro i _
    simpa [E,w] using prob_both (n := n) l hb (S.1 i) {i}
  · intro i _ j _ hij
    have he : (fun D => E i D * E j D) = (fun D : Assign n m => if S.1 i ∪ S.1 j ⊆ itemBlock (seed l D) b ∧
        (∀ a ∈ ({i,j} : Finset (Fin n)), bidderBlock (seed l D) a = b) then (1:ℝ) else 0) := by
      funext D
      have hcond : (S.1 i ∪ S.1 j ⊆ itemBlock (seed l D) b ∧
          ∀ a ∈ ({i,j} : Finset (Fin n)), bidderBlock (seed l D) a = b) ↔
          (S.1 i ⊆ itemBlock (seed l D) b ∧ bidderBlock (seed l D) i = b) ∧
          (S.1 j ⊆ itemBlock (seed l D) b ∧ bidderBlock (seed l D) j = b) := by
        simp [Finset.union_subset_iff,and_assoc,and_left_comm,and_comm]
      rw [if_congr hcond rfl rfl]
      unfold E
      split_ifs <;> simp_all only [zero_mul,one_mul,mul_one,mul_zero,if_false,if_true] <;> tauto
    rw [he,prob_both l hb,Finset.card_union_of_disjoint (S.2 i j hij),
        Finset.card_insert_of_notMem (by simp [hij] : i ∉ ({j} : Finset (Fin n))), Finset.card_singleton]
    unfold w
    rw [←pow_add]
    congr 1; omega

private theorem level_hits {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (S : Alloc n m)
    (t : ℝ) (ht : 0 < t) (H : Finset (Fin n)) (hH : H.Nonempty) (hh : ∀ i ∈ H, t ≤ v i (S.1 i))
    (hcard : H.card ≤ m) (l : Level m) (hl : (l.val:ℝ) < H.card * Real.log ((m:ℝ)+1) / (2*m)) :
    1/4 ≤ levelProb (blockLevel m) l.val * avg (fun D : Assign n m => (blockCountAbove v (seed l D) t : ℝ)) := by
  have hs : ∑ i ∈ H, (S.1 i).card ≤ m := (Finset.sum_le_sum_of_subset (Finset.subset_univ H)).trans (size_cap S)
  have hc := sum_hit H hH S hs l.val (covering_log (Finset.card_pos.mpr hH) hcard hl)
  have h₁ : (2:ℝ)^l.val * (1/2) ≤ avg (fun D : Assign n m => (blockCountAbove v (seed l D) t : ℝ)) := by
    have he : (fun D : Assign n m => (blockCountAbove v (seed l D) t : ℝ)) =
        (fun D => ∑ b ∈ Finset.range (2 ^ l.val), atLeast v l b t D) := by
      funext D
      exact Finset.natCast_card_filter (fun b => t ≤ blockValue v (seed l D) b) _
    rw [he,avg_sum _ (fun b D => atLeast v l b t D)]
    have hle := Finset.sum_le_sum (s := Finset.range (2 ^ l.val)) (fun b hb =>
      single_block v hv t ht S H hh l (Finset.mem_range.mp hb) hc)
    simpa using hle
  have h₂ : (1:ℝ)/2^(l.val+1) ≤ levelProb (blockLevel m) l.val := by
    rw [level_simple]; apply le_add_of_nonneg_left; split <;> positivity
  apply le_trans _ (mul_le_mul h₂ h₁ (by positivity) (level_nn _ _))
  rw [pow_succ]
  exact le_of_eq (by field_simp;ring)

private theorem claim_5_11 {n m : ℕ} (hm : 1 ≤ m) (v : Profile n m) (hv : IsProfile v) (Sstar : Alloc n m)
    (hS : welfare v Sstar.1 = opt v) (t : ℝ) (ht : 0 < t) :
    Integrable (fun ω => (blockCountAbove v ω t : ℝ)) (blockMeasure n m) ∧
      Real.log ((m : ℝ) + 1) / (8 * (m : ℝ)) *
          ((Finset.univ.filter fun i => t ≤ v i (Sstar.1 i)).card : ℝ) ≤
        ∫ ω, (blockCountAbove v ω t : ℝ) ∂(blockMeasure n m) := by
  let H := Finset.univ.filter fun i => t ≤ v i (Sstar.1 i)
  let x := (H.card:ℝ) * Real.log ((m:ℝ)+1) / (2*m)
  let f := fun l (D : Assign n m) => (blockCountAbove v (seed l D) t : ℝ)
  have h := block_discrete f
  refine ⟨h.1,?_⟩
  apply le_trans _ (le_of_eq h.2.symm)
  have hnn : ∀ l, 0 ≤ levelProb (blockLevel m) l.val * avg (f l) := by
    intro l
    apply mul_nonneg (level_nn _ _)
    unfold f avg
    positivity
  by_cases hH : H.Nonempty
  · have hh : ∀ i ∈ H, t ≤ v i (Sstar.1 i) := fun _ hi => (Finset.mem_filter.mp hi).2
    have hc : H.card ≤ m := by
      have hh' : ∑ _i ∈ H, (1 : ℕ) ≤ ∑ i ∈ H, (Sstar.1 i).card := by
        apply Finset.sum_le_sum; intro i hi
        have hu := hh i hi
        by_contra! hn
        have hz := Finset.card_eq_zero.mp (show (Sstar.1 i).card = 0 by omega)
        rw [hz,(hv i).1] at hu
        linarith
      simp at hh'
      exact hh'.trans ((Finset.sum_le_sum_of_subset (Finset.subset_univ H)).trans (size_cap Sstar))
    have hlog : Real.log ((m:ℝ)+1) ≤ (blockLevel m : ℝ)+1 := by
      have hp : m+1 ≤ 2^(blockLevel m+1) := Nat.lt_pow_succ_log_self (by decide) m
      have hu := Real.log_le_log (by positivity : 0 < (m:ℝ)+1)
        (show (m:ℝ)+1 ≤ (2:ℝ)^(blockLevel m+1) by exact_mod_cast hp)
      rw [Real.log_pow,Nat.cast_add,Nat.cast_one] at hu
      nlinarith [Real.log_two_lt_d9, Nat.cast_nonneg (α := ℝ) (blockLevel m)]
    have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
    have hx : ⌈x⌉₊ ≤ blockLevel m + 1 := by
      apply Nat.ceil_le.mpr
      rw [Nat.cast_add,Nat.cast_one]
      apply (div_le_iff₀ (by positivity : 0 < 2*(m:ℝ))).mpr
      have hc' : (H.card:ℝ) ≤ m := by exact_mod_cast hc
      nlinarith [mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg (α := ℝ) H.card),
        mul_le_mul_of_nonneg_right hc' (show 0 ≤ (blockLevel m:ℝ)+1 by positivity)]
    let g := fun (l : ℕ) => if h : l < blockLevel m+1 then
      levelProb (blockLevel m) l * avg (f ⟨l,h⟩) else 0
    have he : (∑ l : Level m, levelProb (blockLevel m) l.val * avg (f l)) =
        ∑ l ∈ Finset.range (blockLevel m+1), g l := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl; intro l _
      simp only [g,dif_pos l.isLt]
    rw [he]
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := g) (Finset.range_mono hx)
      (by intro l hl _; unfold g; rw [dif_pos (Finset.mem_range.mp hl)]; exact hnn ⟨l,Finset.mem_range.mp hl⟩))
    have hh' : ∑ _l ∈ Finset.range ⌈x⌉₊, (1:ℝ)/4 ≤ ∑ l ∈ Finset.range ⌈x⌉₊, g l := by
      apply Finset.sum_le_sum
      intro l hl
      have hl' := Finset.mem_range.mp hl
      have hlt := lt_of_lt_of_le hl' hx
      rw [show g l = _ from dif_pos hlt]
      exact level_hits v hv Sstar t ht H hH hh hc ⟨l,hlt⟩ (Nat.lt_ceil.mp hl')
    rw [Finset.sum_const, Finset.card_range,nsmul_eq_mul] at hh'
    apply le_trans _ hh'
    apply le_trans _ (mul_le_mul_of_nonneg_right (Nat.le_ceil x) (by norm_num : 0 ≤ (1:ℝ)/4))
    unfold x H
    exact le_of_eq (by ring)
  · have hz : H.card = 0 := Finset.card_eq_zero.mpr (Finset.not_nonempty_iff_eq_empty.mp hH)
    change _ * (H.card:ℝ) ≤ _
    rw [hz,Nat.cast_zero,mul_zero]
    exact Finset.sum_nonneg fun l _ => hnn l
open LipStableCA

open ComplementFreeCA.CFRounding

private theorem observation_5_10 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (hv : IsProfile v) (ω : BlockSeed n m) (hω : ∀ i, ω.2.2 i ∈ Set.Icc (-1 : ℝ) 1) :
    1 / 2 * ∑ b ∈ Finset.range (blockCount ω), blockValue v ω b ≤
      welfare v ((randomBlock ord : Mechanism n m (BlockSeed n m)).alloc v ω).1 := by
  let R := (randomBlock ord : Mechanism n m (BlockSeed n m)).alloc v ω
  let f := fun i => v i (R.1 i)
  have hnn : ∀ i B, 0 ≤ v i B := by
    intro i B
    have h := (hv i).2 ∅ B (Finset.empty_subset _)
    rwa [(hv i).1] at h
  have ht : ∀ b, 1/2 * blockValue v ω b ≤ ∑ i, if bidderBlock ω i = b then f i else 0 := by
    intro b
    unfold blockValue
    split
    · next h =>
        let J := Finset.univ.filter fun i => bidderBlock ω i = b
        let Q := fun _ : Fin n => itemBlock ω b
        let V := fun i => v i (itemBlock ω b)
        let W := winnerSet ord Q J (tauOf (1/2)) ω.2.2 V
        obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image J V h.2
        have he : J.sup' h.2 V = V a := le_antisymm (by apply Finset.sup'_le; exact hmax) (Finset.le_sup' V ha)
        have hfeas : {a} ∈ feasibleFamily Q J := by simp [feasibleFamily,ha]
        have hw : 1/2 * V a ≤ ∑ i ∈ W, V i := by
          simpa only [Finset.sum_singleton,show (1:ℝ)-1/2=1/2 by norm_num] using
            weighted_guarantee ord Q J (show (0 : ℝ)<1/2 by norm_num) (by norm_num) ω.2.2 hω V (fun i => hnn i _) _ hfeas
        change 1/2 * J.sup' h.2 V ≤ _
        rw [he,← Finset.sum_filter]
        apply hw.trans
        have hs : W ⊆ J := Finset.mem_powerset.mp (Finset.mem_filter.mp (winner_spec ord Q J (tauOf (1/2)) ω.2.2 V).1).1
        apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (f := f) hs (fun i _ _ => hnn i _))
        apply Finset.sum_le_sum
        intro i hi
        have hb := (Finset.mem_filter.mp (hs hi)).2
        have ho : blockOffer ω i = itemBlock ω b := by rw [blockOffer,hb]
        have hj : blockParticipants ω i = J := by rw [blockParticipants,hb]
        have hwin : i ∈ blockWinners ord v ω i := by rw [blockWinners,ho,hj]; exact hi
        unfold f R
        rw [rb_rule,if_pos ⟨by rw [ho]; exact h.1,hwin⟩,ho]
    · rw [mul_zero]
      apply Finset.sum_nonneg; intro i _
      split; exact hnn _ _; exact le_rfl
  rw [Finset.mul_sum]
  apply le_trans (Finset.sum_le_sum (fun b _ => ht b))
  rw [Finset.sum_comm]
  have hi : ∀ i, bidderBlock ω i < blockCount ω := fun i => Nat.mod_lt _ (by unfold blockCount; positivity)
  simp only [Finset.sum_ite_eq,Finset.mem_range,hi,if_true]
  exact le_rfl

private def expectation (f : ℝ → ℝ) (x : ℝ) := Integrable f volume ∧ (∫ t, f t) = x

private theorem layer {x : ℝ} (hx : 0 ≤ x) : expectation (fun t => if 0 < t ∧ t ≤ x then 1 else 0) x := by
  have hi : Integrable ((Set.Ioc 0 x).indicator (fun _ => (1:ℝ))) volume :=
    (integrable_indicator_iff measurableSet_Ioc).mpr (integrableOn_const (by simp [Real.volume_Ioc]))
  have he : (fun t => if 0 < t ∧ t ≤ x then (1:ℝ) else 0) =
      (Set.Ioc 0 x).indicator (fun _ => (1:ℝ)) := by
    funext t; simp [Set.indicator,Set.mem_Ioc]
  rw [he]
  refine ⟨hi,?_⟩
  rw [integral_indicator_const _ measurableSet_Ioc,smul_eq_mul,mul_one,measureReal_def,
    Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hx]

private theorem layer_sum {A : Type} (s : Finset A) (f : A → ℝ → ℝ) (v : A → ℝ)
    (h : ∀ a ∈ s, expectation (f a) (v a)) :
    expectation (fun t => ∑ a ∈ s, f a t) (∑ a ∈ s, v a) := by
  have hi := fun a ha => (h a ha).1
  refine ⟨integrable_finsetSum _ hi,?_⟩
  rw [integral_finsetSum _ hi]
  exact Finset.sum_congr rfl fun a ha => (h a ha).2

private theorem layer_mul {f : ℝ → ℝ} {x : ℝ} (c : ℝ) (h : expectation f x) :
    expectation (fun t => c * f t) (c*x) := by
  exact ⟨h.1.const_mul _,by rw [integral_const_mul,h.2]⟩

private theorem layer_avg {A : Type} [Fintype A] (f : A → ℝ → ℝ) (v : A → ℝ)
    (h : ∀ a, expectation (f a) (v a)) :
    expectation (fun t => avg (fun a => f a t)) (avg v) :=
  layer_mul _ (layer_sum _ f v (fun a _ => h a))

private theorem block_nonneg {n m : ℕ} {v : Profile n m} (hv : IsProfile v) (ω : BlockSeed n m) (b : ℕ) :
    0 ≤ blockValue v ω b := by
  unfold blockValue
  split
  · next h =>
      obtain ⟨i,hi⟩ := h.2
      have hn := (hv i).2 ∅ (itemBlock ω b) (Finset.empty_subset _)
      rw [(hv i).1] at hn
      exact hn.trans (Finset.le_sup' (fun i => v i (itemBlock ω b)) hi)
  · exact le_rfl

private theorem level_total {n m : ℕ} (hm : 1 ≤ m) (v : Profile n m) (hv : IsProfile v) :
    Real.log ((m:ℝ)+1)/(8*m) * opt v ≤
      ∑ l : Level m, levelProb (blockLevel m) l.val * avg (fun D : Assign n m =>
      ∑ b ∈ Finset.range (blockCount (seed l D)), blockValue v (seed l D) b) := by
  obtain ⟨S,_,hs⟩ := Finset.exists_max_image Finset.univ (fun S : Alloc n m => welfare v S.1) Finset.univ_nonempty
  have ho : welfare v S.1 = opt v := le_antisymm (Finset.le_sup' (fun T : Alloc n m => welfare v T.1)
    (Finset.mem_univ S)) (by apply Finset.sup'_le; exact hs)
  let F := fun (i : Fin n) (t : ℝ) => if 0 < t ∧ t ≤ v i (S.1 i) then (1:ℝ) else 0
  let G := fun (l : Level m) (D : Assign n m) (t : ℝ) =>
    ∑ b ∈ Finset.range (blockCount (seed l D)), if 0 < t ∧ t ≤ blockValue v (seed l D) b then (1:ℝ) else 0
  let V := fun (l : Level m) (D : Assign n m) =>
    ∑ b ∈ Finset.range (blockCount (seed l D)), blockValue v (seed l D) b
  let c := Real.log ((m:ℝ)+1)/(8*m)
  have hl : expectation (fun t => c * ∑ i, F i t) (c * opt v) := by
    rw [←ho]
    apply layer_mul
    apply layer_sum Finset.univ F (fun i => v i (S.1 i))
    intro i _
    have hn := (hv i).2 ∅ (S.1 i) (Finset.empty_subset _)
    rw [(hv i).1] at hn
    exact layer hn
  have hr : expectation (fun t => ∑ l : Level m, levelProb (blockLevel m) l.val * avg (fun D => G l D t))
      (∑ l : Level m, levelProb (blockLevel m) l.val * avg (V l)) := by
    apply layer_sum _ (fun l t => levelProb (blockLevel m) l.val * avg (fun D => G l D t)) _
    intro l _
    apply layer_mul
    apply layer_avg (G l) (V l)
    intro D
    exact layer_sum _ (fun b t => if 0 < t ∧ t ≤ blockValue v (seed l D) b then (1:ℝ) else 0)
      (blockValue v (seed l D)) (fun b _ => layer (block_nonneg hv _ _))
  apply le_trans (le_of_eq hl.2.symm)
  apply le_trans _ (le_of_eq hr.2)
  apply integral_mono hl.1 hr.1
  intro t
  by_cases ht : 0 < t
  · have h := (claim_5_11 hm v hv S ho t ht).2
    have he := (block_discrete (n := n) (m := m) (fun l D => (blockCountAbove v (seed l D) t : ℝ))).2
    exact (by simpa [F,G,c,ht,blockCountAbove] using h.trans_eq he)
  · simp [F,G,ht,avg]

private theorem weight_ae : ∀ᵐ z ∂weightLaw, z ∈ Set.Icc (-1:ℝ) 1 := by
  rw [ae_iff]
  change weightLaw (Set.Icc (-1:ℝ) 1)ᶜ = 0
  rw [weightLaw,withDensity_apply _ measurableSet_Icc.compl]
  apply setLIntegral_eq_zero measurableSet_Icc.compl
  intro z hz
  simp [weightDensity,show z ∉ Set.Icc (-1:ℝ) 1 from hz]

private theorem block_support (n m : ℕ) : ∀ᵐ ω ∂blockMeasure n m, ∀ i, ω.2.2 i ∈ Set.Icc (-1:ℝ) 1 := by
  have h : ∀ᵐ z ∂weightMeasure n, ∀ i, z i ∈ Set.Icc (-1:ℝ) 1 := by
    apply ae_all_iff.mpr; intro i
    exact (measurePreserving_eval (fun _ => weightLaw) i).quasiMeasurePreserving.ae weight_ae
  unfold blockMeasure
  exact Measure.quasiMeasurePreserving_snd.ae (Measure.quasiMeasurePreserving_snd.ae h)

private theorem lemma_5_9 {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Finset (Fin n))) (v : Profile n m)
    (hv : IsProfile v) :
    Real.log ((m : ℝ) + 1) / (16 * (m : ℝ)) * opt v ≤
      expectedWelfare v ((randomBlock ord : Mechanism n m (BlockSeed n m)).law (blockMeasure n m) v) := by
  let M := (randomBlock ord : Mechanism n m (BlockSeed n m))
  let μ := blockMeasure n m
  have hM := (lemma_5_7 hm ord).1 v hv
  have hf := law_int μ hM (fun S => welfare v S.1)
  let F := fun l (D : Assign n m) => ∑ b ∈ Finset.range (blockCount (seed l D)), blockValue v (seed l D) b
  obtain ⟨hi,ht⟩ := block_discrete F
  have hw : (∫ ω : BlockSeed n m, 1/2 * F ω.1 ω.2.1 ∂μ) ≤
      (∫ ω, welfare v (M.alloc v ω).1 ∂μ) := by
    apply integral_mono_ae (hi.const_mul _) hf
    filter_upwards [block_support n m] with ω hω
    exact observation_5_10 hm ord v hv ω hω
  rw [integral_const_mul,ht,law_integral μ M hM (fun S => welfare v S.1)] at hw
  apply le_trans _ hw
  apply le_trans _ (mul_le_mul_of_nonneg_left (level_total hm v hv) (by norm_num : (0:ℝ) ≤ 1/2))
  exact le_of_eq (by ring)
private theorem welfare_nonneg {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (S : Alloc n m) :
    0 ≤ welfare v S.1 := by
  apply Finset.sum_nonneg
  intro i _
  have h := (hv i).2 ∅ (S.1 i) (Finset.empty_subset _)
  rwa [(hv i).1] at h

private theorem opt_nonneg {n m : ℕ} (v : Profile n m) (hv : IsProfile v) : 0 ≤ opt v :=
  (welfare_nonneg v hv (Alloc.empty n m)).trans (Finset.le_sup' (f := fun S : Alloc n m => welfare v S.1)
    (Finset.mem_univ _))

private noncomputable def randomAll (n m : ℕ) : Mechanism n m (Fin n) where
  alloc _ i := Alloc.single i Finset.univ
  pay _ _ _ := 0

private theorem all_welfare {n m : ℕ} (v : Profile n m) (hv : IsProfile v) (i : Fin n) :
    welfare v (((randomAll n m).alloc v i).1) = v i Finset.univ := by
  rw [welfare, Finset.sum_eq_single i]
  · simp [randomAll, Alloc.single]
  · intro j _ hj
    simp only [randomAll, Alloc.single, if_neg hj]
    exact (hv j).1
  · simp

private theorem theorem_5_2 (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (M : Mechanism n m Ω),
      M.Measurable ∧ M.PayMeasurable ∧ M.IsUT μ ∧ M.IsExPostIR μ ∧
        IsApprox (M.law μ) (1 / (16 * ratioParam n m)) ∧ IsLipschitz (M.law μ) (6 * (m : ℝ)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hlog : 0 < Real.log ((m:ℝ)+1) := Real.log_pos (by linarith)
  rcases le_total (n:ℝ) ((m:ℝ)/Real.log ((m:ℝ)+1)) with h|h
  · letI : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
    let M := randomAll n m
    let μ := uniformOn (Set.univ : Set (Fin n))
    have hmeas : M.Measurable := fun _ _ => measurable_of_finite _
    refine ⟨Fin n,inferInstance,μ,inferInstance,M,hmeas,fun _ _ _ => measurable_of_finite _,?_,?_,?_,?_⟩
    · exact Filter.Eventually.of_forall (fun ω i v u hv hu => le_rfl)
    · intro v hv i
      apply Filter.Eventually.of_forall
      intro ω
      have hx := (hv i).2 ∅ ((M.alloc v ω).1 i) (Finset.empty_subset _)
      rw [(hv i).1] at hx
      exact sub_nonneg.mpr hx
    · intro v hv
      have ho : opt v ≤ ∑ i, v i Finset.univ := by
        apply Finset.sup'_le; intro S _
        exact Finset.sum_le_sum fun i _ => (hv i).2 _ _ (Finset.subset_univ _)
      rw [ratioParam,min_eq_left h, expectedWelfare,← law_integral μ M (hmeas v hv) (fun T => welfare v T.1)]
      unfold μ M
      rw [avg_eq]
      simp only [avg,Fintype.card_fin,all_welfare v hv]
      apply mul_le_mul _ ho (opt_nonneg v hv) (by positivity)
      exact one_div_le_one_div_of_le hn' (by linarith) |>.trans_eq (one_div _)
    · intro v w hv hw _
      have he : M.law μ v = M.law μ w := rfl
      rw [he]
      exact (emd_diag (law_valid μ M (hmeas w hw))).trans (by positivity)
  · let ord : LinearOrder (Finset (Fin n)) := LinearOrder.lift' (Fintype.equivFin _) (Fintype.equivFin _).injective
    obtain ⟨ha,hp,hu,hir⟩ := lemma_5_7 hm ord
    refine ⟨BlockSeed n m,inferInstance,blockMeasure n m,inferInstance,randomBlock ord,ha,hp,hu,hir,?_,?_⟩
    · intro v hv
      rw [ratioParam,min_eq_right h]
      rw [show 1/(16*((m:ℝ)/Real.log (m+1:ℝ))) = Real.log (m+1:ℝ)/(16*m) by field_simp]
      exact lemma_5_9 hm ord v hv
    · intro v w hv hw hf
      obtain ⟨_,hl,he,hc⟩ := lemma_5_8 hm ord
      apply (hl _ _ hv hw hf).trans
      rw [he]
      exact mul_le_mul_of_nonneg_right hc.le ENNReal.toReal_nonneg

end BlockAuction

theorem solution :
    (∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m → ∀ ϵ : ℝ, 0 < ϵ → ϵ < 1 →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (M : Mechanism n m Ω),
        M.Measurable ∧ M.PayMeasurable ∧ M.IsTIE μ ∧ M.IsExPostIR μ ∧
          IsApprox (M.law μ) (1 - ϵ) ∧ IsLipschitz (M.law μ) (C * (m : ℝ) ^ 2 / ϵ)) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ (n m : ℕ), 2 ≤ n → 32 ≤ m → ∀ ϵ : ℝ, 0 < ϵ → ϵ ≤ 1 / 16 →
      ∀ P : Profile n m → Alloc n m → ℝ, (∀ v, IsProfile v → IsLaw (P v)) → IsApprox P (1 - ϵ) →
        ∀ K : ℝ, IsLipschitz P K → c * (m : ℝ) ^ 2 / ϵ ≤ K) ∧
    (∃ C : ℝ, 0 < C ∧ ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∀ (Ω : Type u) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
        (M : Mechanism n m Ω), M.Measurable → M.IsUT μ → (∃ K, IsLipschitz (M.law μ) K) →
          ∀ α : ℝ, IsApprox (M.law μ) α → α ≤ C / ratioParam n m) ∧
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ (n m : ℕ), 1 ≤ n → 1 ≤ m →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ) (M : Mechanism n m Ω),
        M.Measurable ∧ M.PayMeasurable ∧ M.IsUT μ ∧ M.IsExPostIR μ ∧
          IsApprox (M.law μ) (c / ratioParam n m) ∧ IsLipschitz (M.law μ) (C * (m : ℝ))) := by
  refine ⟨⟨4, by norm_num, DiscountAuction.theorem_4_11⟩,
    ⟨entropyGap/1152, by linarith [Packing.gap_lower], ?_⟩,
    ⟨48, by norm_num, ?_⟩, ⟨1/16, 6, by norm_num, by norm_num, ?_⟩⟩
  · intro n m hn hm ϵ h0 h1 P hP happ K hK
    apply le_trans _ (Packing.lower_bound_every_n n m hn hm ϵ h0 h1 P hP happ K hK)
    exact le_of_eq (by ring)
  · intro n m hn hm Ω inst μ hμ M hM hUT hLip α hα
    exact @Rigidity.theorem_5_1 n m hn hm Ω inst μ hμ M hM hUT hLip α hα
  · intro n m hn hm
    rw [show (1:ℝ)/16/ratioParam n m = 1 / (16 * ratioParam n m) by ring]
    exact BlockAuction.theorem_5_2 n m hn hm
