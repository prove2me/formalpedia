-- Prove2me | solution 1 for LipStableCA.claim_4_9
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:33:00.902215+00:00
-- url     : https://prove2.me/submissions/7a23b95f-0dcf-4e36-b393-416ba88d6557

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

theorem solution {n m : ℕ} (hm : 1 ≤ m) {ϵ : ℝ} (h0 : 0 < ϵ) (h1 : ϵ < 1) (h : Fin n)
    (B : Finset (Fin m)) (hB : B ≠ ∅) (b η : ℝ) (hη : 0 ≤ η) :
    (discountMeasure n m).real {U | b ≤ discount ϵ U h B ∧ discount ϵ U h B ≤ Real.exp η * b} ≤
      (m : ℝ) / ϵ * η * ((discountMeasure n m).real {U | b < discount ϵ U h B}) ^ (1 - 1 / (m : ℝ)) := by
  have he := real_coord ϵ h hB (Set.Icc b (Real.exp η * b)) measurableSet_Icc
  have he' := real_coord ϵ h hB (Set.Ioi b) measurableSet_Ioi
  change (discountMeasure n m).real ((fun U => discount ϵ U h B) ⁻¹' Set.Icc b (Real.exp η * b)) ≤
    (m : ℝ) / ϵ * η * ((discountMeasure n m).real ((fun U => discount ϵ U h B) ⁻¹' Set.Ioi b)) ^ (1 - 1 / (m : ℝ))
  rw [he,he']
  exact ra_window hm h0 b η hη
