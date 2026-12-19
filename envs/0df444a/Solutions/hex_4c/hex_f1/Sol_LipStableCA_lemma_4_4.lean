-- Prove2me | solution 1 for LipStableCA.lemma_4_4
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:32:58.824624+00:00
-- url     : https://prove2.me/submissions/ceb696f9-75cd-4606-bdc8-edf2d7fce709

import Definitions.hex_32.hex_42.Def_LipStableCA_randomDiscount
open MeasureTheory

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

theorem solution {n m : ℕ} (hm : 1 ≤ m) (ord : LinearOrder (Alloc n m)) {ϵ : ℝ} (h0 : 0 < ϵ)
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
