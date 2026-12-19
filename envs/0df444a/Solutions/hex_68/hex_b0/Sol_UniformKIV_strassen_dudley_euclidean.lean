-- Prove2me | solution 1 for UniformKIV.strassen_dudley_euclidean
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:05:48.487015+00:00
-- url     : https://prove2.me/submissions/36d588d3-2615-4827-aa4b-d1657e91e6d9

import Mathlib
import Theorems.hex_81.hex_15.Thm_Hall_fractional_supply_demand

namespace UniformKIV.SD

/-- Bipartite relation for the replicated Hall problem. -/
def hallRel {T : Type} (G : T → T → Prop) (k : T → ℕ) (D : ℕ) :
    ((Σ s : T, Fin (k s)) ⊕ Fin D) → Option T → Prop
  | Sum.inl x, some t => G x.1 t
  | Sum.inl _, none => True
  | Sum.inr _, _ => True

/-- Residual product coupling: complete a sub-coupling `g` supported on `G`. -/
lemma residual_coupling {T : Type} [Fintype T] (p q : T → ℝ)
    (hps : ∑ t, p t = 1) (hqs : ∑ t, q t = 1) (G : T → T → Prop) [DecidableRel G]
    (g : T → T → ℝ) (hg0 : ∀ s t, 0 ≤ g s t) (hgG : ∀ s t, ¬ G s t → g s t = 0)
    (hrow : ∀ s, ∑ t, g s t ≤ p s) (hcol : ∀ t, ∑ s, g s t ≤ q t) :
    ∃ w : T → T → ℝ, (∀ s t, 0 ≤ w s t) ∧ (∀ s, ∑ t, w s t = p s) ∧ (∀ t, ∑ s, w s t = q t) ∧
      ∑ s, ∑ t, (if G s t then 0 else w s t) ≤ 1 - ∑ s, ∑ t, g s t := by
  set a : T → ℝ := fun s => p s - ∑ t, g s t with ha
  set b : T → ℝ := fun t => q t - ∑ s, g s t with hb
  set ρ : ℝ := 1 - ∑ s, ∑ t, g s t with hρ
  have ha0 : ∀ s, 0 ≤ a s := fun s => by simp only [ha]; linarith [hrow s]
  have hb0 : ∀ t, 0 ≤ b t := fun t => by simp only [hb]; linarith [hcol t]
  have hasum : ∑ s, a s = ρ := by simp only [ha, hρ, Finset.sum_sub_distrib, hps]
  have hbsum : ∑ t, b t = ρ := by
    simp only [hb, hρ, Finset.sum_sub_distrib, hqs]; rw [Finset.sum_comm]
  have hρ0 : 0 ≤ ρ := hasum ▸ Finset.sum_nonneg (fun s _ => ha0 s)
  have haρ : ∀ s, a s * ρ / ρ = a s := by
    intro s
    rcases eq_or_lt_of_le hρ0 with h | h
    · have : a s = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => ha0 s)).1 (hasum.trans h.symm) s
          (Finset.mem_univ _)
      simp [this]
    · field_simp
  have hbρ : ∀ t, b t * ρ / ρ = b t := by
    intro t
    rcases eq_or_lt_of_le hρ0 with h | h
    · have : b t = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => hb0 t)).1 (hbsum.trans h.symm) t
          (Finset.mem_univ _)
      simp [this]
    · field_simp
  have hrowsum : ∀ s, ∑ t, a s * b t / ρ = a s := by
    intro s
    rw [← Finset.sum_div, ← Finset.mul_sum, hbsum, haρ]
  refine ⟨fun s t => g s t + a s * b t / ρ, ?_, ?_, ?_, ?_⟩
  · intro s t
    exact add_nonneg (hg0 s t) (div_nonneg (mul_nonneg (ha0 s) (hb0 t)) hρ0)
  · intro s
    rw [Finset.sum_add_distrib, hrowsum]
    simp only [ha]; ring
  · intro t
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul, hasum, mul_comm, hbρ]
    simp only [hb]; ring
  · calc ∑ s, ∑ t, (if G s t then 0 else g s t + a s * b t / ρ)
          ≤ ∑ s, ∑ t, a s * b t / ρ := by
          apply Finset.sum_le_sum; intro s _; apply Finset.sum_le_sum; intro t _
          split_ifs with h
          · exact div_nonneg (mul_nonneg (ha0 s) (hb0 t)) hρ0
          · rw [hgG s t h, zero_add]
      _ = ρ := by rw [Finset.sum_congr rfl (fun s _ => hrowsum s), hasum]

/-- Combinatorial step: from a Hall-type condition with integer row capacities `k`
and `D` dummy units, produce a sub-flow supported on `G`. -/
lemma flow_exists {T : Type} [Fintype T] [DecidableEq T] (q : T → ℝ) (hq : ∀ t, 0 ≤ q t)
    (hqs : ∑ t, q t = 1) (G : T → T → Prop) [DecidableRel G] (k : T → ℕ) (D : ℕ)
    (hH : ∀ S : Finset T, (∑ s ∈ S, (k s : ℝ)) ≤
      (∑ s, (k s : ℝ)) * ∑ t ∈ Finset.univ.filter (fun t => ∃ s ∈ S, G s t), q t + D) :
    ∃ g : T → T → ℝ, (∀ s t, 0 ≤ g s t) ∧ (∀ s t, ¬ G s t → g s t = 0) ∧
      (∀ s, ∑ t, g s t ≤ k s) ∧ (∀ t, ∑ s, g s t ≤ (∑ s, (k s : ℝ)) * q t) ∧
      (∑ s, (k s : ℝ)) - D ≤ ∑ s, ∑ t, g s t := by
  classical
  set K : ℝ := ∑ s, (k s : ℝ) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun s _ => Nat.cast_nonneg _)
  let b : Option T → ℝ := fun y => Option.elim y (D : ℝ) (fun t => K * q t)
  have hb0 : ∀ y, 0 ≤ b y := by
    intro y
    cases y with
    | none => simp [b]
    | some t => simp only [b, Option.elim]; exact mul_nonneg hK0 (hq t)
  have htot : ∑ y, b y = Fintype.card ((Σ s : T, Fin (k s)) ⊕ Fin D) := by
    rw [Fintype.sum_option]
    simp only [b, Option.elim, Fintype.card_sum, Fintype.card_sigma, Fintype.card_fin]
    rw [← Finset.mul_sum, hqs]; push_cast; rw [hK]; ring
  obtain ⟨c, hc0, hcG, hcrow, hccol⟩ :=
    Hall.fractional_supply_demand (hallRel G k D) b hb0 htot (by
      intro F
      by_cases hd : ∃ j, Sum.inr j ∈ F
      · obtain ⟨j, hj⟩ := hd
        have : Finset.univ.filter (fun y => ∃ x ∈ F, hallRel G k D x y) = Finset.univ := by
          apply Finset.filter_true_of_mem
          intro y _
          exact ⟨Sum.inr j, hj, by cases y <;> trivial⟩
        rw [this, htot]
        exact_mod_cast Finset.card_le_univ F
      · push Not at hd
        rcases F.eq_empty_or_nonempty with hF | hF
        · subst hF
          simp only [Finset.card_empty, Nat.cast_zero]
          exact Finset.sum_nonneg (fun y _ => hb0 y)
        set S : Finset T := Finset.univ.filter (fun s => ∃ i, Sum.inl ⟨s, i⟩ ∈ F) with hS
        have hcard : (F.card : ℝ) ≤ ∑ s ∈ S, (k s : ℝ) := by
          have hsub : F ⊆ (S.sigma (fun s => (Finset.univ : Finset (Fin (k s))))).map
              Function.Embedding.inl := by
            intro x hx
            rcases x with ⟨s, i⟩ | j
            · have hs : s ∈ S := by
                simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and]
                exact ⟨i, hx⟩
              exact Finset.mem_map.2 ⟨⟨s, i⟩, Finset.mem_sigma.2 ⟨hs, Finset.mem_univ _⟩, rfl⟩
            · exact absurd hx (hd j)
          have := Finset.card_le_card hsub
          rw [Finset.card_map, Finset.card_sigma] at this
          simp only [Finset.card_univ, Fintype.card_fin] at this
          exact_mod_cast this
        set NS := Finset.univ.filter (fun t => ∃ s ∈ S, G s t) with hNS
        have hsum : (D : ℝ) + ∑ t ∈ NS, K * q t ≤
            ∑ y ∈ Finset.univ.filter (fun y => ∃ x ∈ F, hallRel G k D x y), b y := by
          have hsub : insert none (NS.map Function.Embedding.some) ⊆
              Finset.univ.filter (fun y => ∃ x ∈ F, hallRel G k D x y) := by
            intro y hy
            simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter, Finset.mem_univ,
              true_and] at hy ⊢
            rcases hy with rfl | ⟨t, ht, rfl⟩
            · obtain ⟨x, hx⟩ := hF
              exact ⟨x, hx, by rcases x with _ | _ <;> trivial⟩
            · simp only [hNS, Finset.mem_filter, Finset.mem_univ, true_and] at ht
              obtain ⟨s, hs, hst⟩ := ht
              simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at hs
              obtain ⟨i, hi⟩ := hs
              exact ⟨_, hi, hst⟩
          calc (D : ℝ) + ∑ t ∈ NS, K * q t = ∑ y ∈ insert none (NS.map Function.Embedding.some), b y := by
                rw [Finset.sum_insert (by simp), Finset.sum_map]; rfl
            _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hb0 y)
        have h1 := hH S
        rw [← hNS, Finset.mul_sum] at h1
        linarith)
  have hrow1 : ∀ x, ∑ t, c x (some t) = 1 - c x none := by
    intro x
    have h := hcrow x
    rw [Fintype.sum_option] at h
    linarith
  refine ⟨fun s t => ∑ i : Fin (k s), c (Sum.inl ⟨s, i⟩) (some t), ?_, ?_, ?_, ?_, ?_⟩
  · intro s t; exact Finset.sum_nonneg (fun i _ => hc0 _ _)
  · intro s t h; exact Finset.sum_eq_zero (fun i _ => hcG _ _ h)
  · intro s
    show ∑ t, ∑ i : Fin (k s), c (Sum.inl ⟨s, i⟩) (some t) ≤ k s
    rw [Finset.sum_comm]
    calc ∑ i : Fin (k s), ∑ t, c (Sum.inl ⟨s, i⟩) (some t) ≤ ∑ i : Fin (k s), (1:ℝ) :=
          Finset.sum_le_sum (fun i _ => by rw [hrow1]; linarith [hc0 (Sum.inl ⟨s, i⟩) none])
      _ = k s := by simp
  · intro t
    have h := hccol (some t)
    rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h
    simp only [b, Option.elim] at h
    have : 0 ≤ ∑ j : Fin D, c (Sum.inr j) (some t) := Finset.sum_nonneg (fun j _ => hc0 _ _)
    show ∑ s, ∑ i : Fin (k s), c (Sum.inl ⟨s, i⟩) (some t) ≤ K * q t
    linarith
  · have h := hccol none
    rw [Fintype.sum_sum_type, Fintype.sum_sigma] at h
    simp only [b, Option.elim] at h
    have h2 : ∀ s, ∑ t, ∑ i : Fin (k s), c (Sum.inl ⟨s, i⟩) (some t) =
        (k s : ℝ) - ∑ i : Fin (k s), c (Sum.inl ⟨s, i⟩) none := by
      intro s
      rw [Finset.sum_comm, Finset.sum_congr rfl (fun i _ => hrow1 _), Finset.sum_sub_distrib]
      simp
    show K - D ≤ ∑ s, ∑ t, ∑ i : Fin (k s), c (Sum.inl ⟨s, i⟩) (some t)
    rw [Finset.sum_congr rfl (fun s _ => h2 s), Finset.sum_sub_distrib]
    have : 0 ≤ ∑ j : Fin D, c (Sum.inr j) none := Finset.sum_nonneg (fun j _ => hc0 _ _)
    linarith

theorem finite_strassen {T : Type} [Fintype T] [DecidableEq T] (p q : T → ℝ)
    (hp : ∀ t, 0 ≤ p t) (hq : ∀ t, 0 ≤ q t) (hps : ∑ t, p t = 1) (hqs : ∑ t, q t = 1)
    (G : T → T → Prop) [DecidableRel G] (ε : ℝ)
    (hall : ∀ S : Finset T, ∑ s ∈ S, p s ≤ ∑ t ∈ Finset.univ.filter (fun t => ∃ s ∈ S, G s t), q t + ε)
    (γ : ℝ) (hγ : 0 < γ) :
    ∃ w : T → T → ℝ, (∀ s t, 0 ≤ w s t) ∧ (∀ s, ∑ t, w s t = p s) ∧ (∀ t, ∑ s, w s t = q t) ∧
      ∑ s, ∑ t, (if G s t then 0 else w s t) ≤ ε + γ := by
  have hQle : ∀ S : Finset T,
      ∑ t ∈ Finset.univ.filter (fun t => ∃ s ∈ S, G s t), q t ≤ 1 := by
    intro S
    rw [← hqs]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun t _ _ => hq t)
  have hε : 0 ≤ ε := by
    have h := hall Finset.univ
    rw [hps] at h
    linarith [hQle Finset.univ]
  set n : ℝ := (Fintype.card T : ℝ) with hn
  set N : ℕ := ⌈(2 * n + 1) / γ⌉₊ + 1 with hNdef
  have hNpos : (0 : ℝ) < N := by rw [hNdef]; push_cast; positivity
  have hNγ : (2 * n + 1) / N ≤ γ := by
    rw [div_le_iff₀ hNpos]
    have h1 : 2 * n + 1 ≤ (⌈(2 * n + 1) / γ⌉₊ : ℝ) * γ := (div_le_iff₀ hγ).1 (Nat.le_ceil _)
    have h2 : (⌈(2 * n + 1) / γ⌉₊ : ℝ) ≤ N := by rw [hNdef]; push_cast; linarith
    have h3 := mul_le_mul_of_nonneg_right h2 hγ.le
    linarith
  set k : T → ℕ := fun s => ⌊(N : ℝ) * p s⌋₊ with hk
  have hk1 : ∀ s, (k s : ℝ) ≤ N * p s :=
    fun s => Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (hp s))
  have hk2 : ∀ s, (N : ℝ) * p s < k s + 1 := fun s => Nat.lt_floor_add_one _
  set K : ℝ := ∑ s, (k s : ℝ) with hK
  have hKN : K ≤ N := by
    calc K ≤ ∑ s, (N : ℝ) * p s := Finset.sum_le_sum (fun s _ => hk1 s)
      _ = N := by rw [← Finset.mul_sum, hps, mul_one]
  have hNK : (N : ℝ) - K ≤ n := by
    have : (N : ℝ) - K = ∑ s, ((N : ℝ) * p s - k s) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hps, mul_one]
    rw [this]
    calc _ ≤ ∑ s : T, (1 : ℝ) := Finset.sum_le_sum (fun s _ => by linarith [hk2 s])
      _ = n := by simp [hn]
  set D : ℕ := ⌈(N : ℝ) - K + N * ε⌉₊ with hD
  have hD1 : (N : ℝ) - K + N * ε ≤ D := Nat.le_ceil _
  have hD2 : (D : ℝ) < (N : ℝ) - K + N * ε + 1 :=
    Nat.ceil_lt_add_one (by have := mul_nonneg hNpos.le hε; linarith)
  obtain ⟨g, hg0, hgG, hrow, hcol, htot⟩ := flow_exists q hq hqs G k D (by
    intro S
    have h1 := hall S
    have hQ1 := hQle S
    set QS := ∑ t ∈ Finset.univ.filter (fun t => ∃ s ∈ S, G s t), q t
    have hkS : ∑ s ∈ S, (k s : ℝ) ≤ N * ∑ s ∈ S, p s := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum (fun s _ => hk1 s)
    have h2 : (N : ℝ) * ∑ s ∈ S, p s ≤ N * QS + N * ε := by
      rw [← mul_add]; exact mul_le_mul_of_nonneg_left h1 hNpos.le
    have h3 : ((N : ℝ) - K) * QS ≤ (N : ℝ) - K :=
      mul_le_of_le_one_right (by linarith) hQ1
    have h4 : ((N : ℝ) - K) * QS = N * QS - K * QS := by ring
    linarith)
  obtain ⟨w, hw0, hwr, hwc, hbad⟩ := residual_coupling p q hps hqs G (fun s t => g s t / N)
    (fun s t => div_nonneg (hg0 s t) hNpos.le)
    (fun s t h => by simp [hgG s t h])
    (fun s => by
      rw [← Finset.sum_div, div_le_iff₀ hNpos]
      linarith [hrow s, hk1 s])
    (fun t => by
      rw [← Finset.sum_div, div_le_iff₀ hNpos]
      have := mul_le_mul_of_nonneg_right hKN (hq t)
      linarith [hcol t])
  refine ⟨w, hw0, hwr, hwc, le_trans hbad ?_⟩
  have hsum : ∑ s, ∑ t, g s t / (N : ℝ) = (∑ s, ∑ t, g s t) / N := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl (fun s _ => (Finset.sum_div _ _ _).symm)
  rw [hsum]
  have key : (N : ℝ) - ∑ s, ∑ t, g s t ≤ (2 * n + 1) + N * ε := by linarith
  have : 1 - (∑ s, ∑ t, g s t) / N = ((N : ℝ) - ∑ s, ∑ t, g s t) / N := by
    field_simp
  rw [this]
  calc ((N : ℝ) - ∑ s, ∑ t, g s t) / N ≤ ((2 * n + 1) + N * ε) / N :=
        div_le_div_of_nonneg_right key hNpos.le
    _ = (2 * n + 1) / N + ε := by field_simp
    _ ≤ ε + γ := by linarith

end UniformKIV.SD

open MeasureTheory ProbabilityTheory


namespace UniformKIV.SD

theorem glue {Ω X Y : Type*} [MeasurableSpace Ω] [MeasurableSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] [Nonempty Y]
    (P : Measure Ω) [IsProbabilityMeasure P] (f : Ω → X) (hf : Measurable f)
    (π0 : Measure (X × Y)) [IsProbabilityMeasure π0] (h1 : π0.map Prod.fst = P.map f) :
    ∃ π : Measure (Ω × Y), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧
      π.map Prod.snd = π0.map Prod.snd ∧
      ∀ B : Set (X × Y), MeasurableSet B → π {p | (f p.1, p.2) ∈ B} = π0 B := by
  set κ := π0.condKernel
  refine ⟨P ⊗ₘ (κ.comap f hf), inferInstance, Measure.fst_compProd _ _, ?_, ?_⟩
  · have hB : ∀ B : Set (X × Y), MeasurableSet B →
        (P ⊗ₘ (κ.comap f hf)) {p | (f p.1, p.2) ∈ B} = π0 B := by
      intro B hB
      have hB' : MeasurableSet {p : Ω × Y | (f p.1, p.2) ∈ B} :=
        (hf.comp measurable_fst).prodMk measurable_snd hB
      rw [Measure.compProd_apply hB', ← Measure.lintegral_condKernel_mem hB]
      simp only [Kernel.comap_apply, Set.preimage_setOf_eq, Set.mem_setOf_eq]
      rw [Measure.fst, h1]
      exact (lintegral_map (f := fun x => π0.condKernel x {y | (x, y) ∈ B})
        (Kernel.measurable_kernel_prodMk_left hB) hf).symm
    ext t ht
    rw [Measure.map_apply measurable_snd ht, Measure.map_apply measurable_snd ht]
    have := hB (Set.univ ×ˢ t) (MeasurableSet.univ.prod ht)
    simp only [Set.mem_prod, Set.mem_univ, true_and] at this
    rw [show Prod.snd ⁻¹' t = {p : Ω × Y | p.2 ∈ t} from rfl, this, Set.univ_prod]
  · intro B hB
    have hB' : MeasurableSet {p : Ω × Y | (f p.1, p.2) ∈ B} :=
      (hf.comp measurable_fst).prodMk measurable_snd hB
    rw [Measure.compProd_apply hB', ← Measure.lintegral_condKernel_mem hB]
    simp only [Kernel.comap_apply, Set.preimage_setOf_eq, Set.mem_setOf_eq]
    rw [Measure.fst, h1]
    exact (lintegral_map (f := fun x => π0.condKernel x {y | (x, y) ∈ B})
      (Kernel.measurable_kernel_prodMk_left hB) hf).symm

/-- The discrete measure on `T × T` with weights `w`. -/
noncomputable def dmeas {T : Type*} [MeasurableSpace T] [Fintype T] (w : T → T → ℝ) :
    Measure (T × T) :=
  ∑ s, ∑ t, ENNReal.ofReal (w s t) • Measure.dirac (s, t)

lemma dmeas_apply {T : Type*} [MeasurableSpace T] [MeasurableSingletonClass T] [Fintype T]
    (w : T → T → ℝ) (B : Set (T × T)) :
    dmeas w B = ∑ s, ∑ t, ENNReal.ofReal (w s t) * B.indicator 1 (s, t) := by
  simp [dmeas, Measure.coe_finset_sum, Finset.sum_apply, Measure.dirac_apply]

lemma sum_preimage {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
    [MeasurableSingletonClass T] [Fintype T] (P : Measure E) [IsProbabilityMeasure P]
    (φ : E → T) (hφ : Measurable φ) : ∑ s, (P (φ ⁻¹' {s})).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun s _ => measure_ne_top _ _),
    sum_measure_preimage_singleton _ (fun s _ => hφ (measurableSet_singleton s))]
  simp

lemma ofReal_row {T : Type*} [Fintype T] (w : T → T → ℝ) (hw : ∀ s t, 0 ≤ w s t) (s : T) :
    ∑ t, ENNReal.ofReal (w s t) = ENNReal.ofReal (∑ t, w s t) :=
  (ENNReal.ofReal_sum_of_nonneg fun t _ => hw s t).symm

lemma dmeas_fst {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
    [MeasurableSingletonClass T] [Fintype T] [Countable T] (P : Measure E)
    (φ : E → T) (hφ : Measurable φ) (w : T → T → ℝ) (hw : ∀ s t, 0 ≤ w s t)
    (hrow : ∀ s, ∑ t, w s t = (P (φ ⁻¹' {s})).toReal) (hfin : ∀ s, P (φ ⁻¹' {s}) ≠ ⊤) :
    (dmeas w).map Prod.fst = P.map φ := by
  classical
  refine Measure.ext_of_singleton fun s => ?_
  rw [Measure.map_apply measurable_fst (measurableSet_singleton s),
    Measure.map_apply hφ (measurableSet_singleton s), dmeas_apply]
  have h1 : ∀ s' t, (Prod.fst ⁻¹' {s} : Set (T × T)).indicator 1 (s', t) =
      if s' = s then (1 : ENNReal) else 0 := by
    intro s' t; by_cases h : s' = s <;> simp [Set.indicator, h]
  simp_rw [h1, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm' (t' := Finset.univ) (s' := fun _ => Finset.univ) (by simp)]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [ofReal_row w hw s, hrow s, ENNReal.ofReal_toReal (hfin s)]

lemma dmeas_snd {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
    [MeasurableSingletonClass T] [Fintype T] [Countable T] (Q : Measure E)
    (φ : E → T) (hφ : Measurable φ) (w : T → T → ℝ) (hw : ∀ s t, 0 ≤ w s t)
    (hcol : ∀ t, ∑ s, w s t = (Q (φ ⁻¹' {t})).toReal) (hfin : ∀ s, Q (φ ⁻¹' {s}) ≠ ⊤) :
    (dmeas w).map Prod.snd = Q.map φ := by
  classical
  refine Measure.ext_of_singleton fun t => ?_
  rw [Measure.map_apply measurable_snd (measurableSet_singleton t),
    Measure.map_apply hφ (measurableSet_singleton t), dmeas_apply]
  have h1 : ∀ s t', (Prod.snd ⁻¹' {t} : Set (T × T)).indicator 1 (s, t') =
      if t' = t then (1 : ENNReal) else 0 := by
    intro s t'; by_cases h : t' = t <;> simp [Set.indicator, h]
  simp_rw [h1, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun s _ => hw s t), hcol t, ENNReal.ofReal_toReal (hfin t)]

/-- Lifting a coupling of the discretised laws to a coupling of the laws themselves. -/
theorem lift_coupling {E T : Type*} [MeasurableSpace E] [StandardBorelSpace E] [Nonempty E]
    [MeasurableSpace T] [StandardBorelSpace T] [Nonempty T] (P Q : Measure E)
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (φ : E → T) (hφ : Measurable φ)
    (π0 : Measure (T × T)) [IsProbabilityMeasure π0] (h1 : π0.map Prod.fst = P.map φ)
    (h2 : π0.map Prod.snd = Q.map φ) :
    ∃ π : Measure (E × E), IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      ∀ B : Set (T × T), MeasurableSet B → π {p | (φ p.1, φ p.2) ∈ B} = π0 B := by
  obtain ⟨μ1, hμ1p, hμ1f, hμ1s, hμ1B⟩ := glue P φ hφ π0 h1
  haveI := hμ1p
  set ν := μ1.map Prod.swap with hν
  haveI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map measurable_swap.aemeasurable
  have hνf : ν.map Prod.fst = Q.map φ := by
    rw [hν, Measure.map_map measurable_fst measurable_swap]
    rw [show (Prod.fst ∘ Prod.swap : E × T → T) = Prod.snd from rfl, hμ1s, h2]
  obtain ⟨μ2, hμ2p, hμ2f, hμ2s, hμ2B⟩ := glue Q φ hφ ν hνf
  haveI := hμ2p
  refine ⟨μ2.map Prod.swap, Measure.isProbabilityMeasure_map measurable_swap.aemeasurable,
    ?_, ?_, ?_⟩
  · rw [Measure.map_map measurable_fst measurable_swap,
      show (Prod.fst ∘ Prod.swap : E × E → E) = Prod.snd from rfl, hμ2s, hν,
      Measure.map_map measurable_snd measurable_swap,
      show (Prod.snd ∘ Prod.swap : E × T → E) = Prod.fst from rfl, hμ1f]
  · rw [Measure.map_map measurable_snd measurable_swap,
      show (Prod.snd ∘ Prod.swap : E × E → E) = Prod.fst from rfl, hμ2f]
  · intro B hB
    have hB1 : MeasurableSet {q : T × E | (φ q.2, q.1) ∈ B} :=
      ((hφ.comp measurable_snd).prodMk measurable_fst) hB
    have hm : MeasurableSet {p : E × E | (φ p.1, φ p.2) ∈ B} :=
      ((hφ.comp measurable_fst).prodMk (hφ.comp measurable_snd)) hB
    rw [Measure.map_apply measurable_swap hm]
    have e2 := hμ2B _ hB1
    have e1 := hμ1B B hB
    rw [hν, Measure.map_apply measurable_swap hB1] at e2
    exact e2.trans e1

end UniformKIV.SD

namespace UniformKIV.SD

/-- Index of an integer in `Fin (2M+2)`; the two end indices collect the tails. -/
def gidx (M : ℕ) (z : ℤ) : Fin (2 * M + 2) :=
  if h1 : z < -(M : ℤ) then ⟨0, by omega⟩
  else if h2 : (M : ℤ) ≤ z then ⟨2 * M + 1, by omega⟩
  else ⟨(z + M + 1).toNat, by omega⟩

/-- An index is interior if it is neither end index. -/
def IsIn (M : ℕ) (k : Fin (2 * M + 2)) : Prop := (k : ℕ) ≠ 0 ∧ (k : ℕ) ≠ 2 * M + 1

lemma gidx_isIn {M : ℕ} {z : ℤ} (h : IsIn M (gidx M z)) : -(M : ℤ) ≤ z ∧ z < M := by
  unfold gidx at h
  split_ifs at h with h1 h2
  · exact absurd rfl h.1
  · exact absurd rfl h.2
  · omega

lemma gidx_inj {M : ℕ} {z z' : ℤ} (h : gidx M z = gidx M z') (hin : IsIn M (gidx M z)) :
    z = z' := by
  have hz := gidx_isIn hin
  have hin' : IsIn M (gidx M z') := h ▸ hin
  have hz' := gidx_isIn hin'
  unfold gidx at h
  rw [dif_neg (by omega), dif_neg (by omega), dif_neg (by omega), dif_neg (by omega)] at h
  have := congrArg Fin.val h
  simp only at this
  omega

/-- Quantiser on `ℝ` with step `h` and `2M` interior cells. -/
noncomputable def quant (h : ℝ) (M : ℕ) (u : ℝ) : Fin (2 * M + 2) := gidx M ⌊u / h⌋

lemma measurable_quant (h : ℝ) (M : ℕ) : Measurable (quant h M) :=
  (Measurable.of_discrete (f := gidx M)).comp (Int.measurable_floor.comp (measurable_id.div_const h))

lemma quant_close {h : ℝ} (hh : 0 < h) {M : ℕ} {u u' : ℝ} (he : quant h M u = quant h M u')
    (hin : IsIn M (quant h M u)) : |u - u'| < h := by
  have hz := gidx_inj he hin
  have a1 := Int.floor_le (u / h)
  have a2 := Int.lt_floor_add_one (u / h)
  have b1 := Int.floor_le (u' / h)
  have b2 := Int.lt_floor_add_one (u' / h)
  rw [hz] at a1 a2
  have : |u / h - u' / h| < 1 := by rw [abs_lt]; constructor <;> linarith
  rw [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh] at this
  exact this

lemma quant_tail {h : ℝ} (hh : 0 < h) {M : ℕ} {u : ℝ} (hout : ¬ IsIn M (quant h M u)) :
    M * h ≤ |u| := by
  unfold quant gidx IsIn at hout
  split_ifs at hout with h1 h2
  · have a2 := Int.lt_floor_add_one (u / h)
    have : (⌊u / h⌋ : ℝ) + 1 ≤ -(M : ℝ) := by exact_mod_cast (show ⌊u / h⌋ + 1 ≤ -(M : ℤ) by omega)
    have hu : u / h < -(M : ℝ) := by linarith
    rw [div_lt_iff₀ hh] at hu
    rw [abs_of_neg (by nlinarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)])]; linarith
  · have a1 := Int.floor_le (u / h)
    have : (M : ℝ) ≤ ⌊u / h⌋ := by exact_mod_cast h2
    have hu : (M : ℝ) ≤ u / h := by linarith
    rw [le_div_iff₀ hh] at hu
    have hM : (0 : ℝ) ≤ M * h := by positivity
    rw [abs_of_nonneg (by linarith)]; exact hu
  · exfalso; apply hout; constructor <;> simp <;> omega

variable {m : ℕ}

/-- The grid cell of a point of `ℝ^m`. -/
noncomputable def cellOf (h : ℝ) (M : ℕ) (x : EuclideanSpace ℝ (Fin m)) :
    Fin m → Fin (2 * M + 2) := fun i => quant h M (x i)

lemma measurable_cellOf (h : ℝ) (M : ℕ) : Measurable (cellOf (m := m) h M) := by
  refine measurable_pi_lambda _ fun i => (measurable_quant h M).comp ?_
  fun_prop

/-- A cell is interior if all its coordinate indices are interior. -/
def IsInCell (M : ℕ) (s : Fin m → Fin (2 * M + 2)) : Prop := ∀ i, IsIn M (s i)

lemma abs_coord_le (x : EuclideanSpace ℝ (Fin m)) (i : Fin m) : |x i| ≤ ‖x‖ := by
  rw [EuclideanSpace.norm_eq]
  refine Real.le_sqrt_of_sq_le ?_
  have := Finset.single_le_sum (f := fun j => ‖x.ofLp j‖ ^ 2) (fun j _ => by positivity)
    (Finset.mem_univ i)
  simpa [Real.norm_eq_abs, sq_abs] using this

lemma cell_close {h : ℝ} (hh : 0 < h) {M : ℕ} {x y : EuclideanSpace ℝ (Fin m)}
    (he : cellOf h M x = cellOf h M y) (hin : IsInCell M (cellOf h M x)) :
    ‖x - y‖ ≤ Real.sqrt m * h := by
  rw [EuclideanSpace.norm_eq, ← Real.sqrt_sq hh.le, ← Real.sqrt_mul (Nat.cast_nonneg m)]
  refine Real.sqrt_le_sqrt ?_
  have hb : ∀ i, ‖(x - y).ofLp i‖ ^ 2 ≤ h ^ 2 := by
    intro i
    have hc := quant_close hh (congrFun he i) (hin i)
    rw [Real.norm_eq_abs, sq_abs]
    simp only [PiLp.sub_apply]
    nlinarith [abs_nonneg (x.ofLp i - y.ofLp i), sq_abs (x.ofLp i - y.ofLp i)]
  calc ∑ i, ‖(x - y).ofLp i‖ ^ 2 ≤ ∑ _i : Fin m, h ^ 2 := Finset.sum_le_sum fun i _ => hb i
    _ = m * h ^ 2 := by simp

lemma cell_tail {h : ℝ} (hh : 0 < h) {M : ℕ} {x : EuclideanSpace ℝ (Fin m)}
    (hout : ¬ IsInCell M (cellOf h M x)) : M * h ≤ ‖x‖ := by
  unfold IsInCell at hout
  push_neg at hout
  obtain ⟨i, hi⟩ := hout
  exact (quant_tail hh hi).trans (abs_coord_le x i)

end UniformKIV.SD

namespace UniformKIV.SD

lemma tail_small {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
    (P : Measure E) [IsProbabilityMeasure P] {c : ℝ} (hc : 0 < c) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (P {x | (n : ℝ) ≤ ‖x‖}).toReal ≤ c := by
  have hanti : Antitone fun n : ℕ => {x : E | (n : ℝ) ≤ ‖x‖} := by
    intro a b hab x hx
    simp only [Set.mem_setOf_eq] at hx ⊢
    exact le_trans (by exact_mod_cast hab) hx
  have hmeas : ∀ n : ℕ, NullMeasurableSet {x : E | (n : ℝ) ≤ ‖x‖} P := fun n =>
    (measurableSet_le measurable_const measurable_norm).nullMeasurableSet
  have hT := tendsto_measure_iInter_atTop hmeas hanti ⟨0, measure_ne_top _ _⟩
  have hempty : (⋂ n : ℕ, {x : E | (n : ℝ) ≤ ‖x‖}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_le]
    obtain ⟨n, hn⟩ := exists_nat_gt ‖x‖
    exact ⟨n, hn⟩
  rw [hempty, measure_empty] at hT
  have hev := hT.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hc))
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  refine ⟨N, fun n hn => ?_⟩
  have h1 := (hN n hn).le
  simp only [Function.comp] at h1
  exact ENNReal.toReal_le_of_le_ofReal hc.le h1

lemma sum_eq_preimage {E T : Type*} [MeasurableSpace E] [MeasurableSpace T]
    [MeasurableSingletonClass T] [Fintype T] (P : Measure E) [IsFiniteMeasure P]
    (φ : E → T) (hφ : Measurable φ) (S : Finset T) :
    ∑ s ∈ S, (P (φ ⁻¹' {s})).toReal = (P (φ ⁻¹' (S : Set T))).toReal := by
  rw [← ENNReal.toReal_sum (fun s _ => measure_ne_top _ _),
    sum_measure_preimage_singleton _ (fun s _ => hφ (measurableSet_singleton s))]

theorem sd_main (m : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (δ ε : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ F : Set (EuclideanSpace ℝ (Fin m)), IsClosed F →
      (P F).toReal ≤ (Q (Metric.cthickening δ F)).toReal + ε)
    (δ' : ℝ) (hδ' : δ < δ') (γ : ℝ) (hγ : 0 < γ) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)),
      IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      (π {p | δ' < ‖p.1 - p.2‖}).toReal ≤ ε + γ := by
  classical
  set E := EuclideanSpace ℝ (Fin m)
  set gap := δ' - δ with hgap
  have hgap0 : 0 < gap := by linarith
  have hsm : 0 ≤ Real.sqrt m := Real.sqrt_nonneg _
  set hs := gap / (4 * (Real.sqrt m + 1)) with hhs
  have hh : 0 < hs := by positivity
  set η := gap / 2 with hη
  have hη0 : 0 < η := by positivity
  have hkey : 2 * (Real.sqrt m * hs) + η ≤ gap := by
    have : Real.sqrt m * hs ≤ gap / 4 := by
      rw [hhs, mul_div_assoc']
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith
  -- tails
  obtain ⟨N1, hN1⟩ := tail_small P (show (0 : ℝ) < γ / 4 by positivity)
  obtain ⟨N2, hN2⟩ := tail_small Q (show (0 : ℝ) < γ / 4 by positivity)
  set R : ℕ := max N1 N2 with hR
  have hRP := hN1 R (le_max_left _ _)
  have hRQ := hN2 R (le_max_right _ _)
  set M : ℕ := ⌈(R : ℝ) / hs⌉₊ with hM
  have hMh : (R : ℝ) ≤ M * hs := by
    have := Nat.le_ceil ((R : ℝ) / hs)
    rw [div_le_iff₀ hh] at this
    exact this
  set φ : E → (Fin m → Fin (2 * M + 2)) := cellOf hs M with hφdef
  have hφ : Measurable φ := measurable_cellOf hs M
  have htailP : ∀ x : E, ¬ IsInCell M (φ x) → (R : ℝ) ≤ ‖x‖ := fun x hx =>
    hMh.trans (cell_tail hh hx)
  set p : (Fin m → Fin (2 * M + 2)) → ℝ := fun s => (P (φ ⁻¹' {s})).toReal with hp
  set q : (Fin m → Fin (2 * M + 2)) → ℝ := fun s => (Q (φ ⁻¹' {s})).toReal with hq
  set G : (Fin m → Fin (2 * M + 2)) → (Fin m → Fin (2 * M + 2)) → Prop := fun s t =>
    IsInCell M s ∧ IsInCell M t ∧ ∃ x y : E, φ x = s ∧ φ y = t ∧ ‖x - y‖ ≤ δ + η with hG
  have hall : ∀ S : Finset (Fin m → Fin (2 * M + 2)),
      ∑ s ∈ S, p s ≤ ∑ t ∈ Finset.univ.filter (fun t => ∃ s ∈ S, G s t), q t + (ε + γ / 2) := by
    intro S
    set S' := S.filter (fun s => IsInCell M s) with hS'
    set Nb := Finset.univ.filter (fun t => ∃ s ∈ S, G s t) with hNb
    have hsplit := (Finset.sum_filter_add_sum_filter_not S (fun s => IsInCell M s) p).symm
    have htl : ∑ s ∈ S.filter (fun s => ¬ IsInCell M s), p s ≤ γ / 4 := by
      rw [sum_eq_preimage P φ hφ]
      refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono ?_)) hRP
      intro x hx
      simp only [Set.mem_preimage, Finset.coe_filter, Set.mem_setOf_eq] at hx
      exact htailP x hx.2
    set A : Set E := φ ⁻¹' (S' : Set _) with hA
    have hAp : ∑ s ∈ S', p s = (P A).toReal := sum_eq_preimage P φ hφ S'
    have h1 : (P A).toReal ≤ (Q (Metric.cthickening δ A)).toReal + ε := by
      have := h (closure A) isClosed_closure
      rw [Metric.cthickening_closure] at this
      exact le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono subset_closure)) this
    have hsub : Metric.cthickening δ A ⊆ φ ⁻¹' (Nb : Set _) ∪ {y | (R : ℝ) ≤ ‖y‖} := by
      intro y hy
      by_cases hin : IsInCell M (φ y)
      · left
        rw [Metric.mem_cthickening_iff] at hy
        have hlt : Metric.infEDist y A < ENNReal.ofReal (δ + η) :=
          lt_of_le_of_lt hy ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith))
        obtain ⟨x, hxA, hxy⟩ := Metric.infEDist_lt_iff.1 hlt
        rw [edist_lt_ofReal] at hxy
        simp only [hA, hS', Set.mem_preimage, Finset.coe_filter, Set.mem_setOf_eq] at hxA
        simp only [hNb, Set.mem_preimage, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_setOf_eq]
        refine ⟨φ x, hxA.1, hxA.2, hin, x, y, rfl, rfl, ?_⟩
        rw [← dist_eq_norm, dist_comm]; exact hxy.le
      · right; exact htailP y hin
    have h2 : (Q (Metric.cthickening δ A)).toReal ≤ ∑ t ∈ Nb, q t + γ / 4 := by
      rw [sum_eq_preimage Q φ hφ]
      calc (Q (Metric.cthickening δ A)).toReal
          ≤ (Q (φ ⁻¹' (Nb : Set _) ∪ {y | (R : ℝ) ≤ ‖y‖})).toReal :=
            ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
        _ ≤ (Q (φ ⁻¹' (Nb : Set _))).toReal + (Q {y : E | (R : ℝ) ≤ ‖y‖}).toReal :=
            measureReal_union_le _ _
        _ ≤ _ := by linarith
    rw [hsplit, hAp]
    linarith
  obtain ⟨w, hw0, hwr, hwc, hwb⟩ := finite_strassen p q (fun _ => ENNReal.toReal_nonneg)
    (fun _ => ENNReal.toReal_nonneg) (sum_preimage P φ hφ) (sum_preimage Q φ hφ) G (ε + γ / 2)
    hall (γ / 2) (by positivity)
  have hfinP : ∀ s, P (φ ⁻¹' {s}) ≠ ⊤ := fun s => measure_ne_top _ _
  have hfinQ : ∀ s, Q (φ ⁻¹' {s}) ≠ ⊤ := fun s => measure_ne_top _ _
  have e1 := dmeas_fst P φ hφ w hw0 hwr hfinP
  have e2 := dmeas_snd Q φ hφ w hw0 hwc hfinQ
  haveI : IsProbabilityMeasure (dmeas w) := by
    constructor
    have : (dmeas w).map Prod.fst Set.univ = 1 := by
      rw [e1, Measure.map_apply hφ MeasurableSet.univ]; simp
    rwa [Measure.map_apply measurable_fst MeasurableSet.univ, Set.preimage_univ] at this
  obtain ⟨π, hπp, hπf, hπs, hπB⟩ := lift_coupling P Q φ hφ (dmeas w) e1 e2
  refine ⟨π, hπp, hπf, hπs, ?_⟩
  set Bs : Set ((Fin m → Fin (2 * M + 2)) × (Fin m → Fin (2 * M + 2))) :=
    {st | ¬ G st.1 st.2} with hBs
  have hBsm : MeasurableSet Bs := MeasurableSet.of_discrete
  have hsub : {pr : E × E | δ' < ‖pr.1 - pr.2‖} ⊆ {pr | (φ pr.1, φ pr.2) ∈ Bs} := by
    intro pr hpr
    simp only [Set.mem_setOf_eq] at hpr
    simp only [hBs, Set.mem_setOf_eq]
    intro hg
    obtain ⟨hi1, hi2, x0, y0, hx0, hy0, hxy⟩ := hg
    have d1 : ‖pr.1 - x0‖ ≤ Real.sqrt m * hs := cell_close hh hx0.symm hi1
    have hi2' : IsInCell M (φ y0) := by rw [hy0]; exact hi2
    have d2 : ‖y0 - pr.2‖ ≤ Real.sqrt m * hs := cell_close hh hy0 hi2'
    have e : pr.1 - pr.2 = (pr.1 - x0) + (x0 - y0) + (y0 - pr.2) := by abel
    have hn : ‖pr.1 - pr.2‖ ≤ ‖pr.1 - x0‖ + ‖x0 - y0‖ + ‖y0 - pr.2‖ := by
      rw [e]; exact norm_add₃_le
    linarith
  have hind : ∀ s t, ENNReal.ofReal (w s t) * Bs.indicator 1 (s, t) =
      ENNReal.ofReal (if G s t then 0 else w s t) := by
    intro s t; by_cases hg : G s t <;> simp [hBs, Set.indicator, hg]
  calc (π {pr : E × E | δ' < ‖pr.1 - pr.2‖}).toReal
      ≤ (π {pr | (φ pr.1, φ pr.2) ∈ Bs}).toReal :=
        ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    _ = (dmeas w Bs).toReal := by rw [hπB Bs hBsm]
    _ = ∑ s, ∑ t, (if G s t then 0 else w s t) := by
        rw [dmeas_apply]
        simp_rw [hind]
        have hnn : ∀ s t, 0 ≤ (if G s t then 0 else w s t) := by
          intro s t; split_ifs; exacts [le_rfl, hw0 s t]
        rw [ENNReal.toReal_sum (fun s _ => ENNReal.sum_ne_top.2 fun t _ => ENNReal.ofReal_ne_top)]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [ENNReal.toReal_sum (fun t _ => ENNReal.ofReal_ne_top)]
        exact Finset.sum_congr rfl fun t _ => ENNReal.toReal_ofReal (hnn s t)
    _ ≤ ε + γ := by linarith

end UniformKIV.SD

theorem solution (m : ℕ) (P Q : Measure (EuclideanSpace ℝ (Fin m)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (δ ε : ℝ) (hδ : 0 ≤ δ)
    (h : ∀ F : Set (EuclideanSpace ℝ (Fin m)), IsClosed F →
      (P F).toReal ≤ (Q (Metric.cthickening δ F)).toReal + ε)
    (δ' : ℝ) (hδ' : δ < δ') (γ : ℝ) (hγ : 0 < γ) :
    ∃ π : Measure (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin m)),
      IsProbabilityMeasure π ∧ π.map Prod.fst = P ∧ π.map Prod.snd = Q ∧
      (π {p | δ' < ‖p.1 - p.2‖}).toReal ≤ ε + γ :=
  UniformKIV.SD.sd_main m P Q δ ε hδ h δ' hδ' γ hγ
