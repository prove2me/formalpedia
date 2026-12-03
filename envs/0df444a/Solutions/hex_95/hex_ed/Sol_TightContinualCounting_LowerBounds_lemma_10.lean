-- Prove2me | solution 1 for TightContinualCounting.LowerBounds.lemma_10
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:34:27.339152+00:00
-- url     : https://prove2.me/submissions/9a01ca39-6770-40ed-9f2a-5b029aaad717

import Mathlib
import Definitions.hex_f6.hex_9e.Def_TightContinualCounting_LowerBounds_sampling

open MeasureTheory TightContinualCounting.LowerBounds

lemma lemma10_anc_div (H : ℕ) (x : Fin (4 ^ H)) {h i : ℕ} (hhi : h ≤ i) (hi : i ≤ H) :
    ancestor H x h = ancestor H x i / 4 ^ (i - h) := by
  unfold ancestor
  rw [Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; omega

lemma lemma10_key (H h i : ℕ) (hh : h < H) (hi : i ≤ h) (P : ℕ → Prop) [DecidablePred P]
    (w : ℕ → ℕ → Fin 4 → ℝ) (hw : ∀ h < H, ∀ v < 4 ^ h, ∑ i : Fin 4, w h v i = 0) :
    ∑ x : Fin (4 ^ H),
      (if P (ancestor H x i) then w h (ancestor H x h) (pathChild H x h) else 0) = 0 := by
  set M := 4 ^ (H - (h + 1)) with hM
  have hMpos : 0 < M := by positivity
  have hcard : 4 ^ h * 4 * M = 4 ^ H := by
    rw [hM, ← pow_succ, ← pow_add]; congr 1; omega
  let e : Fin (4 ^ h) × Fin 4 × Fin M ≃ Fin (4 ^ H) :=
    (((Equiv.prodAssoc _ _ _).symm.trans
      ((finProdFinEquiv.prodCongr (Equiv.refl _)).trans finProdFinEquiv)).trans (finCongr hcard))
  have he : ∀ u c s, ((e (u, c, s)) : ℕ) = s + M * (c + 4 * u) := by
    intro u c s; simp [e, finProdFinEquiv]
  have hq : ∀ (u : Fin (4 ^ h)) (c : Fin 4) (s : Fin M),
      ((e (u, c, s)) : ℕ) / M = c + 4 * u := by
    intro u c s
    rw [he, Nat.add_mul_div_left _ _ hMpos, Nat.div_eq_of_lt s.isLt, zero_add]
  have hanc : ∀ u c s, ancestor H (e (u, c, s)) h = u := by
    intro u c s
    unfold ancestor
    have : 4 ^ (H - h) = M * 4 := by rw [hM, ← pow_succ]; congr 1; omega
    rw [this, ← Nat.div_div_eq_div_mul, hq]
    omega
  have hchild : ∀ u c s, pathChild H (e (u, c, s)) h = c := by
    intro u c s
    ext
    simp only [pathChild]
    rw [← hM, hq]
    omega
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun u _ => ?_
  rw [Fintype.sum_prod_type]
  simp only [lemma10_anc_div H _ hi hh.le, hanc, hchild]
  rw [Finset.sum_comm]
  split_ifs
  · simp [hw h hh u u.isLt]
  · simp

lemma lemma10_factor (H : ℕ) (w : ℕ → ℕ → Fin 4 → ℝ) (s i : ℕ) (hsi : s ≤ i) (hi : i ≤ H) :
    ∃ g : ℕ → ℝ, ∀ x, pathSum H w s x = g (ancestor H x i) := by
  refine ⟨fun n => ∑ h ∈ Finset.range (min s H),
    w h (n / 4 ^ (i - h)) ⟨(n / 4 ^ (i - (h + 1))) % 4, Nat.mod_lt _ (by decide)⟩, fun x => ?_⟩
  unfold pathSum
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mem_range] at hh
  have h1 : h + 1 ≤ i := by omega
  rw [lemma10_anc_div H x (by omega : h ≤ i) hi]
  congr 1
  ext
  simp only [pathChild]
  have := lemma10_anc_div H x h1 hi
  unfold ancestor at this
  rw [this]
  rfl

lemma lemma10_meas (H : ℕ) (w : ℕ → ℕ → Fin 4 → ℝ) (i : Fin (H + 1)) (S : Set (Fin (4 ^ H)))
    (hS : MeasurableSet[pathFiltration H w i] S) :
    ∃ T : Set ℕ, S = (fun x => ancestor H x i) ⁻¹' T := by
  have hle : pathFiltration H w i ≤
      MeasurableSpace.comap (fun x : Fin (4 ^ H) => ancestor H x i) ⊤ := by
    unfold pathFiltration Filtration.natural
    refine iSup₂_le fun s hs => ?_
    obtain ⟨g, hg⟩ := lemma10_factor H w s.val i hs (Nat.lt_succ_iff.mp i.isLt)
    have : (fun j : Fin (4 ^ H) => pathSum H w s.val j) = g ∘ fun x => ancestor H x i :=
      funext hg
    simp only [this, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono le_top
  obtain ⟨T, -, hT⟩ := hle S hS
  exact ⟨T, hT.symm⟩

theorem solution (H : ℕ) (hH : 1 ≤ H) (w : ℕ → ℕ → Fin 4 → ℝ)
    (hw : ∀ h < H, ∀ v < 4 ^ h, ∑ i : Fin 4, w h v i = 0) :
    let Z : Fin (H + 1) → Fin (4 ^ H) → ℝ := fun t j => pathSum H w t.val j
    Martingale Z (pathFiltration H w) (uniformFinite (Fin (4 ^ H))) ∧
      ∀ t, Integrable (Z t) (uniformFinite (Fin (4 ^ H))) := by
  intro Z
  have : IsFiniteMeasure (uniformFinite (Fin (4 ^ H))) := ⟨by
    simp only [uniformFinite, Measure.smul_apply, Measure.count_univ, Fintype.card_fin, smul_eq_mul]
    exact ENNReal.mul_lt_top (by simp; positivity) (by simp)⟩
  have hadp : StronglyAdapted (pathFiltration H w) Z := Filtration.stronglyAdapted_natural _
  have hint : ∀ t, Integrable (Z t) (uniformFinite (Fin (4 ^ H))) :=
    fun t => Integrable.of_finite
  refine ⟨⟨hadp, fun i j hij => ?_⟩, hint⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq ((pathFiltration H w).le i) (hint j)
    (fun s _ _ => (hint i).integrableOn) (fun s hs _ => ?_)
    ((hadp i).aestronglyMeasurable)).symm
  obtain ⟨T, rfl⟩ := lemma10_meas H w i s hs
  classical
  have hreal : ∀ x : Fin (4 ^ H), (uniformFinite (Fin (4 ^ H))).real {x} = ((4 : ℝ) ^ H)⁻¹ := by
    intro x
    simp [uniformFinite, measureReal_def]
  rw [← integral_indicator (MeasurableSet.of_discrete), ← integral_indicator (MeasurableSet.of_discrete),
    integral_fintype Integrable.of_finite, integral_fintype Integrable.of_finite]
  simp only [hreal, smul_eq_mul, ← Finset.mul_sum]
  congr 1
  have hij' : i.val ≤ j.val := hij
  have hjH : j.val ≤ H := Nat.lt_succ_iff.mp j.isLt
  have hdiff : ∀ x, Z j x = Z i x +
      ∑ h ∈ Finset.Ico i.val j.val, w h (ancestor H x h) (pathChild H x h) := by
    intro x
    simp only [Z, pathSum, min_eq_left hjH, min_eq_left (hij'.trans hjH)]
    rw [Finset.sum_range_add_sum_Ico _ hij']
  have hzero : ∑ x : Fin (4 ^ H), ((fun x => ancestor H x i) ⁻¹' T).indicator
      (fun x => ∑ h ∈ Finset.Ico i.val j.val, w h (ancestor H x h) (pathChild H x h)) x = 0 := by
    simp only [Set.indicator_apply, Set.mem_preimage]
    have hsw : ∀ x : Fin (4 ^ H), (if ancestor H x i ∈ T then
        ∑ h ∈ Finset.Ico i.val j.val, w h (ancestor H x h) (pathChild H x h) else 0) =
        ∑ h ∈ Finset.Ico i.val j.val,
          (if ancestor H x i ∈ T then w h (ancestor H x h) (pathChild H x h) else 0) := by
      intro x; split_ifs <;> simp
    rw [Finset.sum_congr rfl fun x _ => hsw x, Finset.sum_comm]
    refine Finset.sum_eq_zero fun h hh => ?_
    rw [Finset.mem_Ico] at hh
    exact lemma10_key H h i (by omega) hh.1 (· ∈ T) w hw
  have hZj : Z j = Z i + fun x =>
      ∑ h ∈ Finset.Ico i.val j.val, w h (ancestor H x h) (pathChild H x h) := funext hdiff
  rw [hZj, Set.indicator_add']
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [hzero, add_zero]
