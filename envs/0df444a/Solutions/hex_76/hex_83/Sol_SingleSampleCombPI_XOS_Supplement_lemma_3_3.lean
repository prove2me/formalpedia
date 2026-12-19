-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.lemma_3_3
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:36.246888+00:00
-- url     : https://prove2.me/submissions/6aa4d75b-6c77-41ce-bf70-74ecd5480a64

import Mathlib
import Definitions.hex_59.hex_08.Def_SingleSampleCombPI_XOS_Online

open scoped ENNReal

open SingleSampleCombPI.XOS

open MeasureTheory

private abbrev Orders := Equiv.Perm (Fin 2)

private noncomputable def blind : RandomSource (Fin 2) := by
  letI : MeasurableSpace (Fin 2) := ⊥
  exact ⟨⊥, Measure.dirac 0, inferInstance⟩

private def unitBuyer : Buyer 1 := ⟨fun x => x 0, fun _ _ => 1, fun _ => ∅⟩

private lemma unitValid : unitBuyer.Valid .divisible := by
  refine ⟨⟨rfl, fun x hx => (hx 0).1, fun _ _ _ _ h => h 0⟩, ?_⟩
  intro x _
  simp [unitBuyer, dot]

private def flag (i : Fin 2) (s : Option (Fin 2)) : AVec .divisible 1 :=
  ⟨fun _ => if s = some i then 1 else 0, fun _ => by split <;> simp [Regime.dom]⟩

private noncomputable def gamble : FDAlg .divisible 2 1 where
  State := Option (Fin 2)
  Ω := Fin 2
  seed := blind
  init := some
  step := fun s i _ => (flag i s, none)
  seedCost := 0
  stepCost := fun _ _ _ => 0

private lemma runFlag (ω : Fin 2) (π : Orders) (v : Fin 2 → Buyer 1) (i : Fin 2) (j : Fin 1) :
    fdRun gamble ω π v i j = if π 0 = ω ∧ i = ω then 1 else 0 := by
  have iff : π 0 = i ↔ π.symm i = 0 := by rw [← Equiv.eq_symm_apply]; exact eq_comm
  unfold fdRun savedState
  generalize he : π.symm i = k at *
  fin_cases k <;> simp [fdState, gamble, flag] at * <;> grind

private lemma miss (ω : Fin 2) (π : Orders) (v : Fin 2 → Buyer 1) (h : π 0 ≠ ω) :
    fdRun gamble ω π v = 0 := by
  funext i j; simp [runFlag, h]

private lemma lossSeed (π : Orders) : ∃ ω : Fin 2, π 0 ≠ ω :=
  ⟨π 1, π.injective.ne (by decide)⟩

private lemma noReplay (f : Orders × Fin 2 → ℝ≥0∞) (hf : ∀ π, ∃ ω, f (π, ω) = 0) :
    pexp (replay gamble).seed f = 0 := by
  letI : MeasurableSpace Orders := ⊤
  letI : MeasurableSpace (Fin 2) := ⊥
  let μ : Measure (Orders × Fin 2) := (replay gamble).seed.law
  change (∫⁻ p, f p ∂μ) = 0
  obtain ⟨g, hg, hle, he⟩ := exists_measurable_le_lintegral_eq μ f
  have hz : g = fun _ => 0 := by
    funext p
    obtain ⟨π, ω⟩ := p
    obtain ⟨w, hw⟩ := hf π
    have hm : Measurable (fun i : Fin 2 => g (π, i)) :=
      hg.comp (measurable_const.prodMk measurable_id)
    have hall := MeasurableSpace.measurableSet_bot_iff.mp (hm (measurableSet_singleton 0))
    have hw' : g (π, w) = 0 := nonpos_iff_eq_zero.mp ((hle (π,w)).trans_eq hw)
    have ht : w ∈ (fun i : Fin 2 => g (π, i)) ⁻¹' {0} := hw'
    rcases hall with h|h
    · rw [h] at ht; contradiction
    · change ω ∈ (fun i : Fin 2 => g (π, i)) ⁻¹' {0}
      rw [h]; trivial
  rw [he, hz]; simp

private lemma expectPositive {Ω : Type} [Fintype Ω] [Nonempty Ω] (p : RandomSource Ω)
    (f : Ω → ℝ≥0∞) (hf : ∀ i, 0 < f i) : 0 < pexp p f := by
  letI := p.space
  letI := p.isProbability
  obtain ⟨i, _, h⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have le : (∫⁻ _ : Ω, f i ∂p.law) ≤ pexp p f := lintegral_mono fun j => h j (Finset.mem_univ _)
  rw [lintegral_const, measure_univ, mul_one] at le
  exact (hf i).trans_le le

private lemma avgPos {Ω : Type} [Fintype Ω] (f : Ω → ℝ≥0∞) (i : Ω) (hi : 0 < f i) : 0 < avg f :=
  ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
    (hi.trans_le (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i))).ne'

private lemma avgZero {Ω : Type} [Fintype Ω] (f : Ω → ℝ≥0∞) (hf : ∀ i, f i = 0) : avg f = 0 := by
  simp [avg, hf]

private lemma fullSame {α : Type} (b : α) (c : Fin 2 → Bool) :
    (fun i => (gogPair (fun _ => b) (c i)).2) = (fun _ => b) ∧
    (fun i => (gogPair (fun _ => b) (c i)).1) = (fun _ => b) := by
  simp [gogPair]

private lemma wins (ω : Fin 2) :
    1 ≤ FD .divisible (fun _ : Fin 2 => unitBuyer)
      (fdRun gamble ω (Equiv.swap 0 ω) (fun _ => unitBuyer)) := by
  let x := fdRun gamble ω (Equiv.swap 0 ω) (fun _ => unitBuyer)
  have e (i j) : x i j = if i = ω then 1 else 0 := by simp [x, runFlag]
  have feasible : Feasible .divisible x := by
    constructor
    · intro i j; rw [e]; split <;> simp [Regime.dom]
    · intro j; simp [e]
  unfold FD
  apply le_csSup
  · refine ⟨1, ?_⟩
    rintro _ ⟨y, hy, _, rfl⟩
    simpa [dot, unitBuyer] using hy.2 0
  · exact ⟨x, feasible, le_rfl, by simp [dot, unitBuyer, e]⟩

private lemma loses : FD .divisible (fun _ : Fin 2 => unitBuyer) 0 = 0 := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨0, ⟨fun _ _ => by simp [Regime.dom], fun _ => by simp⟩, le_rfl, by simp [dot]⟩
  · rintro _ ⟨y, _, hy, rfl⟩
    exact Finset.sum_nonpos fun i _ => by simpa [dot, unitBuyer] using hy i 0

theorem solution : ¬ (∀ (A : Regime) {n m : ℕ} (F : FDAlg A n m)
    (V : Fin n → Fin 2 → Buyer m) (hV : ∀ i t, (V i t).Valid A),
    (1 / 2 : ℝ≥0∞) *
      pexp F.seed (fun ω => avg (fun c : Fin n → Bool =>
        avg (fun π : Equiv.Perm (Fin n) =>
          ENNReal.ofReal (FD A (fun i => (gogPair (V i) (c i)).2)
            (fdRun F ω π (fun i => (gogPair (V i) (c i)).2)))))) ≤
      pexp (replay F).seed (fun ω => avg (fun c : Fin n → Bool =>
        ENNReal.ofReal (FD A (fun i => (gogPair (V i) (c i)).2)
          (fun i => ((replay F).loc ω (fun j => (gogPair (V j) (c j)).1)
            i (gogPair (V i) (c i)).2).1))))) := by
  intro assumed
  have bad := assumed .divisible gamble (fun _ _ => unitBuyer) (fun _ _ => unitValid)
  apply not_lt_of_ge bad
  apply lt_of_eq_of_lt _ (ENNReal.mul_pos (ENNReal.div_pos one_ne_zero (by finiteness : (2:ℝ≥0∞) ≠ ⊤)).ne' _)
  · apply noReplay
    intro π
    obtain ⟨ω, hω⟩ := lossSeed π
    refine ⟨ω, avgZero _ ?_⟩
    intro c
    rw [(fullSame unitBuyer c).1, (fullSame unitBuyer c).2]
    change ENNReal.ofReal (FD .divisible (fun _ => unitBuyer)
      (fdRun gamble ω π (fun _ => unitBuyer))) = 0
    rw [miss _ _ _ hω, loses, ENNReal.ofReal_zero]
  · apply ne_of_gt
    apply expectPositive (Ω := Fin 2)
    intro ω
    apply avgPos _ (fun _ => false)
    apply avgPos _ (Equiv.swap 0 ω)
    rw [(fullSame unitBuyer (fun _ => false)).1]
    exact ENNReal.ofReal_pos.mpr (zero_lt_one.trans_le (wins ω))
