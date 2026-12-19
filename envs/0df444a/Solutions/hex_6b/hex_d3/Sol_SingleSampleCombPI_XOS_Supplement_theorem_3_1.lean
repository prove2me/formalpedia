-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.theorem_3_1
-- status  : ACCEPTED   (disprove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:23:37.37449+00:00
-- url     : https://prove2.me/submissions/45876cd4-9f0f-4d7c-b471-fa0f2199ed2b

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

private lemma avgPos {Ω : Type} [Fintype Ω] (f : Ω → ℝ≥0∞) (i : Ω) (hi : 0 < f i) : 0 < avg f :=
  ENNReal.mul_pos (ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)).ne'
    (hi.trans_le (Finset.single_le_sum (fun j _ => bot_le) (Finset.mem_univ i))).ne'

private lemma avgZero {Ω : Type} [Fintype Ω] (f : Ω → ℝ≥0∞) (hf : ∀ i, f i = 0) : avg f = 0 := by
  simp [avg, hf]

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

private noncomputable def shareHalf : KSPI .divisible 2 1 where
  Ω := Unit
  seed := RandomSource.ofPMF (PMF.pure ())
  act := fun _ _ _ _ it => it.2 / 2
  seedCost := 0
  actCost := fun _ _ _ _ _ => 0

private lemma shareValid : shareHalf.Valid := by
  intro ω s ρ r _ hr
  change ItemFeasible .divisible r (fun i => (r i).2 / 2)
  constructor
  · intro i
    have h := (hr i).2
    change (r i).2 ∈ Set.Icc (0:ℝ) 1 at h
    exact ⟨⟨by linarith [h.1], by linarith [h.2]⟩, by linarith [h.1]⟩
  · rw [Fin.sum_univ_two]
    linarith [(hr 0).2.2, (hr 1).2.2]

private lemma halfBound (r : Fin 2 → Item) (hr : ∀ i, ItemValid .divisible (r i)) :
    ENNReal.ofReal (1/2) * ENNReal.ofReal (itemOpt .divisible r) ≤
      ENNReal.ofReal (∑ i, (r i).1 * ((r i).2 / 2)) := by
  have h : itemOpt .divisible r ≤ ∑ i, (r i).1 * (r i).2 := by
    apply csSup_le
    · exact ⟨0, fun _ => 0, ⟨fun i => ⟨⟨le_rfl, zero_le_one⟩, (hr i).2.1⟩, by simp⟩, by simp⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hy.1 i).2 (hr i).1
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/2)]
  apply ENNReal.ofReal_le_ofReal
  simp_rw [← mul_div_assoc, ← Finset.sum_div]
  linarith

private lemma pconst {Ω : Type} (p : RandomSource Ω) (c : ℝ≥0∞) : pexp p (fun _ => c) = c := by
  letI := p.space
  letI := p.isProbability
  exact (lintegral_const c).trans (by simp)

private lemma shareCompetitive : shareHalf.Competitive (1/2) (Equiv.refl _) := by
  refine ⟨by norm_num, ?_⟩
  intro V hV
  change _ ≤ pexp shareHalf.seed (fun _ => avg (fun σ : Fin 2 → Orders =>
    ENNReal.ofReal (∑ i, (gogReal V σ i).1 * ((gogReal V σ i).2 / 2))))
  rw [pconst]
  unfold avg
  rw [mul_left_comm, Finset.mul_sum]
  exact mul_le_mul_right (Finset.sum_le_sum fun σ _ => halfBound (gogReal V σ) (fun _ => hV _ _)) _

private lemma benchmark : Opt .divisible (fun _ : Fin 2 => unitBuyer) = 1 := by
  apply IsGreatest.csSup_eq
  constructor
  · refine ⟨fun i _ => if i = 0 then 1 else 0, ⟨?_, ?_⟩, ?_⟩
    · intro i j; dsimp only; split <;> simp [Regime.dom]
    · intro j; simp
    · simp [unitBuyer]
  · rintro _ ⟨x, hx, rfl⟩; exact hx.2 0

private lemma gambleCompetitive : gamble.FDCompetitive (fun b => b = unitBuyer) (1/2) := by
  refine ⟨by norm_num, ?_⟩
  intro v hv
  have e : v = fun _ => unitBuyer := funext hv
  rw [e, benchmark, ENNReal.ofReal_one, mul_one]
  apply le_trans (pconst gamble.seed (ENNReal.ofReal (1/2))).symm.le
  apply lintegral_mono
  intro ω
  change Fin 2 at ω
  let f := fun π : Orders => ENNReal.ofReal (FD .divisible (fun _ => unitBuyer)
    (fdRun gamble ω π (fun _ => unitBuyer)))
  have h : 1 ≤ ∑ π, f π := by
    apply le_trans _ (Finset.single_le_sum (f := f) (fun _ _ => bot_le) (Finset.mem_univ (Equiv.swap 0 ω)))
    simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (wins ω)
  change ENNReal.ofReal (1/2) ≤ (Fintype.card Orders : ℝ≥0∞)⁻¹ * ∑ π, f π
  refine le_trans ?_ (mul_le_mul_right h _)
  norm_num [Orders, Fintype.card_perm, Nat.factorial, ENNReal.ofReal_div_of_pos]

private lemma replayZero :
    alg1Exp (replay gamble) shareHalf (Equiv.refl _) (fun _ _ => unitBuyer) = 0 := by
  apply noReplay
  intro π
  obtain ⟨ω, hω⟩ := lossSeed π
  refine ⟨ω, ?_⟩
  rw [pexpPi]
  have z (i : Fin 2) (j : Fin 1) :
      ((replay gamble).loc (π,ω) (fun _ => unitBuyer) i unitBuyer).1 j = 0 := by
    change fdRun gamble ω π (fun _ => unitBuyer) i j = 0
    rw [miss _ _ _ hω]; rfl
  have he (a : shareHalf.Ω) : pexpPi shareHalf.seed (m := 0) (fun rest =>
      avg (fun σ : Fin 2 → Equiv.Perm (Fin 3) => ENNReal.ofReal (∑ i, unitBuyer.v
        (alg1 (replay gamble) shareHalf (π,ω) (Fin.cons a rest) (Equiv.refl _)
          (fun _ => unitBuyer) (fun _ _ => unitBuyer) (fun _ => unitBuyer) i)))) = 0 := by
    rw [pexpPi]
    apply avgZero
    intro σ
    change ENNReal.ofReal (∑ i, ((replay gamble).loc (π,ω) (fun _ => unitBuyer) i unitBuyer).1 0 / 2) = 0
    simp [z]
  exact (congrArg (pexp shareHalf.seed) (funext he)).trans (pconst _ _)

theorem solution : ¬ (∀ (A : Regime) {n m k : ℕ} (hk : 1 ≤ k)
    (C : Buyer m → Prop) (hC : ∀ b, C b → b.Valid A)
    (F : FDAlg A n m) (S : KSPI A n k) (α β : ℝ)
    (hF : F.FDCompetitive C α) (hSv : S.Valid),
    (∀ (ω : (replay F).Ω) (ωs : Fin m → S.Ω) (ρ : Equiv.Perm (Fin n))
        (sc : Fin n → Buyer m) (s : Fin k → Fin n → Buyer m) (r : Fin n → Buyer m),
        (∀ t i, C (s t i)) → (∀ i, C (r i)) →
          Feasible A (alg1 (replay F) S ω ωs ρ sc s r)) ∧
    ∀ ρ : Equiv.Perm (Fin n), S.Competitive β ρ →
      ∀ V : Fin n → Fin (k + 2) → Buyer m, (∀ i t, C (V i t)) →
        ENNReal.ofReal (α * β / 2) * optExpK (A := A) V ≤
          alg1Exp (replay F) S ρ V) := by
  intro assumed
  have bad := (assumed .divisible (n := 2) (m := 1) (k := 1) le_rfl (fun b => b = unitBuyer)
    (fun b h => h.symm ▸ unitValid) gamble shareHalf _ _ gambleCompetitive shareValid).2
    _ shareCompetitive (fun _ _ => unitBuyer) (fun _ _ => rfl)
  rw [replayZero] at bad
  apply not_lt_of_ge bad
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (by norm_num)).ne' ?_
  apply ne_of_gt
  apply avgPos _ (fun _ => Equiv.refl _)
  exact ENNReal.ofReal_pos.mpr (by rw [benchmark]; norm_num)
