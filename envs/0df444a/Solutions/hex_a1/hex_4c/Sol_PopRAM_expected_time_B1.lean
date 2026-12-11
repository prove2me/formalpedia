-- Prove2me | solution 1 for PopRAM.expected_time_B1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-11T17:34:16.628038+00:00
-- url     : https://prove2.me/submissions/fcc64fb4-6e2b-489d-ab55-6de1a49d5e00

import Mathlib
import Definitions.hex_b1.hex_a6.Def_PopRAM_Protocol

set_option autoImplicit false
open MeasureTheory PopRAM
open scoped ENNReal

local instance : MeasurableSpace ℕ∞ := borel _
local instance : BorelSpace ℕ∞ := ⟨rfl⟩

private def splice {X : Type*} (k : ℕ) (p : (ℕ → X) × (ℕ → X)) (i : ℕ) : X :=
  if i < k then p.1 i else p.2 i

private lemma spliceMeas {X : Type*} [MeasurableSpace X] (k : ℕ) : Measurable (splice (X := X) k) := by
  apply measurable_pi_lambda; intro i
  by_cases h : i < k <;> simp [splice,h] <;> fun_prop

private lemma spliceLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] (k : ℕ) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    (P.prod P).map (splice k) = P := by
  dsimp only
  apply Measure.eq_infinitePi
  intro s t ht
  classical
  let l := s.filter (· < k)
  let r := s.filter (fun i => ¬ i < k)
  have pre : splice k ⁻¹' Set.pi (s : Set ℕ) t = (Set.pi (l : Set ℕ) t) ×ˢ (Set.pi (r : Set ℕ) t) := by
    ext p; simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, l,r, Finset.mem_filter]
    constructor
    · intro h; exact ⟨fun i hi => by simpa [splice,hi.2] using h i hi.1,
                       fun i hi => by simpa [splice,hi.2] using h i hi.1⟩
    · rintro ⟨hl,hr⟩ i hi
      by_cases hk : i < k
      · simpa [splice,hk] using hl i ⟨hi,hk⟩
      · simpa [splice,hk] using hr i ⟨hi,hk⟩
  have hmeas := (measurableSet_pi s.countable_toSet).2 (Or.inl fun i _ => ht i)
  rw [Measure.map_apply (spliceMeas k) hmeas, pre, Measure.prod_prod,
      Measure.infinitePi_pi _ (fun i _ => ht i), Measure.infinitePi_pi _ (fun i _ => ht i)]
  exact Finset.prod_filter_mul_prod_filter_not s (· < k) _

variable {Q : Type*} {n : ℕ} (δ : Q → Q → Q × Q) (c : Fin n → Q) (S : Set (Fin n → Q))

private lemma agreeRun (ω ω' : ℕ → Pair n) (t : ℕ) (h : ∀ i < t, ω i = ω' i) :
    run δ c ω t = run δ c ω' t := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [run]; rw [ih (fun i hi => h i (by omega)), h t (by omega)]

private lemma reachableRun (ω : ℕ → Pair n) (t : ℕ) : Reachable δ c (run δ c ω t) := by
  induction t with
  | zero => exact Relation.ReflTransGen.refl
  | succ t ih => exact ih.tail ⟨ω t,rfl⟩

private lemma tailHit (ω : ℕ → Pair n) (k : ℕ) : (k : ℕ∞) < hit δ c S ω ↔ ∀ i ≤ k, run δ c ω i ∉ S := by
  rw [← ENat.natCast_add_one_le_iff, hit]; simp only [le_iInf_iff]
  constructor
  · intro h i hik hi; have hb : k+1 ≤ i := by exact_mod_cast h i hi
    omega
  · intro h i hi; have hki : k+1 ≤ i := by by_contra! lt; exact h i (by omega) hi
    exact_mod_cast hki

private lemma hitBy (ω : ℕ → Pair n) (k : ℕ) : hit δ c S ω ≤ k ↔ ∃ i ≤ k, run δ c ω i ∈ S := by
  rw [← not_lt, tailHit]; push Not; rfl

private lemma runSetMeas [Nonempty (Pair n)] (i : ℕ) : MeasurableSet {ω | run δ c ω i ∈ S} := by
  classical
  let pick (ω : ℕ → Pair n) (t : Fin i) := ω t
  let ext (v : Fin i → Pair n) (t : ℕ) := if h : t < i then v ⟨t,h⟩ else Classical.choice ‹Nonempty (Pair n)›
  have hm : Measurable pick := by unfold pick; fun_prop
  have : {ω | run δ c ω i ∈ S} = pick ⁻¹' {v | run δ c (ext v) i ∈ S} := by
    ext ω; apply iff_of_eq; change (run δ c ω i ∈ S) = (run δ c (ext (pick ω)) i ∈ S)
    rw [agreeRun δ c ω (ext (pick ω)) i (fun t ht => by simp [ext,pick,ht])]
  rw [this]; exact hm (Set.to_countable _).measurableSet

private lemma hitMeas [Nonempty (Pair n)] : Measurable (hit δ c S) := by
  classical
  have eq : hit δ c S = fun ω => ⨅ i : ℕ, if run δ c ω i ∈ S then (i : ℕ∞) else ⊤ := by
    funext ω; unfold hit; congr 1; funext i; by_cases h : run δ c ω i ∈ S <;> simp [h]
  rw [eq]; apply Measurable.iInf; intro i
  exact measurable_const.ite (runSetMeas δ c S i) measurable_const

private lemma restarted (u v : ℕ → Pair n) (A j : ℕ) :
    run δ c (splice A (u,v)) (A+j) = run δ (run δ c u A) (fun i => v (A+i)) j := by
  induction j with
  | zero => exact agreeRun δ c _ u A (fun i hi => by simp [splice,hi])
  | succ j ih =>
    change step δ (run δ c (splice A (u,v)) (A+j)) (splice A (u,v) (A+j)) = step δ _ (v (A+j))
    rw [ih]; simp [splice]

private lemma runBound (u v : ℕ → Pair n) (A : ℕ) :
    hit δ c S (splice A (u,v)) ≤ (A : ℕ∞) + hit δ (run δ c u A) S (fun i => v (A+i)) := by
  generalize hh : hit δ (run δ c u A) S (fun i => v (A+i)) = t
  induction t using WithTop.recTopCoe with
  | top => change _ ≤ (A : ℕ∞) + ⊤; simp
  | coe j =>
    obtain ⟨i,hi,hs⟩ := (hitBy δ (run δ c u A) S _ j).mp hh.le
    change _ ≤ (A : ℕ∞) + (j : ℕ∞)
    rw [← Nat.cast_add]
    exact (hitBy δ c S _ _).mpr ⟨A+i,by omega, by rwa [restarted]⟩

theorem solution {Q : Type*} {n : ℕ} (δ : Q → Q → Q × Q) (c₀ : Fin n → Q)
    (S : Set (Fin n → Q)) (A : ℕ) (ε D : ℝ≥0∞)
    (hA : sched n {ω | (A : ℕ∞) < hit δ c₀ S ω} ≤ ε)
    (hD : ∀ c, Reachable δ c₀ c → ∫⁻ ω, (hit δ c S ω : ℝ≥0∞) ∂(sched n) ≤ D) :
    ∫⁻ ω, (hit δ c₀ S ω : ℝ≥0∞) ∂(sched n) ≤ (A : ℝ≥0∞) + ε * D := by
  classical
  by_cases hn : 2 ≤ n
  · let P := sched n
    let : IsProbabilityMeasure P := by dsimp [P,sched]; rw [dif_pos hn]; infer_instance
    let : Nonempty (Pair n) := ⟨⟨(⟨0,by omega⟩,⟨1,by omega⟩),by simp [Fin.ext_iff]⟩⟩
    let H := fun c (ω : ℕ → Pair n) => (hit δ c S ω : ℝ≥0∞)
    let bad := {ω | (A : ℕ∞) < hit δ c₀ S ω}
    have hm (c) : Measurable (H c) := (measurable_of_countable _).comp (hitMeas δ c S)
    have hb : MeasurableSet bad := measurableSet_lt measurable_const (hitMeas δ c₀ S)
    have law : (P.prod P).map (splice A) = P := by dsimp [P,sched]; rw [dif_pos hn]; exact spliceLaw _ A
    have shift : P.map (fun (ω : ℕ → Pair n) i => ω (A+i)) = P := by
      dsimp [P,sched]; rw [dif_pos hn]; exact Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : A+i = A+j); omega)
    change (∫⁻ ω, H c₀ ω ∂P) ≤ _
    calc
      _ = ∫⁻ u, ∫⁻ v, H c₀ (splice A (u,v)) ∂P ∂P := by
        calc
          _ = ∫⁻ p, H c₀ (splice A p) ∂(P.prod P) := by rw [← lintegral_map (hm _) (spliceMeas A), law]
          _ = _ := lintegral_prod _ ((hm _).comp (spliceMeas A)).aemeasurable
      _ ≤ ∫⁻ u, ((A : ℝ≥0∞) + bad.indicator (fun _ => D) u) ∂P := by
        apply lintegral_mono; intro u
        change (∫⁻ v, H c₀ (splice A (u,v)) ∂P) ≤ (A : ℝ≥0∞) + bad.indicator (fun _ => D) u
        by_cases hu : u ∈ bad
        · rw [Set.indicator_of_mem hu]
          calc
            _ ≤ ∫⁻ v, ((A : ℝ≥0∞) + H (run δ c₀ u A) (fun i => v (A+i))) ∂P := by
              apply lintegral_mono; intro v
              simpa [H, ENat.toENNReal_add] using ENat.toENNReal_mono (runBound δ c₀ S u v A)
            _ = (A : ℝ≥0∞) + ∫⁻ v, H (run δ c₀ u A) v ∂P := by
              rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
                  ← lintegral_map (hm _) (show Measurable (fun (v : ℕ → Pair n) i => v (A+i)) by fun_prop), shift]
            _ ≤ _ := add_le_add_right (hD _ (reachableRun δ c₀ u A)) _
        · rw [Set.indicator_of_notMem hu, add_zero]
          have he : hit δ c₀ S u ≤ A := not_lt.mp hu
          obtain ⟨i, hi, hs⟩ := (hitBy δ c₀ S u A).mp he
          calc
            _ ≤ ∫⁻ _ : ℕ → Pair n, (A : ℝ≥0∞) ∂P := by
              apply lintegral_mono; intro v
              have hh := (hitBy δ c₀ S (splice A (u,v)) A).mpr ⟨i,hi, by
                rwa [agreeRun δ c₀ _ u i (fun j hj => by simp [splice, show j < A by omega])]⟩
              exact ENat.toENNReal_mono hh
            _ = _ := by simp
      _ = (A : ℝ≥0∞) + P bad * D := by
        rw [lintegral_add_left measurable_const, lintegral_indicator hb]; simp [mul_comm]
      _ ≤ _ := add_le_add_right (mul_le_mul_left hA D) _
  · simp [sched, hn]
