-- Prove2me | solution 1 for PopRAM.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-11T18:56:46.970578+00:00
-- url     : https://prove2.me/submissions/7f0f6d35-c34d-41b6-974e-7669ae47a17d

import Mathlib
import Definitions.hex_b1.hex_a6.Def_PopRAM_Protocol
import Definitions.hex_27.hex_99.Def_PopRAM_OutProtocol

set_option autoImplicit false
open MeasureTheory PopRAM Filter
open scoped ENNReal Topology

private theorem pairCard (n : ℕ) : Fintype.card (Pair n) = n * (n - 1) := by
  classical
  let s := (Finset.univ : Finset (Fin n)).offDiag
  let e : Pair n ≃ ↥s := Equiv.subtypeEquivRight fun p => by simp [s, Finset.mem_offDiag]
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.offDiag_card]
  simp [Nat.mul_sub]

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


private def tail {X : Type*} (ω : ℕ → X) (i : ℕ) := ω (i+1)
private def block {X : Type*} (E : Set X) (U : Set (ℕ → X)) : Set (ℕ → X) :=
  {ω | ω 0 ∈ E ∧ tail ω ∈ U}

private lemma blockMeas {X : Type*} [MeasurableSpace X] {E : Set X} {U : Set (ℕ → X)}
    (hE : MeasurableSet E) (hU : MeasurableSet U) : MeasurableSet (block E U) :=
  ((measurable_pi_apply 0) hE).inter ((show Measurable (tail (X := X)) by unfold tail; fun_prop) hU)

private lemma blockLaw {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ]
    {E : Set X} {U : Set (ℕ → X)} (hE : MeasurableSet E) (hU : MeasurableSet U) :
    let P := Measure.infinitePi (fun _ : ℕ => μ)
    P (block E U) = μ E * P U := by
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  have hpre : splice 1 ⁻¹' block E U =
      ((fun (ω : ℕ → X) => ω 0) ⁻¹' E) ×ˢ (tail ⁻¹' U) := by
    ext p
    have ht : tail (splice 1 p) = tail p.2 := by funext i; simp [tail,splice]
    change (splice 1 p 0 ∈ E ∧ tail (splice 1 p) ∈ U) ↔ _
    simp [ht,splice]
  have law := spliceLaw μ 1
  change P (block E U) = μ E * P U
  calc
    _ = ((P.prod P).map (splice 1)) (block E U) := by rw [law]
    _ = _ := by
      rw [Measure.map_apply (spliceMeas _) (blockMeas hE hU),hpre,Measure.prod_prod,
        ← Measure.map_apply (measurable_pi_apply 0) hE,
        ← Measure.map_apply (show Measurable (tail (X := X)) by unfold tail; fun_prop) hU]
      have htail : P.map tail = P := Measure.map_infinitePi_infinitePi_of_inj (by intro i j (h : i+1=j+1); omega)
      rw [htail, Measure.infinitePi_map_eval]


open OutState
private abbrev cnt {n : ℕ} (c : Fin n → OutState) (z : OutState) := countIn c (· = z)
private abbrev tick {n : ℕ} (c : Fin n → OutState) (p : Pair n) := step outδ c p

private theorem change {n : ℕ} (c : Fin n → OutState) (p : Pair n) (z : OutState) :
    cnt (tick c p) z + ((if c p.1.1 = z then 1 else 0) + (if c p.1.2 = z then 1 else 0)) =
    cnt c z + ((if (outδ (c p.1.1) (c p.1.2)).1 = z then 1 else 0) +
               (if (outδ (c p.1.1) (c p.1.2)).2 = z then 1 else 0)) := by
  classical
  obtain ⟨⟨i,j⟩,hne⟩ := p
  change i ≠ j at hne
  let f (a : Fin n) := if c a = z then 1 else 0
  let g (a : Fin n) := if tick c ⟨(i,j),hne⟩ a = z then 1 else 0
  have splitF (w : Fin n → ℕ) : ∑ a, w a =
      (∑ a ∈ (Finset.univ.erase i).erase j, w a) + w j + w i := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_erase.mpr ⟨hne.symm,Finset.mem_univ _⟩),
        Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have eq : ∑ a ∈ (Finset.univ.erase i).erase j, g a = ∑ a ∈ (Finset.univ.erase i).erase j, f a := by
    apply Finset.sum_congr rfl; intro a ha
    have hj := (Finset.mem_erase.mp ha).1
    have hi := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
    simp [g,f,tick,step,hi,hj]
  simp only [cnt,countIn,Finset.card_filter]
  change (∑ a, g a) + _ = (∑ a, f a) + _
  rw [splitF g,splitF f,eq]
  simp [f,g,tick,step,hne.symm]; omega

private theorem totals {n : ℕ} (c : Fin n → OutState) (p : Pair n) :
    cnt (tick c p) O + cnt (tick c p) S = cnt c O + cnt c S ∧
    cnt (tick c p) P + cnt (tick c p) S = cnt c P + cnt c S ∧
    cnt (tick c p) free + cnt c S = cnt c free + cnt (tick c p) S := by
  have h₁ := change c p O; have h₂ := change c p P
  have h₃ := change c p S; have h₄ := change c p free
  cases h : c p.1.1 <;> cases k : c p.1.2 <;> simp [h,k,outδ] at h₁ h₂ h₃ h₄ <;> omega

private def alive {n : ℕ} (c : Fin n → OutState) (b : Fin n) (t : ℕ) : Set (ℕ → Pair n) :=
  {ω | run outδ c ω t b = S}

private theorem unroll {n : ℕ} (c : Fin n → OutState) (ω : ℕ → Pair n) (t : ℕ) :
    run outδ c ω (t+1) = run outδ (tick c (ω 0)) (tail ω) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg (fun x => tick x (ω (t+1))) ih

private theorem decomp {n} (c : Fin n → OutState) (b : Fin n) (t : ℕ) :
    alive c b (t+1) = ⋃ p : Pair n, block {p} (alive (tick c p) b t) := by
  ext ω
  simp [alive,block,unroll]

private theorem measurableAlive {n} (c : Fin n → OutState) (b : Fin n) (t : ℕ) :
    MeasurableSet (alive c b t) := by
  induction t generalizing c with
  | zero => by_cases h : c b = S <;> simp [alive,run,h]
  | succ t ih => rw [decomp]; exact MeasurableSet.iUnion fun p => blockMeas MeasurableSet.of_discrete (ih _)

private theorem markIff {n} (c : Fin n → OutState) (p : Pair n) (b : Fin n) :
    tick c p b = S ↔ c b = S ∧ ¬ (p.1.1 = b ∧ c p.1.2 = free) := by
  obtain ⟨⟨i,j⟩,hne⟩ := p; change i ≠ j at hne
  by_cases h : b = i
  · subst b; cases hi : c i <;> cases hj : c j <;> simp_all [tick,step,outδ]
  · by_cases k : b = j
    · subst b; cases hi : c i <;> cases hj : c j <;> simp_all [tick,step,outδ]
    · simp [tick,step,h,k,Ne.symm h]

private theorem goodCard {n} (c : Fin n → OutState) (b : Fin n) (h : c b = S) :
    (Finset.univ.filter (fun p : Pair n => p.1.1 = b ∧ c p.1.2 = free)).card = cnt c free := by
  classical
  apply Finset.card_bij (fun p _ => p.1.2)
  · intro p hp; simpa using (Finset.mem_filter.mp hp).2.2
  · intro p hp q hq eq
    exact Subtype.ext (Prod.ext ((Finset.mem_filter.mp hp).2.1.trans (Finset.mem_filter.mp hq).2.1.symm) eq)
  · intro j hj
    have hj' : c j = free := (Finset.mem_filter.mp hj).2
    have ne : b ≠ j := by rintro rfl; simp_all
    exact ⟨⟨(b,j),ne⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,rfl,hj'⟩,rfl⟩

private theorem originally {n} (c : Fin n → OutState) (b : Fin n) (ω : ℕ → Pair n) (t : ℕ) :
    run outδ c ω t b = S → c b = S := by
  induction t with
  | zero => exact id
  | succ t ih => exact fun h => ih ((markIff _ _ b).mp h).1

private theorem survival {n : ℕ} (hn : 2 ≤ n) (k : ℝ) (hk : 0 < k) (b : Fin n) (t : ℕ)
    (c : Fin n → OutState) (slack : (cnt c S : ℝ) + k*n ≤ cnt c free) :
    (sched n).real (alive c b t) ≤ Real.exp (-(t : ℝ) * k / n) := by
  classical
  let μ := (pairPMF n hn).toMeasure
  let M := Measure.infinitePi (fun _ : ℕ => μ)
  have law : sched n = M := dif_pos hn
  rw [law]
  let N := Fintype.card (Pair n)
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have NN : N = n*(n-1) := pairCard n
  have Npos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by rw [NN]; exact Nat.mul_pos (by omega) (by omega))
  have atom (p : Pair n) : μ.real {p} = (N : ℝ)⁻¹ := by
    let : Nonempty (Pair n) := ⟨p⟩
    simp only [measureReal_def,μ,pairPMF,PMF.toMeasure_uniformOfFintype_apply _ MeasurableSet.of_discrete]
    simp [N]
  induction t generalizing c with
  | zero => simp
  | succ t ih =>
    by_cases mark : c b = S
    · let bad := Finset.univ.filter (fun p : Pair n => ¬(p.1.1 = b ∧ c p.1.2 = free))
      have card : cnt c free + bad.card = N := by
        rw [← goodCard c b mark]; exact Finset.card_filter_add_card_filter_not ..
      let E := Real.exp (-(t : ℝ)*k/n)
      have sum : M.real (alive c b (t+1)) ≤ ∑ p : Pair n, (if p ∈ bad then (N : ℝ)⁻¹ * E else 0) := by
        rw [decomp]; apply (measureReal_iUnion_fintype_le _).trans; apply Finset.sum_le_sum
        intro p _
        have sl : (cnt (tick c p) S : ℝ) + k * n ≤ cnt (tick c p) free := by
          have h : (cnt (tick c p) free : ℝ) + cnt c S = cnt c free + cnt (tick c p) S := by exact_mod_cast (totals c p).2.2
          linarith
        have eq : M.real (block {p} (alive (tick c p) b t)) = μ.real {p} * M.real (alive (tick c p) b t) := by
          simp only [measureReal_def,show M (block {p} (alive (tick c p) b t)) = _ from blockLaw μ MeasurableSet.of_discrete (measurableAlive ..), ENNReal.toReal_mul]; rfl
        rw [eq,atom]
        split_ifs with hp
        · exact mul_le_mul_of_nonneg_left (ih _ sl) (by positivity)
        · have hx : tick c p b ≠ S := by simpa [markIff,mark,bad] using hp
          have hempty : alive (tick c p) b t = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω h => hx (originally _ b ω t h)
          simp [hempty]
      have hmass : (bad.card : ℝ) / N ≤ 1 - k/n := by
        have hcard : (cnt c free : ℝ) + bad.card = N := by exact_mod_cast card
        have hnn : (N : ℝ) = (n : ℝ)*((n : ℝ)-1) := by rw [NN,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ n)]; norm_num
        apply (div_le_iff₀ Npos).mpr
        rw [sub_mul,one_mul,hnn,← mul_assoc,div_mul_cancel₀ _ npos.ne']
        have hs0 : (0 : ℝ) ≤ cnt c S := by positivity
        linarith
      calc
        _ ≤ _ := sum
        _ = ((bad.card : ℝ)/N) * E := by rw [← Finset.sum_filter]; simp [div_eq_mul_inv, mul_assoc]
        _ ≤ Real.exp (-k/n) * E := by
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          exact hmass.trans (by simpa [sub_eq_add_neg,neg_div,add_comm] using Real.add_one_le_exp (-k/n))
        _ = _ := by rw [show E = _ from rfl, ← Real.exp_add]; congr 1; push_cast; ring
    · have hempty : alive c b (t+1) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω h => mark (originally _ b ω (t+1) h)
      simp [hempty, (Real.exp_pos _).le]

theorem solution (C : ℝ) (hC : 1 < C) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ c₀ : Fin n → OutState,
      (countIn c₀ (· = OutState.S) : ℝ) + (1 - 1 / C) * n ≤ countIn c₀ (· = OutState.free) →
      sched n {ω | ¬ ∃ t : ℕ, (t : ℝ) ≤ c * n * Real.logb 2 n ∧
          ∀ b, run outδ c₀ ω t b ≠ OutState.S} ≤ whpBound n η ∧
      ∀ ω t,
        countIn (run outδ c₀ ω t) (· = OutState.O) + countIn (run outδ c₀ ω t) (· = OutState.S)
          = countIn c₀ (· = OutState.O) + countIn c₀ (· = OutState.S) ∧
        countIn (run outδ c₀ ω t) (· = OutState.P) + countIn (run outδ c₀ ω t) (· = OutState.S)
          = countIn c₀ (· = OutState.P) + countIn c₀ (· = OutState.S) := by
  let k := 1 - 1/C
  have hk : 0 < k := sub_pos.mpr ((div_lt_one (by linarith : 0 < C)).mpr hC)
  refine ⟨(η+1)/k * Real.log 2 + 1,2,?_⟩
  intro n hn c₀ slack
  have npos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have n2 : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have l2 := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have ln := Real.log_le_log (by norm_num : (0 : ℝ) < 2) n2
  let T := ⌈(η+1)/k * n * Real.log n⌉₊
  have lo : (η+1)/k * n * Real.log n ≤ T := Nat.le_ceil _
  have budget : (T : ℝ) ≤ ((η+1)/k * Real.log 2 + 1) * n * Real.logb 2 n := by
    have hi := Nat.ceil_lt_add_one (show 0 ≤ (η+1)/k*n*Real.log n by positivity)
    have hunit : 1 ≤ (n : ℝ) * (Real.log n / Real.log 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith) ((one_le_div l2).mpr ln)
    change (⌈_⌉₊ : ℝ) ≤ _
    rw [Real.logb,add_mul,add_mul,one_mul]
    have eq : ((η+1)/k * Real.log 2 * n) * (Real.log n / Real.log 2) = (η+1)/k*n*Real.log n := by field_simp
    rw [eq]; linarith
  constructor
  · have inst : IsProbabilityMeasure (sched n) := by rw [sched,dif_pos hn]; infer_instance
    let miss := {ω : ℕ → Pair n | ¬∃ t : ℕ, (t : ℝ) ≤ ((η+1)/k * Real.log 2 + 1)*n*Real.logb 2 n ∧
      ∀ b, run outδ c₀ ω t b ≠ S}
    have sub : miss ⊆ ⋃ b : Fin n, alive c₀ b T := by
      intro ω hw; by_contra h
      apply hw; refine ⟨T,budget,?_⟩; intro b hb; exact h (Set.mem_iUnion.mpr ⟨b,hb⟩)
    change sched n miss ≤ ENNReal.ofReal _
    apply (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (Real.rpow_nonneg npos.le _)).mpr
    change (sched n).real miss ≤ _
    have time : -(T : ℝ)*k/n ≤ -(η+1)*Real.log n := by
      apply (div_le_iff₀ npos).mpr
      have h := mul_le_mul_of_nonneg_right lo hk.le
      have eq : (η+1)/k*n*Real.log n*k = (η+1)*Real.log n*n := by field_simp
      rw [eq] at h; linarith
    calc
      _ ≤ (sched n).real (⋃ b : Fin n, alive c₀ b T) := measureReal_mono sub
      _ ≤ ∑ b : Fin n, (sched n).real (alive c₀ b T) := measureReal_iUnion_fintype_le _
      _ ≤ ∑ _b : Fin n, Real.exp (-(T : ℝ)*k/n) := Finset.sum_le_sum fun b _ => survival hn k hk b T c₀ slack
      _ = (n : ℝ) * Real.exp (-(T : ℝ)*k/n) := by simp
      _ ≤ (n : ℝ) * Real.exp (-(η+1)*Real.log n) := by gcongr
      _ = _ := by
        rw [Real.rpow_def_of_pos npos]
        conv_lhs => lhs; rw [← Real.exp_log npos]
        rw [← Real.exp_add]; congr 1; ring
  · intro ω t
    induction t with
    | zero => exact ⟨rfl,rfl⟩
    | succ t ih =>
      have eq := totals (run outδ c₀ ω t) (ω t)
      exact ⟨eq.1.trans ih.1,eq.2.1.trans ih.2⟩

