-- Prove2me | solution 1 for TCS7167PackedSubsetSum.public_recovery_advantage
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T07:47:10.557631+00:00
-- url     : https://prove2.me/submissions/72bb7e8a-9997-4678-9e10-a3afa4701064

import Definitions.hex_69.hex_11.Def_TCS7167_PlantedSubsetSum
import Mathlib.Analysis.SpecificLimits.Normed

namespace TCS7167PackedSubsetSum
open Atlas500.B
open scoped BigOperators
variable {n : ℕ} {R : Type} [AddCommGroup R] [Fintype R] [DecidableEq R]

def collisions (x z : Cube n) : Finset (Fin n → R) :=
  Finset.univ.filter fun a => value a x = value a z

omit [Fintype R] [DecidableEq R] in
/-- All nonpivot coordinates of a collision determine its pivot coordinate. -/
private theorem pivot_unique {x z : Cube n} {i : Fin n} (hi : x i ≠ z i)
    {a b : Fin n → R} (ha : value a x = value a z) (hb : value b x = value b z)
    (h : ∀ j, j ≠ i → a j = b j) : a i = b i := by
  let rest := fun (c : Fin n → R) (s : Cube n) =>
    ∑ j ∈ Finset.univ.erase i, if s j then c j else 0
  have expand (c : Fin n → R) (s : Cube n) :
      value c s = rest c s + (if s i then c i else 0) :=
    (Finset.sum_erase_add _ _ (Finset.mem_univ i)).symm
  have same (s : Cube n) : rest a s = rest b s :=
    Finset.sum_congr rfl fun j hj => by rw [h j (Finset.mem_erase.mp hj).1]
  simp only [expand, same] at ha hb
  cases hx : x i <;> cases hz : z i <;> simp_all
  exact add_left_cancel (ha.trans hb.symm)

theorem pair_collision_count {x z : Cube n} (hne : x ≠ z) :
    (collisions (R := R) x z).card * Fintype.card R ≤ Fintype.card (Fin n → R) := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ z i := by
    by_contra! h
    exact hne (funext h)
  let C := collisions (R := R) x z
  let encode (p : C × R) := Function.update (p.1.val) i p.2
  have inj : Function.Injective encode := by
    rintro ⟨a,u⟩ ⟨b,v⟩ he
    have huv : u = v := by simpa [encode] using congrFun he i
    have hrest (j : Fin n) (hj : j ≠ i) : a.val j = b.val j := by
      simpa [encode, Function.update_of_ne hj] using congrFun he j
    have hp := pivot_unique hi (Finset.mem_filter.mp a.property).2
      (Finset.mem_filter.mp b.property).2 hrest
    have hab : a = b := Subtype.ext (funext fun j => by
      by_cases hj : j = i
      · simpa [hj] using hp
      · exact hrest j hj)
    cases hab
    cases huv
    rfl
  simpa [C] using Fintype.card_le_of_injective encode inj

/-- Weight vectors for which the fixed plant has another representation. -/
def ambiguous (x : Cube n) : Finset (Fin n → R) :=
  (Finset.univ.erase x).biUnion (collisions (R := R) x)

theorem ambiguity_count (x : Cube n) :
    (ambiguous (R := R) x).card * Fintype.card R ≤
      (2^n - 1) * Fintype.card (Fin n → R) := by
  let others := Finset.univ.erase x
  calc
    _ ≤ (∑ z ∈ others, (collisions (R := R) x z).card) * Fintype.card R :=
      Nat.mul_le_mul_right _ Finset.card_biUnion_le
    _ = _ := Finset.sum_mul ..
    _ ≤ ∑ _z ∈ others, Fintype.card (Fin n → R) :=
      Finset.sum_le_sum fun z hz => pair_collision_count (Finset.mem_erase.mp hz).1.symm
    _ = _ := by simp [others, Finset.card_erase_of_mem]

/-- Applies pointwise to each choice of inverter coins and each fixed plant. -/
theorem different_preimage_is_ambiguous {a : Fin n → R} {x z : Cube n}
    (hz : value a z = value a x) (hne : z ≠ x) : a ∈ ambiguous x :=
  Finset.mem_biUnion.mpr ⟨z, Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩,
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hz.symm⟩⟩

/-- With n+s bits per weight the probability of ambiguity is at most 2⁻ˢ. -/
theorem ambiguity_fraction (n s : ℕ) (x : Cube n) :
    let R := ZMod (2^(n+s))
    ((ambiguous (R := R) x).card : ℝ) / Fintype.card (Fin n → R) ≤ 1 / (2:ℝ)^s := by
  dsimp only
  have h := ambiguity_count (R := ZMod (2^(n+s))) x
  rw [ZMod.card] at h
  have h' := h.trans (Nat.mul_le_mul_right _ (Nat.sub_le (2^n) 1))
  conv_lhs at h' => rhs; rw [pow_add]
  have hc : (ambiguous (R := ZMod (2^(n+s))) x).card * 2^s ≤
      Fintype.card (Fin n → ZMod (2^(n+s))) := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 2^n)
    simpa [Nat.mul_left_comm, Nat.mul_assoc, Nat.mul_comm] using h'
  apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos)
    (by positivity : 0 < (2:ℝ)^s)).mpr
  simpa only [one_mul] using (show ((ambiguous (R := ZMod (2^(n+s))) x).card : ℝ) * 2^s ≤
      Fintype.card (Fin n → ZMod (2^(n+s))) by exact_mod_cast hc)

theorem expected_ambiguity (N : ℕ) (x : Plant (level N)) :
    avg (fun a : Weights (level N) => indicator (a ∈ ambiguous x)) ≤ 1/(2:ℝ)^(level N) := by
  convert ambiguity_fraction (items (level N)) (level N) x using 1
  unfold avg indicator
  congr 1
  classical
  convert Finset.sum_boole (R := ℝ) (fun a : Weights (level N) => a ∈ ambiguous x) Finset.univ using 1
  · apply Finset.sum_congr rfl
    intro a _
    by_cases h : a ∈ ambiguous x <;> simp [h]
  · simp
    rfl

private theorem next_budget (N : ℕ) : N < budget (level N + 1) := by
  by_contra! h
  have hh : level N + 1 ≤ budget (level N + 1) := by
    unfold budget items
    exact (Nat.le_self_pow (by decide : 2 ≠ 0) _).trans (Nat.le_add_right _ _)
  exact Nat.findGreatest_is_greatest (P := fun j => budget j ≤ N)
    (Nat.lt_succ_self (level N)) (hh.trans h) h

private theorem budget_poly (k : ℕ) (hk : 4 ≤ k) : budget (k+1) ≤ k^8 := by
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le hk
  simp only [budget, items, width]
  ring_nf
  omega

theorem level_loss_negligible : negligible (fun N => 1 / (2:ℝ)^level N) := by
  intro d _
  obtain ⟨K,hK⟩ := ((tendsto_pow_const_div_const_pow_of_one_lt (8*d)
    (by norm_num : (1:ℝ)<2)).eventually_lt_const (by norm_num : (0:ℝ)<1)).exists_forall_of_atTop
  let L := max 4 K
  refine ⟨max L (budget L), fun N hN => ?_⟩
  have hL : L ≤ level N := Nat.le_findGreatest (P := fun j => budget j ≤ N)
    ((le_max_left ..).trans hN) ((le_max_right ..).trans hN)
  have h4 : 4 ≤ level N := (le_max_left ..).trans hL
  have hN' : (N:ℝ) ≤ (level N : ℝ)^8 := by
    exact_mod_cast (next_budget N).le.trans (budget_poly _ h4)
  have hpow := (div_lt_iff₀ (by positivity : (0:ℝ)<2^level N)).mp
    (hK (level N) ((le_max_right ..).trans hL))
  have hpos : (0:ℝ)<N := by exact_mod_cast (show 0<N by dsimp [L] at hN; omega)
  apply one_div_le_one_div_of_le (pow_pos hpos d)
  calc
    (N:ℝ)^d ≤ ((level N : ℝ)^8)^d := pow_le_pow_left₀ (by positivity) hN' _
    _ = _ := (pow_mul ..).symm
    _ ≤ _ := by simpa using hpow.le

end TCS7167PackedSubsetSum

namespace TCS7167PublicRecovery
open Atlas500.B TCS7167PackedSubsetSum
open scoped BigOperators

noncomputable def check (S : Sampler Word Word) (N : ℕ) (a : Weights (level N))
    (t : Residue (level N)) : ℝ :=
  mean S id (tuple [unary N,output N a t,[]]) (fun z => indicator (value a (guess N z) = t))

noncomputable def uniformCheck (S : Sampler Word Word) (N : ℕ) : ℝ :=
  avg fun a => avg fun t => check S N a t

noncomputable def plantedCheck (S : Sampler Word Word) (N : ℕ) : ℝ :=
  avg fun x => avg fun a => check S N a (value a x)

private theorem sum_fiber {X Y : Type} [Fintype X] [DecidableEq X] [DecidableEq Y]
    (f : X → Y) (g : X) (t : Y) :
    indicator (f g = t) = ∑ x, if f x = t then indicator (g = x) else 0 := by
  classical
  calc
    _ = ∑ x, if g = x then indicator (f g = t) else 0 := by simp
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : g = x
      · subst x; by_cases ht : f g = t <;> simp [indicator,ht]
      · simp [indicator,hx]

private theorem mean_sum {X : Type} [Fintype X] (S : Sampler Word Word)
    (w : Word) (f : X → Word → ℝ) :
    mean S id w (fun z => ∑ x, f x z) = ∑ x, mean S id w (f x) := by
  unfold mean dollars
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

private theorem sum_checked (S : Sampler Word Word) (N : ℕ) (a : Weights (level N)) :
    ∑ t, check S N a t =
      ∑ x, mean S id (tuple [unary N,output N a (value a x),[]])
        (fun z => indicator (guess N z = x)) := by
  classical
  let mass := fun (t : Residue (level N)) (x : Plant (level N)) =>
    mean S id (tuple [unary N,output N a t,[]]) (fun z => indicator (guess N z = x))
  have h (t : Residue (level N)) : check S N a t =
      ∑ x, if value a x = t then mass t x else 0 := by
    unfold check
    conv_lhs => arg 4; ext z; rw [sum_fiber (value a) (guess N z) t]
    rw [mean_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : value a x = t <;> simp [he,mass,mean,dollars]
  simp_rw [h]
  rw [Finset.sum_comm]
  simp [mass]

private theorem avg_comm {A B : Type} [Fintype A] [Fintype B] (f : A → B → ℝ) :
    avg (fun a => avg (f a)) = avg (fun b => avg (fun a => f a b)) := by
  unfold avg
  simp only [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_comm]
  ring

/-- Uniform-target validity is the exact planted recovery probability divided
by the redundancy factor. The proof allows arbitrary samplers and coin lengths. -/
theorem uniform_eq (S : Sampler Word Word) (N : ℕ) :
    uniformCheck S N = recovery S N / (2:ℝ)^(level N) := by
  unfold uniformCheck recovery
  rw [avg_comm (fun x a => mean S id (tuple [unary N,output N a (value a x),[]])
    (fun z => indicator (guess N z = x)))]
  have hf (a : Weights (level N)) : avg (fun t => check S N a t) =
      (avg (fun x => mean S id (tuple [unary N,output N a (value a x),[]])
        (fun z => indicator (guess N z = x)))) / (2:ℝ)^level N := by
    unfold avg
    rw [sum_checked S N a]
    simp only [Residue,ZMod.card,Plant,Cube,Fintype.card_fun,Fintype.card_bool,
      Fintype.card_fin,width,pow_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
    ring
  simp_rw [hf]
  simp only [avg,div_eq_mul_inv,← Finset.sum_mul]
  ring

private theorem avg_mono {X : Type} [Fintype X] {f g : X → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => h x) (by positivity)

theorem recovery_le_planted (S : Sampler Word Word) (N : ℕ) :
    recovery S N ≤ plantedCheck S N := by
  unfold recovery plantedCheck
  apply avg_mono
  intro x
  apply avg_mono
  intro a
  unfold check mean dollars
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro r _
  unfold indicator
  dsimp only
  split_ifs <;> simp_all

/-- Every sampler induces a validity test by checking its returned selector.
Its signed planted-minus-uniform advantage controls exact recovery. -/
theorem advantage_lower (S : Sampler Word Word) (N : ℕ) :
    (1-1/(2:ℝ)^level N)*recovery S N ≤ plantedCheck S N - uniformCheck S N := by
  rw [uniform_eq]
  calc
    _ = recovery S N - recovery S N / 2^level N := by ring
    _ ≤ _ := sub_le_sub_right (recovery_le_planted S N) _

private theorem avg_add_const {X : Type} [Fintype X] [Nonempty X] (f : X → ℝ) (c : ℝ) :
    avg (fun x => f x + c) = avg f + c := by
  simp [avg,Finset.sum_add_distrib,add_div,nsmul_eq_mul,Fintype.card_ne_zero]

theorem planted_le_recovery (S : Sampler Word Word) (N : ℕ) :
    plantedCheck S N ≤ recovery S N + 1/(2:ℝ)^level N := by
  unfold plantedCheck recovery
  rw [← avg_add_const]
  apply avg_mono
  intro x
  let exactProb := fun a : Weights (level N) => mean S id
    (tuple [unary N,output N a (value a x),[]]) (fun z => indicator (guess N z = x))
  let amb := fun a : Weights (level N) => indicator (a ∈ ambiguous x)
  calc
    _ ≤ avg (fun a => exactProb a + amb a) := by
      apply avg_mono
      intro a
      simp only [check,exactProb,mean]
      let w := tuple [unary N,output N a (value a x),[]]
      let f := fun r : Cube (randLen S id w) => S.sample w (List.ofFn r)
      have davg (g : Cube (randLen S id w) → ℝ) : dollars _ g = avg g := by
        simp [avg,dollars,Cube]
      rw [davg,davg,← avg_add_const]
      apply avg_mono
      intro r
      change indicator (value a (guess N (f r)) = value a x) ≤
        indicator (guess N (f r) = x) + indicator (a ∈ ambiguous x)
      unfold indicator
      split_ifs <;> first | linarith | grind [different_preimage_is_ambiguous]
    _ = avg exactProb + avg amb := by simp [avg,Finset.sum_add_distrib,add_div]
    _ ≤ _ := add_le_add (le_refl _) (expected_ambiguity N x)

private theorem recovery_nonneg (S : Sampler Word Word) (N : ℕ) : 0 ≤ recovery S N := by
  unfold recovery avg mean dollars
  iterate 3
    apply div_nonneg _ (by positivity)
    apply Finset.sum_nonneg
    intro _ _
    try dsimp only
  unfold indicator
  split <;> norm_num

private theorem twice_negligible {f : ℕ → ℝ} (h : negligible f) :
    negligible (fun n => 2 * f n) := by
  intro d hd
  obtain ⟨K,hK⟩ := h (d+1) (by omega)
  refine ⟨max 2 K, fun n hn => ?_⟩
  have hn2 : 2 ≤ (n : ℝ) := by exact_mod_cast (show 2 ≤ n by omega)
  have hpos : 0 < (n:ℝ)^d := pow_pos (by linarith) _
  have hh := hK n (by omega)
  have he : 2 * (1 / (n:ℝ)^(d+1)) ≤ 1 / (n:ℝ)^d := by
    rw [pow_succ]
    field_simp
    nlinarith
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2)).trans he

private theorem add_negligible {f g : ℕ → ℝ} (hf : negligible f) (hg : negligible g) :
    negligible (fun n => f n + g n) := by
  have hmax : negligible (fun n => max (f n) (g n)) := by
    intro d hd
    obtain ⟨K,hK⟩ := hf d hd
    obtain ⟨L,hL⟩ := hg d hd
    exact ⟨max K L,fun n hn => max_le (hK n (by omega)) (hL n (by omega))⟩
  intro d hd
  obtain ⟨K,hK⟩ := twice_negligible hmax d hd
  exact ⟨K,fun n hn => le_trans (by linarith [le_max_left (f n) (g n),le_max_right (f n) (g n)]) (hK n hn)⟩

/-- Search hardness is equivalent to negligible advantage for the tests
which validate the output of a fast sampler on the given public challenge. -/
theorem hardness_iff :
    PlantedHard ↔ ∀ S : Sampler Word Word, fastSampler id id S →
      negligible (fun N => plantedCheck S N - uniformCheck S N) := by
  constructor
  · intro h S hs d hd
    obtain ⟨K,hK⟩ := add_negligible (h S hs) level_loss_negligible d hd
    refine ⟨K,fun N hn => ?_⟩
    have hp := planted_le_recovery S N
    dsimp only
    rw [uniform_eq]
    have hpos := div_nonneg (recovery_nonneg S N) (by positivity : (0:ℝ) ≤ 2^level N)
    have hb := hK N hn
    dsimp only at hb
    linarith
  · intro h S hs d hd
    obtain ⟨K,hK⟩ := twice_negligible (h S hs) d hd
    refine ⟨max K 3,fun N hn => ?_⟩
    have hk : 1 ≤ level N := Nat.le_findGreatest (P := fun j => budget j ≤ N)
      (by omega) (by change 3 ≤ N; omega)
    have htwo : (2:ℝ) ≤ 2^level N := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk
    have hhalf : 1/(2:ℝ)^level N ≤ 1/2 := one_div_le_one_div_of_le (by norm_num) htwo
    have hl := advantage_lower S N
    have hh := mul_le_mul_of_nonneg_right hhalf (recovery_nonneg S N)
    apply le_trans _ (hK N (by omega))
    dsimp only
    nlinarith

end TCS7167PublicRecovery

open Atlas500.B TCS7167PackedSubsetSum

theorem solution :
  let check := fun (S : Sampler Word Word) (N : ℕ) (a : Weights (level N)) (t : Residue (level N)) =>
    mean S id (tuple [unary N, output N a t, []]) (fun z => indicator (value a (guess N z) = t))
  let U := fun S N => avg fun a => avg fun t => check S N a t
  let P := fun S N => avg fun x => avg fun a => check S N a (value a x)
  (∀ S N, U S N = recovery S N / (2:ℝ)^(level N) ∧
    recovery S N ≤ P S N ∧ P S N ≤ recovery S N + 1/(2:ℝ)^(level N)) ∧
  (PlantedHard ↔ ∀ S : Sampler Word Word, fastSampler id id S →
    negligible (fun N => P S N - U S N)) := by
  exact ⟨fun S N => ⟨TCS7167PublicRecovery.uniform_eq S N,
    TCS7167PublicRecovery.recovery_le_planted S N, TCS7167PublicRecovery.planted_le_recovery S N⟩,
    TCS7167PublicRecovery.hardness_iff⟩
