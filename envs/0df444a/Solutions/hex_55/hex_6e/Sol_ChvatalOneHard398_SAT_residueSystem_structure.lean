-- Prove2me | solution 1 for ChvatalOneHard398.SAT.residueSystem_structure
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:40:29.757787+00:00
-- url     : https://prove2.me/submissions/a81a0272-e51f-4c52-82df-2149f339c491

import Mathlib
import Definitions.hex_d3.hex_71.Def_ChvatalOneHard398_SAT_Residue
import Theorems.hex_4d.hex_4a.Thm_ChvatalOneHard398_SAT_lemma_20_core
open ChvatalOneHard398.SAT
open scoped BigOperators
namespace P24B
theorem foldl_max_ge (l : List ℕ) : ∀ init : ℕ, init ≤ l.foldl max init ∧ ∀ x ∈ l, x ≤ l.foldl max init := by
  induction l with
  | nil => intro init; simp
  | cons a l ih =>
    intro init
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp]
    obtain ⟨h1, h2⟩ := ih (max init a)
    exact ⟨le_trans (le_max_left _ _) h1, le_trans (le_max_right _ _) h1, h2⟩
theorem le_pmax (a : Params) {j : ℕ} (hj : j < a.p.length) : a.p[j]! ≤ a.pmax := by
  rw [getElem!_pos a.p j hj]
  exact (foldl_max_ge a.p 0).2 _ (List.getElem_mem hj)
theorem decomp_list (p : List ℕ) : ∀ r < p.sum, ∃ j < p.length, ∃ l < p[j]!, r = (p.take j).sum + l := by
  induction p with
  | nil => intro r hr; simp at hr
  | cons q ps ih =>
    intro r hr
    simp only [List.sum_cons] at hr
    by_cases hrq : r < q
    · exact ⟨0, by simp, r, by simpa using hrq, by simp⟩
    · obtain ⟨j, hj, l, hl, hr'⟩ := ih (r - q) (by omega)
      refine ⟨j+1, by simpa using hj, l, ?_, ?_⟩
      · have : (q :: ps)[j+1]! = ps[j]! := by
          rw [getElem!_pos _ _ (by simp; omega), getElem!_pos ps j hj]; simp
        rw [this]; exact hl
      · simp only [List.take_succ_cons, List.sum_cons]; omega
theorem decomp_free (a : Params) {u : ℕ} (hu : u < a.m * a.p.sum) :
    ∃ i < a.m, ∃ j < a.p.length, ∃ l < a.p[j]!, u = a.freeID i j l := by
  have hpos : 0 < a.p.sum := by
    rcases Nat.eq_zero_or_pos a.p.sum with h | h
    · rw [h] at hu; simp at hu
    · exact h
  obtain ⟨j, hj, l, hl, hr⟩ := decomp_list a.p (u % a.p.sum) (Nat.mod_lt _ hpos)
  refine ⟨u / a.p.sum, ?_, j, hj, l, hl, ?_⟩
  · exact Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact hu)
  · unfold Params.freeID
    rw [Nat.add_assoc, ← hr]
    exact (Nat.div_add_mod' u a.p.sum).symm
theorem take_sum_add_lt (p : List ℕ) {j : ℕ} (hj : j < p.length) {v : ℕ} (hv : v < p[j]!) :
    (p.take j).sum + v < p.sum := by
  have h1 := List.sum_take_add_sum_drop p j
  have h2 : (p.drop j).sum = p[j] + (p.drop (j+1)).sum := by
    rw [List.drop_eq_getElem_cons hj, List.sum_cons]
  rw [getElem!_pos p j hj] at hv
  omega
theorem freeID_lt (a : Params) {i j v : ℕ} (hi : i < a.m) (hj : j < a.p.length) (hv : v < a.p[j]!) :
    a.freeID i j v < a.m * a.p.sum := by
  unfold Params.freeID
  have := take_sum_add_lt a.p hj hv
  have : i * a.p.sum + a.p.sum ≤ a.m * a.p.sum := by
    have := Nat.mul_le_mul_right a.p.sum (Nat.succ_le_of_lt hi); simpa [Nat.succ_mul] using this
  omega
theorem prod_pos (a : Params) (ha : a.Valid) : 0 < a.prod := by
  obtain ⟨_, _, h1, _, _, _, h2, _⟩ := ha
  have : 2 ≤ 2 ^ a.h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a.h := Nat.pow_le_pow_right (by norm_num) h1
  unfold Params.prod at *; omega
theorem dvd_prod (a : Params) {j : ℕ} (hj : j < a.p.length) : a.p[j]! ∣ a.prod := by
  rw [getElem!_pos a.p j hj]; exact List.dvd_prod (List.getElem_mem hj)
theorem coprime_ne (a : Params) (ha : a.Valid) {j j' : ℕ} (hj : j < a.p.length) (hj' : j' < a.p.length)
    (hne : j ≠ j') : Nat.Coprime a.p[j]! a.p[j']! := by
  obtain ⟨_, _, _, _, _, hpw, _, _⟩ := ha
  rw [getElem!_pos a.p j hj, getElem!_pos a.p j' hj']
  rw [List.pairwise_iff_getElem] at hpw
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · exact hpw j j' hj hj' h
  · exact (hpw j' j hj' hj h).symm
theorem coprime_quot (a : Params) (ha : a.Valid) {j : ℕ} (hj : j < a.p.length) :
    Nat.Coprime (a.prod / a.p[j]!) a.p[j]! := by
  have hq : 0 < a.p[j]! := by
    have hmem : a.p[j]! ∈ a.p := by rw [getElem!_pos a.p j hj]; exact List.getElem_mem hj
    have := ha.2.2.2.2.1 _ hmem; omega
  have heq : a.prod / a.p[j]! = (a.p.eraseIdx j).prod := by
    have := List.CommMonoid.mul_prod_eraseIdx hj
    rw [← getElem!_pos a.p j hj] at this
    unfold Params.prod
    rw [← this, Nat.mul_div_cancel_left _ hq]
  rw [heq, Nat.coprime_comm, Nat.coprime_list_prod_right_iff]
  intro n hn
  obtain ⟨i, hi, hij, rfl⟩ := List.mem_eraseIdx_iff_getElem.mp hn
  have := coprime_ne a ha hj hi (Ne.symm hij)
  rwa [getElem!_pos a.p i hi] at this
theorem iota_cong (a : Params) (ha : a.Valid) {j j' : ℕ} (hj : j < a.p.length) (hj' : j' < a.p.length) :
    ∃ n : ℤ, ((a.iota j' : ℕ) : ℤ) - (if j' = j then 1 else 0) = (a.p[j]! : ℤ) * n := by
  have hPi := prod_pos a ha
  set q := a.p[j]! with hq
  set q' := a.p[j']! with hq'
  set b := a.prod / q'
  set x : ℤ := (b : ℤ) * Nat.gcdA b q'
  have hiota : ((a.iota j' : ℕ) : ℤ) = x % (a.prod : ℤ) := by
    unfold Params.iota
    simp only
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by exact_mod_cast hPi.ne'))]
  have hqPi : (q : ℤ) ∣ (a.prod : ℤ) := by exact_mod_cast dvd_prod a hj
  have hmod : (q : ℤ) ∣ x % (a.prod : ℤ) - x := by
    rw [Int.emod_def]
    have : x - (a.prod : ℤ) * (x / a.prod) - x = -((a.prod : ℤ) * (x / a.prod)) := by ring
    rw [this]
    exact (Dvd.dvd.mul_right hqPi _).neg_right
  rw [hiota]
  by_cases hjj : j' = j
  · subst hjj
    simp only [if_true]
    have hg : ((Nat.gcd b q : ℕ) : ℤ) = b * Nat.gcdA b q + q * Nat.gcdB b q := Nat.gcd_eq_gcd_ab b q
    have hcop : Nat.gcd b q = 1 := coprime_quot a ha hj
    rw [hcop] at hg
    obtain ⟨k, hk⟩ := hmod
    refine ⟨k - Nat.gcdB b q, ?_⟩
    have : x % (a.prod : ℤ) = x + q * k := by linarith
    rw [this]
    simp only [x] at hg ⊢
    push_cast at hg
    linarith
  · simp only [hjj, if_false, sub_zero]
    have hqb : (q : ℤ) ∣ (b : ℤ) := by
      have hdvd : q' ∣ a.prod := dvd_prod a hj'
      have hcop : Nat.Coprime q q' := coprime_ne a ha hj hj' (Ne.symm hjj)
      have h1 : q ∣ q' * b := by rw [Nat.mul_div_cancel' hdvd]; exact dvd_prod a hj
      exact_mod_cast hcop.dvd_of_dvd_mul_left h1
    have hqx : (q : ℤ) ∣ x := Dvd.dvd.mul_right hqb _
    have := dvd_add hmod hqx
    simp only [sub_add_cancel] at this
    exact this
end P24B
open ChvatalOneHard398.SAT
open scoped BigOperators
namespace P24S
theorem base_succ (X : Functional) {j : ℕ} (hj : j < X.gates.length) :
    X.base (j+1) = X.base j + X.gates[j]!.size := by
  unfold Functional.base
  rw [List.take_add_one, List.map_append, List.sum_append, List.getElem?_eq_getElem hj,
    getElem!_pos X.gates j hj]
  simp [Nat.add_assoc]
theorem base_le_dim (X : Functional) (j : ℕ) : X.base j ≤ X.dim := by
  unfold Functional.base Functional.dim
  have := List.sum_take_add_sum_drop (X.gates.map Gate.size) j
  rw [← List.map_take] at this
  omega
theorem outputIDs_lt (X : Functional) {v : ℕ} (hv : v ∈ X.outputIDs) : v < X.dim := by
  simp only [Functional.outputIDs, List.mem_flatMap, List.mem_range, List.mem_map] at hv
  obtain ⟨j, hj, o, ho, rfl⟩ := hv
  have := base_le_dim X (j+1)
  rw [base_succ X hj] at this
  simp only [Gate.size] at this
  have : 0 < 2 ^ X.gates[j]!.inputs.length := Nat.two_pow_pos _
  omega
theorem dim_le_of_prefix (X Y : Functional) (hfree : Y.free = X.free)
    (hg : Y.gates.take X.gates.length = X.gates) : X.dim ≤ Y.dim := by
  unfold Functional.dim
  have h1 := List.sum_take_add_sum_drop (Y.gates.map Gate.size) X.gates.length
  rw [← List.map_take, hg] at h1
  omega
theorem fix_valid {X : Functional} (hX : X.Valid) {u : ℕ} (hu : u ∈ X.outputIDs) (b : Bool) :
    (fixOutput X u b).Valid := by
  refine ⟨hX.1, hX.2.1, hX.2.2.1, fun ub hub => ?_⟩
  simp only [fixOutput, List.mem_append, List.mem_singleton] at hub
  rcases hub with hub | rfl
  · exact hX.2.2.2 ub hub
  · exact hu
theorem fold_fix {β : Type} (L : List β) (g : β → ℕ) (bf : β → Bool) (X : Functional) (hX : X.Valid)
    (hL : ∀ x ∈ L, g x ∈ X.outputIDs) :
    let Y := L.foldl (fun Y x => fixOutput Y (g x) (bf x)) X
    Y.Valid ∧ Y.free = X.free ∧ Y.choices = X.choices ∧ Y.gates = X.gates := by
  induction L generalizing X with
  | nil => exact ⟨hX, rfl, rfl, rfl⟩
  | cons x L ih =>
    simp only [List.foldl_cons]
    have h1 := fix_valid hX (hL x (by simp)) (bf x)
    obtain ⟨h2, h3, h4, h5⟩ := ih (fixOutput X (g x) (bf x)) h1
      (fun y hy => by
        have e : (fixOutput X (g x) (bf x)).outputIDs = X.outputIDs := rfl
        rw [e]; exact hL y (by simp [hy]))
    exact ⟨h2, h3, h4, h5⟩
theorem fold_fix' (L : List ℕ) (b : Bool) (X : Functional) (hX : X.Valid)
    (hL : ∀ x ∈ L, x ∈ X.outputIDs) :
    let Y := L.foldl (fun Y x => fixOutput Y x b) X
    Y.Valid ∧ Y.free = X.free ∧ Y.choices = X.choices ∧ Y.gates = X.gates :=
  fold_fix L id (fun _ => b) X hX hL
theorem dim_eq_of {X Y : Functional} (h1 : Y.free = X.free) (h2 : Y.gates = X.gates) : Y.dim = X.dim := by
  unfold Functional.dim; rw [h1, h2]
theorem foldl_inv {α σ : Type} (P : σ → Prop) (f : σ → α → σ) (l : List α) (init : σ)
    (h0 : P init) (h : ∀ x ∈ l, ∀ b, P b → P (f b x)) : P (l.foldl f init) := by
  induction l generalizing init with
  | nil => exact h0
  | cons x l ih =>
    simp only [List.foldl_cons]
    exact ih _ (h x (by simp) init h0) (fun y hy b hb => h y (by simp [hy]) b hb)
end P24S
open ChvatalOneHard398.SAT
open scoped BigOperators
namespace P24S
theorem take_sum_mono (p : List ℕ) {j j' : ℕ} (h : j ≤ j') : (p.take j).sum ≤ (p.take j').sum := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [List.take_add, List.sum_append]; omega
theorem take_succ_sum (p : List ℕ) {j : ℕ} (hj : j < p.length) :
    (p.take (j+1)).sum = (p.take j).sum + p[j]! := by
  rw [List.take_add_one, List.sum_append, List.getElem?_eq_getElem hj, getElem!_pos p j hj]; simp
theorem freeID_inj (a : Params) {i j v i' j' v' : ℕ} (hj : j < a.p.length) (hv : v < a.p[j]!)
    (hj' : j' < a.p.length) (hv' : v' < a.p[j']!) (h : a.freeID i j v = a.freeID i' j' v') :
    i = i' ∧ j = j' := by
  have hr := P24B.take_sum_add_lt a.p hj hv
  have hr' := P24B.take_sum_add_lt a.p hj' hv'
  set s := a.p.sum
  have hs : 0 < s := by omega
  unfold Params.freeID at h
  have e1 : a.freeID i j v = ((a.p.take j).sum + v) + s * i := by unfold Params.freeID; ring
  have e2 : a.freeID i' j' v' = ((a.p.take j').sum + v') + s * i' := by unfold Params.freeID; ring
  have h' : ((a.p.take j).sum + v) + s * i = ((a.p.take j').sum + v') + s * i' := by
    rw [← e1, ← e2]; unfold Params.freeID; exact h
  have hi : i = i' := by
    have d1 := congrArg (· / s) h'
    simp only [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hr, Nat.div_eq_of_lt hr'] at d1
    omega
  subst hi
  have hrr : (a.p.take j).sum + v = (a.p.take j').sum + v' := by omega
  refine ⟨rfl, ?_⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := take_succ_sum a.p hj
    have := take_sum_mono a.p (by omega : j + 1 ≤ j')
    omega
  · have := take_succ_sum a.p hj'
    have := take_sum_mono a.p (by omega : j' + 1 ≤ j)
    omega
def Ch (a : Params) : List (Finset ℕ) := (List.range a.m).flatMap (fun i =>
      (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset))
theorem Ch_lt (a : Params) : ∀ I ∈ Ch a, ∀ u ∈ I, u < a.m * a.p.sum := by
  intro I hI u hu
  simp only [Ch, List.mem_flatMap, List.mem_range, List.mem_map] at hI
  obtain ⟨i, hi, j, hj, rfl⟩ := hI
  simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hu
  obtain ⟨v, hv, rfl⟩ := hu
  exact P24B.freeID_lt a hi hj hv
theorem Ch_disjoint (a : Params) : (Ch a).Pairwise Disjoint := by
  unfold Ch
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    refine (List.pairwise_lt_range (n := a.p.length)).imp_of_mem ?_
    intro j j' hj hj' hlt
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hu hu'
    obtain ⟨v, hv, rfl⟩ := hu
    obtain ⟨v', hv', he⟩ := hu'
    have := freeID_inj a (List.mem_range.mp hj') hv' (List.mem_range.mp hj) hv he
    omega
  · refine (List.pairwise_lt_range (n := a.m)).imp ?_
    intro i i' hlt I hI I' hI'
    simp only [List.mem_map, List.mem_range] at hI hI'
    obtain ⟨j, hj, rfl⟩ := hI
    obtain ⟨j', hj', rfl⟩ := hI'
    rw [Finset.disjoint_left]
    intro u hu hu'
    simp only [List.mem_toFinset, List.mem_map, List.mem_range] at hu hu'
    obtain ⟨v, hv, rfl⟩ := hu
    obtain ⟨v', hv', he⟩ := hu'
    have := freeID_inj a hj' hv' hj hv he
    omega
def X0 (a : Params) : Functional := ⟨a.m * a.p.sum, Ch a, [], []⟩
theorem X0_valid (a : Params) : (X0 a).Valid := by
  refine ⟨Ch_lt a, Ch_disjoint a, ?_, ?_⟩
  · intro j hj; simp [X0] at hj
  · intro ub hub; simp [X0] at hub
end P24S
open ChvatalOneHard398.SAT
open scoped BigOperators
namespace P24S
def step2 (a : Params) (b : Functional × List (List ℕ) × List IntLinear) (i : ℕ) :
    Functional × List (List ℕ) × List IntLinear :=
  ((List.drop a.h (extendResidue b.1 (a.freeInputs i) a.freeWeights a.prod).digits).foldl
      (fun Y u => fixOutput Y u false) (extendResidue b.1 (a.freeInputs i) a.freeWeights a.prod).model,
    b.2.1 ++ [(extendResidue b.1 (a.freeInputs i) a.freeWeights a.prod).digits],
    b.2.2 ++ [(extendResidue b.1 (a.freeInputs i) a.freeWeights a.prod).quotient])
theorem stageTwo_eq (a : Params) :
    (residueStageTwo a).model = ((List.range a.m).foldl (step2 a) (X0 a, [], [])).1 ∧
    (residueStageTwo a).rho = ((List.range a.m).foldl (step2 a) (X0 a, [], [])).2.1 := by
  unfold residueStageTwo
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  exact ⟨rfl, rfl⟩
def ins (a : Params) : List ℕ := (List.range a.m).flatMap fun i =>
    (List.range a.h).map fun l => ((residueStageTwo a).rho[i]!).getD l 0
def wts (a : Params) (r : Fin a.r) : List ℕ := (List.finRange a.m).flatMap fun i =>
    (List.range a.h).map fun l => (((2 : ℤ)^l * a.H r i) % (a.D : ℤ)).toNat
def step3 (a : Params) (X : Functional) (r : Fin a.r) : Functional :=
  (List.range (extendResidue X (ins a) (wts a r) a.D).digits.length).foldl
    (fun Y l => fixOutput Y (extendResidue X (ins a) (wts a r) a.D).digits[l]! (Nat.testBit (a.d r).toNat l))
    (extendResidue X (ins a) (wts a r) a.D).model
theorem stageThree_eq (a : Params) :
    (residueSystem a).model = (List.finRange a.r).foldl (step3 a) (residueStageTwo a).model := by
  unfold residueSystem
  simp only [Id.run, List.forIn_pure_yield_eq_foldl, bind_pure_comp, map_pure]
  rfl
theorem free_le_dim (X : Functional) : X.free ≤ X.dim := by
  unfold Functional.dim; omega
theorem p_ne_nil (a : Params) (ha : a.Valid) : a.p ≠ [] := by
  intro h
  have := P24B.prod_pos a ha
  have h2 := ha.2.2.2.2.2.2.1
  have h3 : 2 ≤ 2 ^ a.h := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a.h := Nat.pow_le_pow_right (by norm_num) ha.2.2.1
  unfold Params.prod at h2; rw [h] at h2; simp at h2; omega
theorem psum_pos (a : Params) (ha : a.Valid) : 0 < a.p.sum := by
  obtain ⟨q, hq⟩ := List.exists_mem_of_ne_nil _ (p_ne_nil a ha)
  have := ha.2.2.2.2.1 q hq
  have := List.le_sum_of_mem hq
  omega
theorem freeInputs_len (a : Params) (i : ℕ) : (a.freeInputs i).length = a.freeWeights.length := by
  simp [Params.freeInputs, Params.freeWeights, List.length_flatMap]
theorem freeWeights_len (a : Params) (ha : a.Valid) : 1 ≤ a.freeWeights.length := by
  have hlen : 0 < a.p.length := List.length_pos_of_ne_nil (p_ne_nil a ha)
  have hp0 : 0 < a.p[0]! := by
    have hmem : a.p[0]! ∈ a.p := by rw [getElem!_pos a.p 0 hlen]; exact List.getElem_mem hlen
    have := ha.2.2.2.2.1 _ hmem; omega
  have : a.iota 0 * 0 ∈ a.freeWeights := by
    simp only [Params.freeWeights, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨0, hlen, 0, hp0, rfl⟩
  exact List.length_pos_of_mem this
theorem freeInputs_lt (a : Params) {i : ℕ} (hi : i < a.m) : ∀ v ∈ a.freeInputs i, v < a.m * a.p.sum := by
  intro v hv
  simp only [Params.freeInputs, List.mem_flatMap, List.mem_range, List.mem_map] at hv
  obtain ⟨j, hj, v', hv', rfl⟩ := hv
  exact P24B.freeID_lt a hi hj hv'
def P2 (a : Params) (b : Functional × List (List ℕ) × List IntLinear) : Prop :=
  b.1.Valid ∧ b.1.free = a.m * a.p.sum ∧ b.1.choices = Ch a ∧ ∀ L ∈ b.2.1, ∀ v ∈ L, v < b.1.dim
theorem P2_step (a : Params) (ha : a.Valid) (i : ℕ) (hi : i < a.m) (b : Functional × List (List ℕ) × List IntLinear)
    (hb : P2 a b) : P2 a (step2 a b i) := by
  obtain ⟨hV, hF, hC, hR⟩ := hb
  have h20 := lemma_20_core b.1 (a.freeInputs i) a.freeWeights a.prod hV (freeWeights_len a ha)
    (freeInputs_len a i) (fun v hv => lt_of_lt_of_le (hF ▸ freeInputs_lt a hi v hv) (free_le_dim _))
    (P24B.prod_pos a ha)
  simp only at h20
  obtain ⟨hzV, hzF, hzC, hzG, -, -, -, -, hzD, -⟩ := h20
  set z := extendResidue b.1 (a.freeInputs i) a.freeWeights a.prod
  obtain ⟨hYV, hYF, hYC, hYG⟩ := fold_fix' (List.drop a.h z.digits) false z.model hzV
    (fun x hx => hzD x (List.mem_of_mem_drop hx))
  have hdim := dim_eq_of hYF hYG
  have hmono := dim_le_of_prefix b.1 z.model hzF hzG
  refine ⟨hYV, hYF.trans (hzF.trans hF), hYC.trans (hzC.trans hC), ?_⟩
  intro L hL v hv
  show v < (List.foldl (fun Y u => fixOutput Y u false) z.model (List.drop a.h z.digits)).dim
  rw [hdim]
  have hL' : L ∈ b.2.1 ++ [z.digits] := hL
  simp only [List.mem_append, List.mem_singleton] at hL'
  rcases hL' with hL | rfl
  · exact lt_of_lt_of_le (hR L hL v hv) hmono
  · exact outputIDs_lt _ (hzD v hv)
theorem stageTwo_props (a : Params) (ha : a.Valid) :
    (residueStageTwo a).model.Valid ∧ (residueStageTwo a).model.free = a.m * a.p.sum ∧
    (residueStageTwo a).model.choices = Ch a ∧
    ∀ L ∈ (residueStageTwo a).rho, ∀ v ∈ L, v < (residueStageTwo a).model.dim := by
  obtain ⟨e1, e2⟩ := stageTwo_eq a
  have := foldl_inv (P2 a) (step2 a) (List.range a.m) (X0 a, [], [])
    ⟨X0_valid a, rfl, rfl, by simp⟩ (fun i hi b hb => P2_step a ha i (List.mem_range.mp hi) b hb)
  rw [e1, e2]
  exact this
end P24S
open ChvatalOneHard398.SAT
open scoped BigOperators
namespace P24S
theorem ins_lt (a : Params) (ha : a.Valid) : ∀ v ∈ ins a, v < (residueStageTwo a).model.dim := by
  obtain ⟨_, hF, _, hR⟩ := stageTwo_props a ha
  have hpos : 0 < (residueStageTwo a).model.dim := by
    have := free_le_dim (residueStageTwo a).model
    have := psum_pos a ha
    have : 0 < a.m * a.p.sum := Nat.mul_pos ha.1 this
    omega
  intro v hv
  simp only [ins, List.mem_flatMap, List.mem_range, List.mem_map] at hv
  obtain ⟨i, hi, l, hl, rfl⟩ := hv
  rw [List.getD_eq_getElem?_getD]
  by_cases hi' : i < (residueStageTwo a).rho.length
  · rw [getElem!_pos _ i hi']
    cases h : ((residueStageTwo a).rho[i])[l]? with
    | none => simpa using hpos
    | some x =>
      simp only [Option.getD_some]
      exact hR _ (List.getElem_mem hi') x (List.mem_of_getElem? h)
  · rw [getElem!_neg _ i hi']
    show (([] : List ℕ)[l]?).getD 0 < _
    simpa using hpos
theorem ins_len (a : Params) (r : Fin a.r) : (ins a).length = (wts a r).length := by
  simp [ins, wts, List.length_flatMap]
theorem wts_len (a : Params) (ha : a.Valid) (r : Fin a.r) : 1 ≤ (wts a r).length := by
  have : 0 < a.m * a.h := Nat.mul_pos ha.1 (by have := ha.2.2.1; omega)
  simp [wts, List.length_flatMap]
  omega
def P3 (a : Params) (X : Functional) : Prop :=
  X.Valid ∧ X.free = a.m * a.p.sum ∧ X.choices = Ch a ∧ (residueStageTwo a).model.dim ≤ X.dim
theorem P3_step (a : Params) (ha : a.Valid) (r : Fin a.r) (X : Functional) (hX : P3 a X) :
    P3 a (step3 a X r) := by
  obtain ⟨hV, hF, hC, hD⟩ := hX
  have h20 := lemma_20_core X (ins a) (wts a r) a.D hV (wts_len a ha r) (ins_len a r)
    (fun v hv => lt_of_lt_of_le (ins_lt a ha v hv) hD) (by have := ha.2.2.2.1; omega)
  simp only at h20
  obtain ⟨hzV, hzF, hzC, hzG, -, -, -, -, hzD, -⟩ := h20
  set w := extendResidue X (ins a) (wts a r) a.D
  obtain ⟨hYV, hYF, hYC, hYG⟩ := fold_fix (List.range w.digits.length) (fun l => w.digits[l]!)
    (fun l => Nat.testBit (a.d r).toNat l) w.model hzV
    (fun l hl => by
      have hl' := List.mem_range.mp hl
      rw [getElem!_pos _ l hl']
      exact hzD _ (List.getElem_mem hl'))
  have hdim := dim_eq_of hYF hYG
  have hmono := dim_le_of_prefix X w.model hzF hzG
  refine ⟨hYV, hYF.trans (hzF.trans hF), hYC.trans (hzC.trans hC), ?_⟩
  show (residueStageTwo a).model.dim ≤ (List.foldl (fun Y l => fixOutput Y w.digits[l]! (Nat.testBit (a.d r).toNat l))
    w.model (List.range w.digits.length)).dim
  rw [hdim]
  exact le_trans hD hmono
theorem structure_main (a : Params) (ha : a.Valid) :
    (residueSystem a).model.Valid ∧
    (residueSystem a).model.free = a.m * a.p.sum ∧
    (residueSystem a).model.choices = (List.range a.m).flatMap (fun i =>
      (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)) := by
  obtain ⟨h1, h2, h3, -⟩ := stageTwo_props a ha
  have := foldl_inv (P3 a) (step3 a) (List.finRange a.r) (residueStageTwo a).model
    ⟨h1, h2, h3, le_refl _⟩ (fun r _ X hX => P3_step a ha r X hX)
  rw [stageThree_eq]
  exact ⟨this.1, this.2.1, this.2.2.1⟩
end P24S
theorem solution (a : ChvatalOneHard398.SAT.Params) (ha : a.Valid) :
    (ChvatalOneHard398.SAT.residueSystem a).model.Valid ∧
    (ChvatalOneHard398.SAT.residueSystem a).model.free = a.m * a.p.sum ∧
    (ChvatalOneHard398.SAT.residueSystem a).model.choices = (List.range a.m).flatMap (fun i =>
      (List.range a.p.length).map (fun j => ((List.range a.p[j]!).map (a.freeID i j)).toFinset)) :=
  P24S.structure_main a ha
