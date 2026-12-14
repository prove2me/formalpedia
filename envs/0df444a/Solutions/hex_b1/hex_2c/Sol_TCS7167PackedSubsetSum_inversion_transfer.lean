-- Prove2me | solution 1 for TCS7167PackedSubsetSum.inversion_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T06:41:35.215486+00:00
-- url     : https://prove2.me/submissions/34504dd2-0d77-4600-a817-6e216cdbfe9d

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

theorem tag_injective {N M : ℕ} {u v : Word} (h : tag N u = tag M v) : N = M ∧ u = v := by
  induction N generalizing M with
  | zero => cases M <;> simp_all [tag, List.replicate_succ]
  | succ N ih =>
    cases M with
    | zero => simp [tag, List.replicate_succ] at h
    | succ M =>
      have he : tag N u = tag M v := by simpa [tag, List.replicate_succ] using h
      simpa using ih he

theorem candidate_on_cube (N : ℕ) (x : Cube N) :
    candidate (List.ofFn x) = output N ((layout N x).1.1)
      (value (layout N x).1.1 (layout N x).1.2) := by
  generalize hw : List.ofFn x = w
  have hl : N = w.length := by simp [← hw]
  subst N
  have hx : x = w.get := List.ofFn_injective (hw.trans (List.ofFn_get w).symm)
  subst x
  rfl

theorem output_injective {N : ℕ} {a b : Weights (level N)} {t u : Residue (level N)}
    (h : output N a t = output N b u) : (a,t) = (b,u) :=
  (publicBits _).symm.injective (List.ofFn_injective (tag_injective h).2)

omit [AddCommGroup R] [Fintype R] [DecidableEq R] in
theorem layout_plant (N : ℕ) (w : Cube N) :
    guess N (List.ofFn w) = (layout N w).1.2 := by
  funext i
  have hi : i.val < N := by
    have hf : budget (level N) ≤ N :=
      Nat.findGreatest_spec (P := fun k => budget k ≤ N) (Nat.zero_le N) (by simp [budget, items, width])
    simp only [budget] at hf
    omega
  simp only [guess, List.getElem?_ofFn, dif_pos hi, Option.getD_some]
  rfl

/-- Any preimage at any length either recovers the plant or witnesses a
second representation under the very same public weights. -/
theorem preimage_event {N : ℕ} {a : Weights (level N)} {x : Plant (level N)}
    {z : Word} (h : candidate z = output N a (value a x)) :
    guess N z = x ∨ a ∈ ambiguous x := by
  have hl : z.length = N := (tag_injective h).1
  subst N
  have he := output_injective h
  let w := z.get
  have hg : guess z.length z = ((layout z.length) w).1.2 := by
    simpa only [List.ofFn_get] using layout_plant z.length z.get
  have ha := congrArg Prod.fst he
  have ht := congrArg Prod.snd he
  dsimp only [Prod.fst, Prod.snd] at ha ht
  rw [ha, ← hg] at ht
  by_cases hx : guess z.length z = x
  · exact Or.inl hx
  · exact Or.inr (different_preimage_is_ambiguous ht hx)

private theorem avg_const {α : Type} [Fintype α] [Nonempty α] (v : ℝ) :
    avg (fun _ : α => v) = v := by simp [avg, nsmul_eq_mul, Fintype.card_ne_zero]

private theorem avg_mono {α : Type} [Fintype α] {f g : α → ℝ} (h : ∀ x, f x ≤ g x) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => h i) (by positivity)

private theorem avg_add {α : Type} [Fintype α] (f g : α → ℝ) :
    avg (fun x => f x + g x) = avg f + avg g := by simp [avg, Finset.sum_add_distrib, add_div]

private theorem avg_prod {α β : Type} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    avg f = avg (fun a => avg (fun b => f (a,b))) := by
  simp [avg, Fintype.sum_prod_type, div_eq_mul_inv, Finset.mul_sum, mul_comm, mul_assoc]

private theorem dollars_eq_avg {m : ℕ} (f : Cube m → ℝ) : dollars m f = avg f := by
  simp [avg, dollars, Cube]

private theorem avg_equiv {α β : Type} [Fintype α] [Fintype β] (e : α ≃ β) (f : β → ℝ) :
    avg (fun a => f (e a)) = avg f := by rw [avg, e.sum_comp, Fintype.card_congr e]; rfl

theorem layout_average (N : ℕ) (f : Weights (level N) → Plant (level N) → ℝ) :
    dollars N (fun w => f (layout N w).1.1 (layout N w).1.2) =
    avg (fun x => avg (fun a => f a x)) := by
  rw [dollars_eq_avg]
  rw [avg_equiv (layout N) (fun p => f p.1.1 p.1.2), avg_prod]
  simp only [avg_const]
  rw [← avg_equiv (Equiv.prodComm _ _) (fun p => f p.1 p.2), avg_prod]
  rfl

private theorem expected_ambiguity (N : ℕ) (x : Plant (level N)) :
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

theorem word_inversion_bound (I : Sampler Word Word) (N : ℕ) :
    dollars N (fun w =>
      let y := candidate (List.ofFn w)
      mean I id (tuple [unary N,y,[]]) (fun z => indicator (candidate z = y))) ≤
      recovery I N + 1/(2:ℝ)^(level N) := by
  simp only [candidate_on_cube]
  rw [layout_average N (fun a x =>
    let y := output N a (value a x)
    mean I id (tuple [unary N,y,[]]) (fun z => indicator (candidate z = y)))]
  unfold recovery
  rw [← avg_const (α := Plant (level N)) (1 / (2:ℝ)^level N), ← avg_add]
  apply avg_mono
  intro x
  calc
    _ ≤ avg (fun a : Weights (level N) =>
        mean I id (tuple [unary N,output N a (value a x),[]]) (fun z => indicator (guess N z = x))
        + indicator (a ∈ ambiguous x)) := by
      apply avg_mono
      intro a
      unfold mean
      rw [dollars_eq_avg, dollars_eq_avg, ← avg_const (α := Cube _) (indicator (a ∈ ambiguous x)), ← avg_add]
      apply avg_mono
      intro r
      unfold indicator
      split_ifs <;> first | linarith | grind [preimage_event]
    _ ≤ _ := by rw [avg_add]; exact add_le_add (le_refl _) (expected_ambiguity N x)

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

open Atlas500.B TCS7167PackedSubsetSum

theorem solution :
    negligible (fun N => 1 / (2:ℝ)^level N) ∧
    ∀ (I : Sampler Word Word) (N : ℕ),
      dollars N (fun w =>
        let y := candidate (List.ofFn w)
        mean I id (tuple [unary N, y, []]) (fun z => indicator (candidate z = y))) ≤
      recovery I N + 1 / (2:ℝ)^level N :=
  ⟨level_loss_negligible, word_inversion_bound⟩
