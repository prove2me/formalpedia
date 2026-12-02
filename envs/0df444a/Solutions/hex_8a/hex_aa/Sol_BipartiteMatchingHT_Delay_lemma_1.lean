-- Prove2me | solution 1 for BipartiteMatchingHT.Delay.lemma_1
-- status  : ACCEPTED   (prove)
-- author  : @sockpaprika
-- created : 2026-12-01T14:51:09.012526+00:00
-- url     : https://prove2.me/submissions/c0ef31ef-aca0-45da-9133-1cb8b0bfc67e

import Definitions.hex_aa.hex_0f.Def_BipartiteMatchingHT_Delay_Queue

open BipartiteMatchingHT.Delay Finset
open scoped BigOperators ENNReal

namespace FlowProof
noncomputable section
open Classical in
private def mass {X : Type} (p : X → ℝ≥0∞) (P : X → Prop) : ℝ≥0∞ :=
  ∑' x, if P x then p x else 0

private theorem mass_level {X : Type} (p : X → ℝ≥0∞) (Z : X → ℤ) :
    ∑' k, mass p (fun x => Z x = k) = ∑' x, p x := by
  classical
  unfold mass; rw [ENNReal.tsum_comm]; apply tsum_congr; intro x; simp [eq_comm (a := Z x)]

private theorem weights {S E : Type} [Fintype E] (C : EventChain S E) : ∑ e, C.weight e = 1 := by
  unfold EventChain.weight
  have hpos : 0 < C.total := C.total_pos
  rw [← ENNReal.ofReal_sum_of_nonneg (s := univ) (fun e _ => div_nonneg (C.nonneg e) hpos.le), ← sum_div]
  change ENNReal.ofReal (C.total / C.total) = 1
  simp [hpos.ne']

private theorem oldMass {S E : Type} [Fintype E] (C : EventChain S E) (p : S → ℝ≥0∞) (P : S → Prop) (A : Finset E) :
    mass (fun z : S × E => p z.1 * C.weight z.2) (fun z => P z.1 ∧ z.2 ∈ A) = mass p P * ∑ e ∈ A, C.weight e := by
  classical
  unfold mass; rw [ENNReal.tsum_prod', ← ENNReal.tsum_mul_right]; apply tsum_congr; intro s
  rw [tsum_fintype]; by_cases h : P s <;> simp [h, mul_sum]

private theorem newMass {S E : Type} [Fintype E] (C : EventChain S E) (p : S → ℝ≥0∞) (h : C.IsStationary p) (P : S → Prop) :
    mass (fun z : S × E => p z.1 * C.weight z.2) (fun z => P (C.step z.1 z.2)) = mass p P := by
  classical
  let w (z : S × E) := p z.1 * C.weight z.2
  have atom (y : S) : mass w (fun z => C.step z.1 z.2 = y) = p y := by
    rw [← h.2 y]; unfold mass; rw [ENNReal.tsum_prod']; apply tsum_congr; intro s
    simp [EventChain.kernel, w, tsum_fintype, mul_sum, mul_ite]
  unfold mass
  calc
    _ = ∑' z : S × E, ∑' y : S, if C.step z.1 z.2 = y then (if P y then w z else 0) else 0 := by simp [w]
    _ = _ := ENNReal.tsum_comm
    _ = _ := by
      apply tsum_congr; intro y; by_cases hy : P y
      · simpa [hy, mass] using atom y
      · simp [hy]

/-- Traffic in the rising event set cannot exceed that in the falling set if
there is a stationary integer level with these one-step displacement bounds. -/
private theorem cutRates {S E : Type} [Fintype E] (C : EventChain S E) (p : S → ℝ≥0∞) (h : C.IsStationary p)
    (Z : S → ℤ) (A B : Finset E) (rise : ∀ s e, e ∈ A → Z s + 1 ≤ Z (C.step s e))
    (hold : ∀ s e, e ∉ B → Z s ≤ Z (C.step s e)) (fall : ∀ s e, Z s - 1 ≤ Z (C.step s e)) :
    ∑ e ∈ A, C.weight e ≤ ∑ e ∈ B, C.weight e := by
  classical
  let w (z : S × E) := p z.1 * C.weight z.2
  have single (k : ℤ) : mass p (fun s => Z s = k) * ∑ e ∈ A, C.weight e ≤
      mass p (fun s => Z s - 1 = k) * ∑ e ∈ B, C.weight e := by
    let T s := k < Z s
    have old : mass w (fun z => T z.1) = mass p T := by simpa [w, mass, weights] using oldMass C p T univ
    have new := newMass C p h T
    have finite : mass p T ≠ ⊤ := by
      apply ne_top_of_le_ne_top (by simp : (1 : ℝ≥0∞) ≠ ⊤)
      rw [← h.1]; unfold mass; exact ENNReal.tsum_le_tsum fun s => by split_ifs <;> simp
    apply (ENNReal.add_le_add_iff_left finite).mp
    rw [← oldMass C p _ A, ← oldMass C p _ B]
    conv_lhs => rw [← old]
    conv_rhs => rw [← new]
    -- Use the old tail on the left and the new tail on the right.
    unfold mass; rw [← ENNReal.tsum_add, ← ENNReal.tsum_add]
    apply ENNReal.tsum_le_tsum; rintro ⟨s,e⟩
    dsimp [T, w]; have h1 := rise s e; have h2 := hold s e; have h3 := fall s e
    split_ifs <;> simp only [zero_add, add_zero, le_refl, zero_le, le_add_self] <;> (exfalso; grind)
  have hh := ENNReal.tsum_le_tsum single
  simpa only [ENNReal.tsum_mul_right, mass_level, h.1, one_mul] using hh

variable {n m : ℕ}
private def tally {α : Type} (g : α → ℤ) (L : List α) := (L.map g).sum
private theorem erase_tally {α : Type} [DecidableEq α] (g : α → ℤ) (L : List α) (j : α) (h : j ∈ L) :
    tally g L = tally g (L.erase j) + g j := by
  induction L with
  | nil => simp at h
  | cons x L ih =>
    by_cases hx : x = j
    · subst x; simp [tally, add_comm]
    · have hj : j ∈ L := (List.mem_cons.mp h).resolve_left (Ne.symm hx)
      simpa [tally, List.erase_cons, hx, Ne.symm hx, add_assoc] using congrArg (g x + ·) (ih hj)

private def waiting (D : Model n m) (A : Finset (Fin m)) (x : Job n m) : ℤ :=
  if x.server = none ∧ x.kind ∈ onlyClasses D.edge A then 1 else 0
private def idleMark (A : Finset (Fin m)) (j : Fin m) : ℤ := if j ∈ A then 1 else 0
/-- Waiting customers confined to A minus idle server entries in A. Signed levels
avoid any assumption on the expected size of the queue or its idle list. -/
private def level (D : Model n m) (A : Finset (Fin m)) (q : QueueState n m) :=
  tally (waiting D A) q.jobs - tally (idleMark A) q.idle

private theorem arr_level (D : Model n m) (A : Finset (Fin m)) (q : QueueState n m) (i : Fin n) :
    level D A q + (if i ∈ onlyClasses D.edge A then 1 else 0) ≤ level D A (arrival D q i) := by
  classical
  cases he : q.idle.find? (D.compatible i) with
  | none => simp [arrival, he, level,tally,waiting]; omega
  | some j =>
    simp only [arrival, he]
    have hm : j ∈ q.idle := List.mem_of_find?_eq_some he
    have hj : D.edge i j := List.find?_some he
    have key (hi : i ∈ onlyClasses D.edge A) : j ∈ A := (mem_filter.mp hi).2 j hj
    have ht := erase_tally (idleMark A) q.idle j hm
    simp only [level,tally,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero]
    unfold tally at ht; simp only [waiting, Option.some_ne_none, false_and, if_false, add_zero]
    dsimp [idleMark] at ht; split_ifs at * <;> first | omega | grind

private theorem filtered (D : Model n m) (A : Finset (Fin m)) (j : Fin m) (L : List (Job n m)) :
    tally (waiting D A) (L.filter (fun x => x.server != some j)) = tally (waiting D A) L := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    by_cases hx : x.server = some j <;> simp_all [tally, waiting]

private theorem alloc_wait (D : Model n m) (A : Finset (Fin m)) (j : Fin m) (L : List (Job n m)) :
    tally (waiting D A) L - idleMark A j ≤ tally (waiting D A) (BipartiteMatchingHT.Delay.allocate D j L) := by
  classical
  induction L with
  | nil => simp [BipartiteMatchingHT.Delay.allocate,tally,idleMark]; split_ifs <;> omega
  | cons x L ih =>
    unfold BipartiteMatchingHT.Delay.allocate; split
    next h =>
      have he : D.edge x.kind j := (Bool.and_eq_true_iff.mp h).2
      have key (hi : x.kind ∈ onlyClasses D.edge A) : j ∈ A := (mem_filter.mp hi).2 j he
      simp [tally,waiting,idleMark]; split_ifs <;> first | omega | grind
    next => simpa [tally,add_sub_assoc] using add_le_add_left ih (waiting D A x)

private theorem depart_level (D : Model n m) (A : Finset (Fin m)) (q : QueueState n m) (j : Fin m) :
    level D A q - idleMark A j ≤ level D A (completion D q j) := by
  have nonneg : 0 ≤ idleMark A j := by simp [idleMark]; split_ifs <;> omega
  unfold completion; split
  next => dsimp only; split
          next => have h := alloc_wait D A j (q.jobs.filter (fun x => x.server != some j)); rw [filtered] at h; unfold level; dsimp only; omega
          next => unfold level; dsimp only; rw [filtered]; simp [tally]; omega
  next => omega

private theorem capacityCut (D : Model n m) (ρ : ℝ) (hs : Stable D ρ) (A : Finset (Fin m)) :
    (∑ i ∈ onlyClasses D.edge A, ρ * D.nominal i) ≤ ∑ j ∈ A, D.service j := by
  classical
  obtain ⟨p,hρ,hp,_⟩ := hs
  let C := queueChain D ρ hρ
  let I := onlyClasses D.edge A
  let up : Finset (Event n m) := I.map ⟨Sum.inl, Sum.inl_injective⟩
  let down : Finset (Event n m) := A.map ⟨Sum.inr, Sum.inr_injective⟩
  have cut := cutRates C p hp (level D A) up down
  have result : ∑ e ∈ up, C.weight e ≤ ∑ e ∈ down, C.weight e := by
    apply cut
    · intro s e he; obtain ⟨i,hi,rfl⟩ := mem_map.mp he
      change level D A s + 1 ≤ level D A (arrival D s i)
      simpa [show i ∈ onlyClasses D.edge A from hi] using arr_level D A s i
    · intro s e he; cases e with
      | inl i => change level D A s ≤ level D A (arrival D s i)
                 have := arr_level D A s i; split_ifs at this <;> omega
      | inr j => have hj : j ∉ A := fun h => he (mem_map.mpr ⟨j,h,rfl⟩)
                 simpa [C,queueChain,queueStep,idleMark,hj] using depart_level D A s j
    · intro s e; cases e with
      | inl i => change level D A s - 1 ≤ level D A (arrival D s i)
                 have := arr_level D A s i; split_ifs at this <;> omega
      | inr j => change level D A s - 1 ≤ level D A (completion D s j)
                 have := depart_level D A s j; unfold idleMark at this; split_ifs at this <;> omega
  have htot : 0 < C.total := C.total_pos
  have sumW (U : Finset (Event n m)) : ∑ e ∈ U, C.weight e = ENNReal.ofReal ((∑ e ∈ U, C.rate e) / C.total) := by
    rw [sum_div, ENNReal.ofReal_sum_of_nonneg (fun e _ => div_nonneg (C.nonneg e) htot.le)]; rfl
  rw [sumW, sumW, ENNReal.ofReal_le_ofReal_iff (div_nonneg (sum_nonneg fun e _ => C.nonneg e) htot.le), div_le_div_iff_of_pos_right htot] at result
  simpa [up,down,I,C,queueChain] using result

/-- Fractional Hall allocation: fill one row against a submodular slack function.
Increasing a site by its minimum remaining slack makes a cut containing it tight. -/
private theorem fill {I : Type} [Fintype I] [DecidableEq I] (f : Finset I → ℝ)
    (h0 : f ∅ = 0) (hn : ∀ S, 0 ≤ f S)
    (hsub : ∀ A B, f (A ∪ B) + f (A ∩ B) ≤ f A + f B) (T : Finset I) :
    ∃ a : I → ℝ, (∀ i, 0 ≤ a i) ∧ (∀ i ∉ T, a i = 0) ∧
      (∀ S, ∑ i ∈ S, a i ≤ f S) ∧ ∃ B, T ⊆ B ∧ ∑ i ∈ B, a i = f B := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨0, by simp, by simp, by simpa using hn, ∅, by simp, by simpa using h0.symm⟩
  | @insert k T hk ih =>
    obtain ⟨a, ha, supp, feas, B, hTB, eqB⟩ := ih
    let slack (S : Finset I) := f S - ∑ i ∈ S, a i
    let sets := (univ : Finset (Finset I)).filter (k ∈ ·)
    have hmem (S : Finset I) : S ∈ sets ↔ k ∈ S := by simp [sets]
    obtain ⟨C, hC, hmin⟩ := exists_min_image sets slack ⟨{k}, (hmem _).2 (by simp)⟩
    have hδ : 0 ≤ slack C := sub_nonneg.mpr (feas C)
    let b (i : I) := a i + if k = i then slack C else 0
    have mass (S : Finset I) : ∑ i ∈ S, b i = (∑ i ∈ S, a i) + if k ∈ S then slack C else 0 := by
      simp [b, sum_add_distrib]
    have hb (S : Finset I) : ∑ i ∈ S, b i ≤ f S := by
      rw [mass]; split_ifs with h
      · have := hmin S ((hmem S).2 h); dsimp [slack] at this ⊢; linarith
      · simpa using feas S
    refine ⟨b, fun i => add_nonneg (ha i) (by split_ifs <;> positivity), ?_, hb, B ∪ C, ?_, ?_⟩
    · intro i hi; simp only [mem_insert, not_or] at hi
      simp [b, supp i hi.2, Ne.symm hi.1]
    · exact insert_subset ((mem_union_right B) ((hmem C).1 hC)) (hTB.trans subset_union_left)
    · have tightB : ∑ i ∈ B, b i = f B := by
        apply le_antisymm (hb B); rw [mass, eqB]; split_ifs <;> linarith
      have tightC : ∑ i ∈ C, b i = f C := by rw [mass, if_pos ((hmem C).1 hC)]; simp [slack]
      have sums : (∑ i ∈ B ∪ C, b i) + (∑ i ∈ B ∩ C, b i) = _ := sum_union_inter (s₁ := B) (s₂ := C) (f := b)
      exact le_antisymm (hb _) (by linarith [hsub B C, hb (B ∩ C)])

private def demand {I : Type} [DecidableEq I] {J : Type} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → ℝ) (S : Finset I) : ℝ :=
  ∑ T ∈ ts, if scope T ⊆ S then c T else 0

private theorem demand_super {I : Type} [DecidableEq I] {J : Type} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → ℝ)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (A B : Finset I) :
    demand scope ts c A + demand scope ts c B ≤ demand scope ts c (A ∪ B) + demand scope ts c (A ∩ B) := by
  unfold demand; rw [← sum_add_distrib, ← sum_add_distrib]; apply sum_le_sum
  intro T hT
  have hu₁ (h : scope T ⊆ A) : scope T ⊆ A ∪ B := h.trans subset_union_left
  have hu₂ (h : scope T ⊆ B) : scope T ⊆ A ∪ B := h.trans subset_union_right
  by_cases h₁ : scope T ⊆ A <;> by_cases h₂ : scope T ⊆ B <;> simp [subset_inter_iff, *]
  split_ifs <;> linarith [hc T hT]

private theorem allocate {I : Type} [Fintype I] [DecidableEq I] {J : Type} [DecidableEq J] (scope : J → Finset I) (ts : Finset J) (c : J → ℝ)
    (hc : ∀ T ∈ ts, 0 ≤ c T) (y : I → ℝ)
    (cuts : ∀ S, demand scope ts c S ≤ ∑ i ∈ S, y i) :
    ∃ alloc : J → I → ℝ,
      (∀ T ∈ ts, ∀ i, 0 ≤ alloc T i) ∧ (∀ T ∈ ts, ∀ i, i ∉ scope T → alloc T i = 0) ∧
      (∀ T ∈ ts, ∑ i, alloc T i = c T) ∧ (∀ i, ∑ T ∈ ts, alloc T i ≤ y i) := by
  classical
  induction ts using Finset.induction_on generalizing y with
  | empty =>
    refine ⟨0, by simp, by simp, by simp, fun i => ?_⟩
    simpa [demand] using cuts {i}
  | @insert T ts hT ih =>
    have hc' (U) (hU : U ∈ ts) := hc U (mem_insert_of_mem hU)
    have ht := hc T (mem_insert_self ..)
    let f (S : Finset I) := (∑ i ∈ S, y i) - demand scope ts c S
    have hcut (S : Finset I) : (if scope T ⊆ S then c T else 0) ≤ f S := by
      have := cuts S; simp only [demand, sum_insert hT] at this; dsimp [f, demand]; linarith
    have hf (S) : 0 ≤ f S := le_trans (by split_ifs <;> linarith : 0 ≤ if scope T ⊆ S then c T else 0) (hcut S)
    have hzero : f ∅ = 0 := by
      apply le_antisymm _ (hf _)
      simp only [f, sum_empty, zero_sub, neg_nonpos, demand]
      exact sum_nonneg fun U hu => by split_ifs <;> linarith [hc' U hu]
    have sub (A B) : f (A ∪ B) + f (A ∩ B) ≤ f A + f B := by
      dsimp [f]; linarith [demand_super scope ts c hc' A B, sum_union_inter (s₁ := A) (s₂ := B) (f := y)]
    obtain ⟨a, ha, supp, feas, B, hTB, tight⟩ := fill f hzero hf sub (scope T)
    have htotal : ∑ i, a i = f B := by
      rw [← tight]; exact (sum_subset (subset_univ B) fun i _ hi => supp i (fun h => hi (hTB h))).symm
    have hcB : c T ≤ f B := by simpa [hTB] using hcut B
    let t := c T / f B
    have ht₀ : 0 ≤ t := div_nonneg ht (hf B)
    have ht₁ : t ≤ 1 := div_le_one_of_le₀ hcB (hf B)
    let b (i : I) := t * a i
    have hb (i) : 0 ≤ b i := mul_nonneg ht₀ (ha i)
    have hba (i) : b i ≤ a i := mul_le_of_le_one_left (ha i) ht₁
    have bsum : ∑ i, b i = c T := by
      simp only [b, ← mul_sum, htotal, t]
      by_cases he : f B = 0
      · have : c T = 0 := by linarith
        simp [this]
      · exact div_mul_cancel₀ _ he
    have remcut (S) : demand scope ts c S ≤ ∑ i ∈ S, (y i - b i) := by
      rw [sum_sub_distrib]
      have := (sum_le_sum (s := S) (fun i _ => hba i)).trans (feas S)
      dsimp [f] at this; linarith
    obtain ⟨alloc, hpos, hsupp, hsum, hcol⟩ := ih hc' _ remcut
    let res (U : J) (i : I) := if U = T then b i else alloc U i
    refine ⟨res, ?_, ?_, ?_, ?_⟩
    · intro U hU i; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using hb i
      · simpa [res, ne_of_mem_of_not_mem h hT] using hpos U h i
    · intro U hU i hi; rcases mem_insert.mp hU with rfl | h
      · simp [res, b, supp i hi]
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsupp U h i hi
    · intro U hU; rcases mem_insert.mp hU with rfl | h
      · simpa [res] using bsum
      · simpa [res, ne_of_mem_of_not_mem h hT] using hsum U h
    · intro i; rw [sum_insert hT]; have h : ∑ U ∈ ts, res U i = ∑ U ∈ ts, alloc U i :=
                                sum_congr rfl fun U hU => by simp [res, ne_of_mem_of_not_mem hU hT]
      rw [h]; simp only [res, if_true]; linarith [hcol i]

end
end FlowProof

open FlowProof in
theorem solution {n m : ℕ} (D : Model n m) (ρ : ℝ) (hρ : 0 ≤ ρ) (_hρ1 : ρ < 1)
    (hstable : Stable D ρ) :
    ∃ f : Fin n → Fin m → ℝ, (D.network ρ).IsMaxFlow f ∧
      Transportation.value f = ρ * ∑ i, D.nominal i := by
  classical
  let scope (i : Fin n) := univ.filter (D.edge i)
  let c (i : Fin n) := ρ * D.nominal i
  have iffS (i : Fin n) (A : Finset (Fin m)) : scope i ⊆ A ↔ i ∈ onlyClasses D.edge A := by
    simp [scope,onlyClasses,Finset.subset_iff]
  have cuts (A : Finset (Fin m)) : demand scope univ c A ≤ ∑ j ∈ A, D.service j := by
    simpa [demand, iffS, c, sum_filter] using capacityCut D ρ hstable A
  obtain ⟨f,hn,off,rows,cols⟩ := FlowProof.allocate scope univ c (fun i _ => mul_nonneg hρ (D.nominal_pos i).le) D.service cuts
  have hr (i) := rows i (mem_univ i)
  have value : Transportation.value f = ρ * ∑ i, D.nominal i := by simp [Transportation.value, hr, c, mul_sum]
  refine ⟨f, ⟨⟨fun i j => hn i (mem_univ i) j, ?_, fun i => (hr i).le, cols⟩, ?_⟩, value⟩
  · intro i j h; apply off i (mem_univ i); simpa [scope, Model.network] using h
  · intro g hg; rw [value, mul_sum]; exact sum_le_sum fun i _ => hg.2.2.1 i

