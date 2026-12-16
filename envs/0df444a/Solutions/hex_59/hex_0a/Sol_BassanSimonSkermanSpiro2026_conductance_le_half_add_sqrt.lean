-- Prove2me | solution 1 for BassanSimonSkermanSpiro2026.conductance_le_half_add_sqrt
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-16T19:00:43.34119+00:00
-- url     : https://prove2.me/submissions/78575fa3-ffe0-4e10-ab39-6a93c305afb6

import Definitions.hex_37.hex_27.Def_BassanSimonSkermanSpiro2026_Defs
import Mathlib
set_option linter.unusedSectionVars false

namespace BSSSProp12

open Finset BassanSimonSkermanSpiro2026

section Graph

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

lemma degree_eq_sum (u : V) : G.degree u = ∑ v, if G.Adj u v then 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
    Finset.card_filter]

lemma edgesBetween_eq (S T : Finset V) :
    edgesBetween G S T = ∑ u ∈ S, ∑ v ∈ T, if G.Adj u v then 1 else 0 := by
  unfold edgesBetween
  rw [Finset.card_filter, Finset.sum_product]

lemma edgesBetween_le_vol (S T : Finset V) : edgesBetween G S T ≤ vol G S := by
  rw [edgesBetween_eq]
  unfold vol
  apply Finset.sum_le_sum
  intro u _
  rw [degree_eq_sum]
  exact Finset.sum_le_sum_of_subset (subset_univ T)

lemma edgesBetween_comm (S T : Finset V) : edgesBetween G S T = edgesBetween G T S := by
  rw [edgesBetween_eq, edgesBetween_eq, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  simp only [G.adj_comm]

lemma vol_univ : vol G univ = 2 * numEdges G := G.sum_degrees_eq_twice_card_edges

lemma vol_add_compl (S : Finset V) : vol G S + vol G Sᶜ = vol G univ :=
  Finset.sum_add_sum_compl S _

lemma conductance_le_condSet {S : Finset V} (hS : S ∈ properSets V) :
    conductance G ≤ condSet G S := by
  unfold conductance
  rw [dif_pos ⟨S, hS⟩]
  exact Finset.inf'_le _ hS

lemma condSet_le_one (S : Finset V) : condSet G S ≤ 1 := by
  unfold condSet
  apply div_le_one_of_le₀
  · have h1 := edgesBetween_le_vol G S Sᶜ
    have h2 : edgesBetween G S Sᶜ ≤ vol G Sᶜ := by
      rw [edgesBetween_comm]; exact edgesBetween_le_vol G Sᶜ S
    have h3 : edgesBetween G S Sᶜ ≤ min (vol G S) (vol G Sᶜ) := le_min h1 h2
    have h4 : ((edgesBetween G S Sᶜ : ℕ) : ℚ) ≤ ((min (vol G S) (vol G Sᶜ) : ℕ) : ℚ) := by
      exact_mod_cast h3
    simpa [Nat.cast_min] using h4
  · positivity

/-- The key deterministic inequality `h_G vol(S) ≤ e(S, S̄)` for `vol S ≤ e(G)`. -/
lemma cond_mul_vol_le (hm : 0 < numEdges G) (hiso : NoIsolated G) (S : Finset V)
    (hS : vol G S ≤ numEdges G) :
    conductance G * (vol G S : ℚ) ≤ (edgesBetween G S Sᶜ : ℚ) := by
  by_cases hSe : S = ∅
  · subst hSe
    simp [vol]
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hSe
  have hSu : S ≠ univ := by
    rintro rfl
    rw [vol_univ] at hS
    omega
  have hprop : S ∈ properSets V := by
    unfold properSets
    simp only [mem_filter, mem_univ, true_and]
    exact ⟨hSne, hSu⟩
  obtain ⟨v, hv⟩ := hSne
  have hvolpos : 0 < vol G S := by
    unfold vol
    exact lt_of_lt_of_le (hiso v) (Finset.single_le_sum (f := fun w => G.degree w)
      (fun _ _ => Nat.zero_le _) hv)
  have hc := vol_add_compl G S
  rw [vol_univ] at hc
  have hmin : min (vol G S) (vol G Sᶜ) = vol G S := min_eq_left (by omega)
  have h := conductance_le_condSet G hprop
  unfold condSet at h
  have hmin' : (min (vol G S : ℚ) (vol G Sᶜ : ℚ)) = (vol G S : ℚ) := by
    rw [← Nat.cast_min, hmin]
  rw [hmin'] at h
  have hpos : (0 : ℚ) < (vol G S : ℚ) := by exact_mod_cast hvolpos
  rwa [le_div_iff₀ hpos] at h

end Graph

/-! ### Counting subsets of a given size -/

section Count

variable {α : Type*} [DecidableEq α]

lemma card_filter_mem (s : Finset α) (i : α) (hi : i ∈ s) (n : ℕ) :
    ((s.powersetCard (n + 1)).filter (fun R => i ∈ R)).card = (s.card - 1).choose n := by
  have hset : (s.powersetCard (n + 1)).filter (fun R => i ∈ R) =
      ((s.erase i).powersetCard n).image (insert i) := by
    ext R
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hRs, hRc⟩, hiR⟩
      refine ⟨R.erase i, ⟨erase_subset_erase i hRs, ?_⟩, insert_erase hiR⟩
      rw [card_erase_of_mem hiR, hRc]
      rfl
    · rintro ⟨T, ⟨hTs, hTc⟩, rfl⟩
      have hiT : i ∉ T := fun h => (Finset.notMem_erase i s) (hTs h)
      refine ⟨⟨insert_subset hi (hTs.trans (erase_subset i s)), ?_⟩, mem_insert_self i T⟩
      rw [card_insert_of_notMem hiT, hTc]
  rw [hset, card_image_of_injOn, card_powersetCard, card_erase_of_mem hi]
  intro T1 hT1 T2 hT2 heq
  try simp only [Finset.mem_coe] at hT1 hT2
  rw [mem_powersetCard] at hT1 hT2
  have h1 : i ∉ T1 := fun h => (Finset.notMem_erase i s) (hT1.1 h)
  have h2 : i ∉ T2 := fun h => (Finset.notMem_erase i s) (hT2.1 h)
  have := congrArg (fun X => X.erase i) heq
  try simp only at this
  rwa [erase_insert h1, erase_insert h2] at this

lemma card_filter_mem_notMem (s : Finset α) (i j : α) (hij : i ≠ j) (hi : i ∈ s) (hj : j ∈ s)
    (n : ℕ) :
    ((s.powersetCard (n + 1)).filter (fun R => i ∈ R ∧ j ∉ R)).card =
      (s.card - 2).choose n := by
  have hset : (s.powersetCard (n + 1)).filter (fun R => i ∈ R ∧ j ∉ R) =
      (((s.erase i).erase j).powersetCard n).image (insert i) := by
    ext R
    simp only [mem_filter, mem_powersetCard, mem_image]
    constructor
    · rintro ⟨⟨hRs, hRc⟩, hiR, hjR⟩
      refine ⟨R.erase i, ⟨?_, ?_⟩, insert_erase hiR⟩
      · intro x hx
        rw [mem_erase] at hx
        rw [mem_erase, mem_erase]
        refine ⟨?_, hx.1, hRs hx.2⟩
        rintro rfl
        exact hjR hx.2
      · rw [card_erase_of_mem hiR, hRc]
        rfl
    · rintro ⟨T, ⟨hTs, hTc⟩, rfl⟩
      have hiT : i ∉ T := by
        intro h
        have := hTs h
        rw [mem_erase, mem_erase] at this
        exact this.2.1 rfl
      refine ⟨⟨?_, ?_⟩, mem_insert_self i T, ?_⟩
      · refine insert_subset hi ?_
        intro x hx
        have := hTs hx
        rw [mem_erase, mem_erase] at this
        exact this.2.2
      · rw [card_insert_of_notMem hiT, hTc]
      · rw [mem_insert]
        rintro (h | h)
        · exact hij h.symm
        · have := hTs h
          rw [mem_erase] at this
          exact this.1 rfl
  rw [hset, card_image_of_injOn, card_powersetCard]
  · rw [card_erase_of_mem (mem_erase.2 ⟨hij.symm, hj⟩), card_erase_of_mem hi]
    congr 1
  intro T1 hT1 T2 hT2 heq
  try simp only [Finset.mem_coe] at hT1 hT2
  rw [mem_powersetCard] at hT1 hT2
  have h1 : i ∉ T1 := by
    intro h
    have := hT1.1 h
    rw [mem_erase, mem_erase] at this
    exact this.2.1 rfl
  have h2 : i ∉ T2 := by
    intro h
    have := hT2.1 h
    rw [mem_erase, mem_erase] at this
    exact this.2.1 rfl
  have := congrArg (fun X => X.erase i) heq
  try simp only at this
  rwa [erase_insert h1, erase_insert h2] at this

end Count

section Graph2

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices whose part lies in `R`. -/
def partSet {k : ℕ} (f : V → Fin k) (R : Finset (Fin k)) : Finset V :=
  univ.filter (fun v => f v ∈ R)

lemma vol_partSet {k : ℕ} (f : V → Fin k) (R : Finset (Fin k)) :
    vol G (partSet f R) = ∑ v, if f v ∈ R then G.degree v else 0 := by
  unfold vol partSet
  rw [Finset.sum_filter]

lemma cut_partSet {k : ℕ} (f : V → Fin k) (R : Finset (Fin k)) :
    edgesBetween G (partSet f R) (partSet f R)ᶜ =
      ∑ u, ∑ v, if G.Adj u v ∧ f u ∈ R ∧ f v ∉ R then 1 else 0 := by
  rw [edgesBetween_eq]
  unfold partSet
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro u _
  split_ifs with hu
  · have hc : (univ.filter (fun v => f v ∈ R))ᶜ = univ.filter (fun v => f v ∉ R) := by
      ext v; simp
    rw [hc, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases hv : f v ∈ R <;> by_cases ha : G.Adj u v <;> simp [hv, ha, hu]
  · symm
    apply Finset.sum_eq_zero
    intro v _
    simp [hu]

/-- Averaging over all `(s+1)`-subsets of the `2s+3` parts (Proposition B.2 with
`k = 2s+3`, `r = s+1`). -/
lemma averaging (hm : 0 < numEdges G) (hiso : NoIsolated G) (s : ℕ) (f : V → Fin (2 * s + 3))
    (hbal : ∀ R ∈ (univ : Finset (Fin (2 * s + 3))).powersetCard (s + 1),
      vol G (partSet f R) ≤ numEdges G) :
    conductance G ≤ ((s : ℚ) + 2) / (2 * s + 2) := by
  set P := (univ : Finset (Fin (2 * s + 3))).powersetCard (s + 1) with hP
  set h := conductance G
  set m := numEdges G
  have hstep : ∀ R ∈ P, h * (vol G (partSet f R) : ℚ) ≤
      (edgesBetween G (partSet f R) (partSet f R)ᶜ : ℚ) :=
    fun R hR => cond_mul_vol_le G hm hiso _ (hbal R hR)
  have hsum := Finset.sum_le_sum hstep
  rw [← Finset.mul_sum] at hsum
  -- total volume
  have hvol : ∑ R ∈ P, vol G (partSet f R) = 2 * m * (2 * s + 2).choose s := by
    simp_rw [vol_partSet]
    rw [Finset.sum_comm]
    have : ∀ v : V, ∑ R ∈ P, (if f v ∈ R then G.degree v else 0) =
        G.degree v * (2 * s + 2).choose s := by
      intro v
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, hP,
        card_filter_mem _ _ (mem_univ _), card_univ, Fintype.card_fin, mul_comm]
      congr 2
    rw [Finset.sum_congr rfl (fun v _ => this v), ← Finset.sum_mul]
    rw [G.sum_degrees_eq_twice_card_edges]
    rfl
  -- total cut
  have hcut : ∑ R ∈ P, edgesBetween G (partSet f R) (partSet f R)ᶜ ≤
      2 * m * (2 * s + 1).choose s := by
    simp_rw [cut_partSet]
    rw [Finset.sum_comm]
    have : ∀ u : V, ∑ R ∈ P, ∑ v, (if G.Adj u v ∧ f u ∈ R ∧ f v ∉ R then 1 else 0) ≤
        G.degree u * (2 * s + 1).choose s := by
      intro u
      rw [Finset.sum_comm, degree_eq_sum, Finset.sum_mul]
      apply Finset.sum_le_sum
      intro v _
      by_cases ha : G.Adj u v
      · simp only [ha, true_and, if_true, one_mul]
        rw [← Finset.card_filter]
        by_cases he : f u = f v
        · rw [he]
          have : P.filter (fun R => f v ∈ R ∧ f v ∉ R) = ∅ := by
            apply Finset.filter_false_of_mem
            intro R _ h
            exact h.2 h.1
          rw [this, card_empty]
          exact Nat.zero_le _
        · rw [hP, card_filter_mem_notMem _ _ _ he (mem_univ _) (mem_univ _), card_univ,
            Fintype.card_fin]
          apply le_of_eq
          congr 1
      · simp [ha]
    calc ∑ u, ∑ R ∈ P, ∑ v, (if G.Adj u v ∧ f u ∈ R ∧ f v ∉ R then 1 else 0)
        ≤ ∑ u, G.degree u * (2 * s + 1).choose s := Finset.sum_le_sum (fun u _ => this u)
      _ = 2 * m * (2 * s + 1).choose s := by
          rw [← Finset.sum_mul, G.sum_degrees_eq_twice_card_edges]
          rfl
  have hvolQ : (∑ R ∈ P, (vol G (partSet f R) : ℚ)) =
      2 * (m : ℚ) * ((2 * s + 2).choose s : ℕ) := by
    rw [← Nat.cast_sum, hvol]
    push_cast
    ring
  have hcutQ : (∑ R ∈ P, (edgesBetween G (partSet f R) (partSet f R)ᶜ : ℚ)) ≤
      2 * (m : ℚ) * ((2 * s + 1).choose s : ℕ) := by
    rw [← Nat.cast_sum]
    have := hcut
    exact_mod_cast this
  rw [hvolQ] at hsum
  have hfin := hsum.trans hcutQ
  -- choose identity
  have hid : (2 * s + 1).choose s * (2 * s + 1 + 1) = (2 * s + 1 + 1).choose s * (2 * s + 1 + 1 - s) :=
    Nat.choose_mul_succ_eq (2 * s + 1) s
  have hid' : ((2 * s + 1).choose s : ℚ) * (2 * s + 2) = ((2 * s + 2).choose s : ℚ) * (s + 2) := by
    have e1 : 2 * s + 1 + 1 - s = s + 2 := by omega
    rw [e1] at hid
    have e2 : 2 * s + 1 + 1 = 2 * s + 2 := by omega
    rw [e2] at hid
    exact_mod_cast hid
  have hcpos : (0 : ℚ) < ((2 * s + 2).choose s : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  have hmpos : (0 : ℚ) < m := by exact_mod_cast hm
  rw [le_div_iff₀ (by positivity)]
  have key : h * (2 * (m : ℚ) * ((2 * s + 2).choose s : ℕ)) * (2 * s + 2) ≤
      2 * (m : ℚ) * ((2 * s + 2).choose s : ℕ) * (s + 2) := by
    calc h * (2 * (m : ℚ) * ((2 * s + 2).choose s : ℕ)) * (2 * s + 2)
        ≤ 2 * (m : ℚ) * ((2 * s + 1).choose s : ℕ) * (2 * s + 2) := by
          apply mul_le_mul_of_nonneg_right hfin; positivity
      _ = 2 * (m : ℚ) * (((2 * s + 1).choose s : ℚ) * (2 * s + 2)) := by push_cast; ring
      _ = 2 * (m : ℚ) * ((2 * s + 2).choose s : ℕ) * (s + 2) := by rw [hid']; push_cast; ring
  have hpos2 : (0 : ℚ) < 2 * (m : ℚ) * ((2 * s + 2).choose s : ℕ) := by positivity
  nlinarith

/-- Greedy balanced partition: every part has volume at most `vol(T)/k + Δ`. -/
lemma exists_balanced (k : ℕ) (hk : 0 < k) (T : Finset V) :
    ∃ f : V → Fin k, ∀ i : Fin k,
      k * (∑ v ∈ T.filter (fun v => f v = i), G.degree v) ≤
        (∑ v ∈ T, G.degree v) + k * G.maxDegree := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⟨0, hk⟩, fun i => ?_⟩
    simp
  | insert a T haT ih =>
    obtain ⟨f', hf'⟩ := ih
    set W : Fin k → ℕ := fun i => ∑ v ∈ T.filter (fun v => f' v = i), G.degree v with hW
    obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image (univ : Finset (Fin k)) W
      ⟨⟨0, hk⟩, mem_univ _⟩
    refine ⟨Function.update f' a i0, fun i => ?_⟩
    have hT : T.filter (fun v => Function.update f' a i0 v = i) = T.filter (fun v => f' v = i) := by
      apply Finset.filter_congr
      intro v hv
      have : v ≠ a := fun h => haT (h ▸ hv)
      rw [Function.update_of_ne this]
    have hsplit : (∑ v ∈ (insert a T).filter (fun v => Function.update f' a i0 v = i),
        G.degree v) = (if i0 = i then G.degree a else 0) + W i := by
      rw [Finset.filter_insert]
      simp only [Function.update_self]
      split_ifs with h
      · rw [Finset.sum_insert (fun h' => haT (Finset.mem_filter.1 h').1), hT]
      · rw [hT, zero_add]
    rw [hsplit, Finset.sum_insert haT]
    have hda : G.degree a ≤ G.maxDegree := G.degree_le_maxDegree a
    have hfib : ∑ j : Fin k, W j = ∑ v ∈ T, G.degree v := Finset.sum_fiberwise T f' _
    split_ifs with h
    · subst h
      have hmin : k * W i0 ≤ ∑ j : Fin k, W j := by
        calc k * W i0 = ∑ _j : Fin k, W i0 := by simp
          _ ≤ ∑ j : Fin k, W j := Finset.sum_le_sum (fun j _ => hi0 j (mem_univ j))
      rw [hfib] at hmin
      nlinarith
    · have := hf' i
      simp only [zero_add]
      have : k * W i ≤ ∑ v ∈ T, G.degree v + k * G.maxDegree := this
      omega

lemma vol_partSet_eq_sum {k : ℕ} (f : V → Fin k) (R : Finset (Fin k)) :
    vol G (partSet f R) = ∑ i ∈ R, ∑ v ∈ univ.filter (fun v => f v = i), G.degree v := by
  rw [vol_partSet]
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_ite_eq]

end Graph2


theorem main {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : NoIsolated G) :
    (conductance G : ℝ) ≤ 1 / 2 + 4 * Real.sqrt ((G.maxDegree : ℝ) / numEdges G) := by
  have hsq0 : 0 ≤ Real.sqrt ((G.maxDegree : ℝ) / numEdges G) := Real.sqrt_nonneg _
  by_cases hne : (properSets V).Nonempty
  swap
  · have : conductance G = 0 := by
      unfold conductance
      rw [dif_neg hne]
    rw [this]
    push_cast
    linarith
  obtain ⟨S0, hS0⟩ := hne
  have hS0' := hS0
  unfold properSets at hS0'
  simp only [mem_filter, mem_univ, true_and] at hS0'
  obtain ⟨w, -⟩ := hS0'.1
  have hdw := hG w
  have hmpos : 0 < numEdges G := by
    have h1 := G.sum_degrees_eq_twice_card_edges
    have h2 : G.degree w ≤ ∑ v, G.degree v :=
      Finset.single_le_sum (f := fun v => G.degree v) (fun _ _ => Nat.zero_le _) (mem_univ w)
    unfold numEdges
    omega
  have hΔpos : 0 < G.maxDegree := lt_of_lt_of_le hdw (G.degree_le_maxDegree w)
  set y := Real.sqrt ((G.maxDegree : ℝ) / numEdges G) with hy
  have hmR : (0 : ℝ) < numEdges G := by exact_mod_cast hmpos
  have hΔR : (0 : ℝ) < G.maxDegree := by exact_mod_cast hΔpos
  have hypos : 0 < y := Real.sqrt_pos.mpr (div_pos hΔR hmR)
  have hy2 : y ^ 2 = (G.maxDegree : ℝ) / numEdges G := Real.sq_sqrt (by positivity)
  by_cases hbig : 1 / 8 ≤ y
  · have h1 : conductance G ≤ 1 :=
      (conductance_le_condSet G hS0).trans (condSet_le_one G S0)
    have h1' : (conductance G : ℝ) ≤ 1 := by exact_mod_cast h1
    linarith
  push Not at hbig
  set x : ℝ := 1 / (8 * y) with hx
  have hxy : x * y = 1 / 8 := by rw [hx]; field_simp
  have hx1 : 1 < x := by
    rw [hx, lt_div_iff₀ (by positivity)]
    linarith
  set r : ℕ := ⌈x⌉₊ with hr
  have hrx : x ≤ r := Nat.le_ceil x
  have hrx' : (r : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith)
  have hr1 : 1 ≤ r := by
    have : (0 : ℝ) < r := by linarith
    exact_mod_cast this
  obtain ⟨s, hs⟩ : ∃ s, r = s + 1 := ⟨r - 1, by omega⟩
  rw [hs] at hrx hrx'
  -- balance condition `(s+1)(2s+3) Δ ≤ m`
  have hbalR : ((s : ℝ) + 1) * (2 * s + 3) * G.maxDegree ≤ numEdges G := by
    have hrR : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
    rw [hrR] at hrx hrx'
    have hry : ((s : ℝ) + 1) * y < 1 / 4 := by nlinarith
    have hΔ : (G.maxDegree : ℝ) = y ^ 2 * numEdges G := by
      rw [hy2]; field_simp
    rw [hΔ]
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have h3 : ((s : ℝ) + 1) * (2 * s + 3) ≤ 3 * ((s : ℝ) + 1) ^ 2 := by nlinarith
    have h4 : ((s : ℝ) + 1) ^ 2 * y ^ 2 < 1 / 16 := by
      have : (((s : ℝ) + 1) * y) ^ 2 < (1 / 4) ^ 2 := by
        apply pow_lt_pow_left₀ hry (by positivity) (by norm_num)
      nlinarith
    have h5 : ((s : ℝ) + 1) * (2 * s + 3) * y ^ 2 ≤ 3 / 16 := by
      nlinarith [sq_nonneg y]
    nlinarith
  have hbal : (s + 1) * (2 * s + 3) * G.maxDegree ≤ numEdges G := by
    have : (((s + 1) * (2 * s + 3) * G.maxDegree : ℕ) : ℝ) ≤ (numEdges G : ℝ) := by
      push_cast; linarith
    exact_mod_cast this
  obtain ⟨f, hf⟩ := exists_balanced G (2 * s + 3) (by omega) univ
  have hvolU : ∑ v ∈ (univ : Finset V), G.degree v = 2 * numEdges G :=
    G.sum_degrees_eq_twice_card_edges
  rw [hvolU] at hf
  have hR : ∀ R ∈ (univ : Finset (Fin (2 * s + 3))).powersetCard (s + 1),
      vol G (partSet f R) ≤ numEdges G := by
    intro R hR
    rw [mem_powersetCard] at hR
    rw [vol_partSet_eq_sum]
    have hk : (2 * s + 3) * (∑ i ∈ R, ∑ v ∈ univ.filter (fun v => f v = i), G.degree v) ≤
        (2 * s + 3) * numEdges G := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ R, (2 * s + 3) * ∑ v ∈ univ.filter (fun v => f v = i), G.degree v
          ≤ ∑ _i ∈ R, (2 * numEdges G + (2 * s + 3) * G.maxDegree) :=
            Finset.sum_le_sum (fun i _ => hf i)
        _ = (s + 1) * (2 * numEdges G + (2 * s + 3) * G.maxDegree) := by
            rw [Finset.sum_const, hR.2, smul_eq_mul]
        _ ≤ (2 * s + 3) * numEdges G := by nlinarith
    exact Nat.le_of_mul_le_mul_left hk (by omega)
  have hcond := averaging G hmpos hG s f hR
  have hcondR : (conductance G : ℝ) ≤ ((s : ℝ) + 2) / (2 * s + 2) := by
    have : ((conductance G : ℚ) : ℝ) ≤ ((((s : ℚ) + 2) / (2 * s + 2) : ℚ) : ℝ) := by
      exact_mod_cast hcond
    simpa using this
  have hrR : ((s + 1 : ℕ) : ℝ) = (s : ℝ) + 1 := by push_cast; ring
  rw [hrR] at hrx
  have hfinal : ((s : ℝ) + 2) / (2 * s + 2) ≤ 1 / 2 + 4 * y := by
    rw [div_le_iff₀ (by positivity)]
    have : 1 ≤ 8 * ((s : ℝ) + 1) * y := by nlinarith
    nlinarith
  linarith

end BSSSProp12

theorem solution {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : BassanSimonSkermanSpiro2026.NoIsolated G) :
    (BassanSimonSkermanSpiro2026.conductance G : ℝ) ≤
      1 / 2 + 4 * Real.sqrt ((G.maxDegree : ℝ) / BassanSimonSkermanSpiro2026.numEdges G) :=
  BSSSProp12.main G hG
