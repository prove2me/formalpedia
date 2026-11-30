-- Prove2me | solution 1 for SPGT.crst_17_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:59:14.22214+00:00
-- url     : https://prove2.me/submissions/c3fc6bba-14c7-4133-a3fe-9bd45ac14509

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_34.hex_b0.Def_StrongPerfectGraph_Main_IsPerfect
import Definitions.hex_44.hex_1a.Def_StrongPerfectGraph_Main_IsBasic
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_87.hex_da.Def_StrongPerfectGraph_Main_IsMinimumImperfect
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem isHole_of_IHole {H : SimpleGraph V} {c : ℕ → V} {m : ℕ} (h : IHole H c m) :
    IsHole H ((List.range m).map c) := by
  unfold StrongPerfectGraph.Main.IsHole
  refine ⟨by simpa using h.four, ?_, ?_⟩
  · refine List.Nodup.map_on ?_ (List.nodup_range)
    intro x hx y hy hxy
    exact h.inj x y (List.mem_range.mp hx) (List.mem_range.mp hy) hxy
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_map, List.length_range] at hi hj
    simp only [List.get_eq_getElem, List.getElem_map, List.getElem_range, List.length_map,
      List.length_range]
    rw [h.adj i j hi hj, succ_mod_eq' hi, succ_mod_eq' hj]
    split_ifs <;> omega
theorem cyc_range_map (c : ℕ → V) (m i t : ℕ) (hm : 0 < m) :
    cyc ((List.range m).map c) i t = some (c ((i + t) % m)) := by
  unfold cyc
  simp only [List.length_map, List.length_range]
  rw [List.getElem?_map, List.getElem?_range (Nat.mod_lt _ hm)]
  rfl
theorem mem_range_map {c : ℕ → V} {m : ℕ} {v : V} :
    v ∈ (List.range m).map c ↔ ∃ t, t < m ∧ c t = v := by
  simp [List.mem_map, List.mem_range]
theorem link_triangle {G : SimpleGraph V} (hB : IsBerge G) (v : V) (p : Fin 3 → ℕ → V)
    (k : Fin 3 → ℕ) (hp : ∀ i, IP G (p i) (k i)) (hv : ∀ i t, t ≤ k i → v ≠ p i t)
    (hdisj : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j → p i s ≠ p j t)
    (hedge : ∀ i j, i ≠ j → ∀ s t, s ≤ k i → t ≤ k j →
      (G.Adj (p i s) (p j t) ↔ (s = 0 ∧ t = 0)))
    (hnb : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t)) :
    ∃ i j, i ≠ j ∧ G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
  classical
  have hmin : ∀ i, ∃ t, t ≤ k i ∧ G.Adj v (p i t) ∧ ∀ s, s < t → ¬ G.Adj v (p i s) := by
    intro i
    obtain ⟨w, -, hw1, hw2, hw3⟩ := exists_min (P := fun t => t ≤ k i ∧ G.Adj v (p i t))
      (i := 0) (j := k i) (by obtain ⟨t, ht, ha⟩ := hnb i; exact ⟨t, by omega, ht, ⟨ht, ha⟩⟩)
    exact ⟨w, hw2.1, hw2.2, fun s hs ha => hw3 s (by omega) hs ⟨by omega, ha⟩⟩
  choose t ht hta htm using hmin
  have key : ∀ i j, i ≠ j → t i % 2 = t j % 2 → G.Adj v (p i 0) ∧ G.Adj v (p j 0) := by
    intro i j hij hpar
    by_cases h00 : t i = 0 ∧ t j = 0
    · exact ⟨by simpa [h00.1] using hta i, by simpa [h00.2] using hta j⟩
    exfalso
    have hti := ht i
    have htj := ht j
    have hrev := (hp i).sub 0 (t i) (Nat.zero_le _) (ht i) |>.rev
    have hpj := (hp j).sub 0 (t j) (Nat.zero_le _) (ht j)
    simp only [Nat.zero_add, Nat.sub_zero] at hrev hpj
    have happ := IP.append hrev hpj
      (fun s u hs hu => hdisj i j hij _ _ (by omega) (by omega))
      (fun s u hs hu => by
        rw [hedge i j hij _ _ (by omega) (by omega)]
        omega)
    have := apex_even hB.1 happ (by omega) v
      (fun s hs => by
        by_cases h1 : s ≤ t i
        · rw [app_le h1]; exact hv i _ (by omega)
        · rw [app_gt (by omega)]; exact hv j _ (by omega))
      (by rw [app_le (Nat.zero_le _)]; simpa using hta i)
      (by
        rw [app_gt (by omega)]
        have : t i + t j + 1 - t i - 1 = t j := by omega
        rw [this]; exact hta j)
      (fun s h1 h2 => by
        by_cases h3 : s ≤ t i
        · rw [app_le h3]; exact htm i _ (by omega)
        · rw [app_gt (by omega)]; exact htm j _ (by omega))
    rw [Nat.even_iff] at this
    omega
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  by_cases e1 : t 0 % 2 = t 1 % 2
  · exact ⟨0, 1, h01, key 0 1 h01 e1⟩
  by_cases e2 : t 0 % 2 = t 2 % 2
  · exact ⟨0, 2, h02, key 0 2 h02 e2⟩
  exact ⟨1, 2, h12, key 1 2 h12 (by omega)⟩
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
def cons (z : V) (q : ℕ → V) : ℕ → V := fun t => if t = 0 then z else q (t - 1)
@[simp] theorem cons_zero (z : V) (q : ℕ → V) : cons z q 0 = z := by simp [cons]
@[simp] theorem cons_succ (z : V) (q : ℕ → V) (t : ℕ) : cons z q (t + 1) = q t := by simp [cons]
theorem _root_.SPGT.RR.IP.zero' (H : SimpleGraph V) (p : ℕ → V) : IP H p 0 :=
  ⟨fun i j hi hj _ => by omega, fun i j hi hj => by
    have : i = 0 := by omega
    have : j = 0 := by omega
    subst_vars
    simp⟩
theorem _root_.SPGT.RR.IP.mono_len {H : SimpleGraph V} {p : ℕ → V} {k k' : ℕ} (h : IP H p k) (hk : k' ≤ k) :
    IP H p k' :=
  ⟨fun i j hi hj hij => h.inj i j (by omega) (by omega) hij,
   fun i j hi hj => h.adj i j (by omega) (by omega)⟩
theorem _root_.SPGT.RR.IP.revsub {H : SimpleGraph V} {p : ℕ → V} {k : ℕ} (h : IP H p k) {j : ℕ} (hj : j ≤ k) :
    IP H (fun t => p (j - t)) j :=
  ⟨fun a b ha hb hab => by
    have := h.inj (j - a) (j - b) (by omega) (by omega) hab
    omega,
   fun a b ha hb => by
    rw [h.adj (j - a) (j - b) (by omega) (by omega)]
    omega⟩
theorem _root_.SPGT.RR.IP.cons' {H : SimpleGraph V} {q : ℕ → V} {l : ℕ} (h : IP H q l) (z : V)
    (hz : ∀ t, t ≤ l → z ≠ q t) (ha : ∀ t, t ≤ l → (H.Adj z (q t) ↔ t = 0)) :
    IP H (cons z q) (l + 1) := by
  refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
  · rcases i with _ | i <;> rcases j with _ | j
    · rfl
    · simp only [cons_zero, cons_succ] at hij
      exact absurd hij (hz j (by omega))
    · simp only [cons_zero, cons_succ] at hij
      exact absurd hij.symm (hz i (by omega))
    · simp only [cons_succ] at hij
      have := h.inj i j (by omega) (by omega) hij
      omega
  · rcases i with _ | i <;> rcases j with _ | j
    · simp
    · simp only [cons_zero, cons_succ]
      rw [ha j (by omega)]
      omega
    · simp only [cons_zero, cons_succ]
      rw [SimpleGraph.adj_comm, ha i (by omega)]
      omega
    · simp only [cons_succ]
      rw [h.adj i j (by omega) (by omega)]
      omega
theorem consec_or_even {G : SimpleGraph V} (hB : IsBerge G) {p : ℕ → V} {k : ℕ} (hp : IP G p k)
    {z : V} (hz : ∀ t, t ≤ k → z ≠ p t) :
    ∀ n i j, j - i = n → i ≤ j → j ≤ k → G.Adj z (p i) → G.Adj z (p j) →
      (∃ s, i ≤ s ∧ s < j ∧ G.Adj z (p s) ∧ G.Adj z (p (s + 1))) ∨ Even (j - i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro i j hn hij hjk hi hj
  by_cases hij' : i = j
  · subst hij'; right; simp
  obtain ⟨s, hs1, hs2, hs3, hs4⟩ := exists_max (P := fun t => G.Adj z (p t)) (i := i)
    (j := j - 1) ⟨i, le_rfl, by omega, hi⟩
  by_cases hsj : s + 1 = j
  · left
    exact ⟨s, hs1, by omega, hs3, by rw [hsj]; exact hj⟩
  have he := seg_even hB hp hz (i := s) (j := j) (by omega) hjk hs3 hj
    (fun t h1 h2 => hs4 t h1 (by omega))
  rcases IH (s - i) (by omega) i s rfl hs1 (by omega) hi hs3 with h | h
  · left
    obtain ⟨s', h1, h2, h3, h4⟩ := h
    exact ⟨s', h1, by omega, h3, h4⟩
  · right
    obtain ⟨u, hu⟩ := he
    obtain ⟨w, hw⟩ := h
    exact ⟨u + w, by omega⟩
theorem reach_seg {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (T : Finset V) :
    ∀ d i, i + d ≤ ℓ → (∀ t, i ≤ t → t ≤ i + d → q t ∈ T) →
      (Hgraph G T).Reachable (q i) (q (i + d)) := by
  intro d
  induction d with
  | zero => intro i _ _; exact SimpleGraph.Reachable.refl _
  | succ d ih =>
    intro i hd hT
    refine (ih i (by omega) (fun t h1 h2 => hT t h1 (by omega))).trans ?_
    refine SimpleGraph.Adj.reachable ?_
    refine ⟨?_, hT _ (by omega) (by omega), hT _ (by omega) (by omega)⟩
    rw [hq.adj _ _ (by omega) (by omega)]
    omega
theorem reach_seg' {G : SimpleGraph V} {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (T : Finset V)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ ℓ) (hT : ∀ t, i ≤ t → t ≤ j → q t ∈ T) :
    (Hgraph G T).Reachable (q i) (q j) := by
  have := reach_seg hq T (j - i) i (by omega) (fun t h1 h2 => hT t h1 (by omega))
  rwa [Nat.add_sub_cancel' hij] at this
theorem AC_compl_iff {G : SimpleGraph V} {X : Finset V} :
    AC Gᶜ X ↔ X.Nonempty ∧ ∀ a ∈ X, ∀ b ∈ X, (Hgraph G X).Reachable a b := by
  unfold AC
  rw [compl_compl]
theorem comp_exists [DecidableEq V] (G : SimpleGraph V) (T : Finset V) {u : V} (hu : u ∈ T) :
    ∃ K : Finset V, K ⊆ T ∧ AC Gᶜ K ∧ ∀ v ∈ T, (Hgraph G T).Reachable u v → v ∈ K := by
  classical
  let K := T.filter (fun v => (Hgraph G T).Reachable u v)
  have hK : ∀ v, (Hgraph G T).Reachable u v → (Hgraph G K).Reachable u v := by
    intro v h
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    induction h with
    | refl => exact SimpleGraph.Reachable.refl _
    | tail hab hbc ih =>
      rename_i b c
      have hbK : b ∈ K := Finset.mem_filter.mpr ⟨hbc.2.1,
        (SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab⟩
      have hcK : c ∈ K := Finset.mem_filter.mpr ⟨hbc.2.2,
        ((SimpleGraph.reachable_iff_reflTransGen _ _).mpr hab).trans hbc.reachable⟩
      exact ih.trans (SimpleGraph.Adj.reachable ⟨hbc.1, hbK, hcK⟩)
  refine ⟨K, Finset.filter_subset _ _, ?_, fun v hv h => Finset.mem_filter.mpr ⟨hv, h⟩⟩
  rw [AC_compl_iff]
  refine ⟨⟨u, Finset.mem_filter.mpr ⟨hu, SimpleGraph.Reachable.refl _⟩⟩, fun a ha b hb => ?_⟩
  exact (hK a (Finset.mem_filter.mp ha).2).symm.trans (hK b (Finset.mem_filter.mp hb).2)
theorem mem_L {p : ℕ → V} {k : ℕ} {x : V} : x ∈ (List.range (k + 1)).map p ↔ ∃ t, t ≤ k ∧ p t = x := by
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
  · rintro ⟨t, ht, rfl⟩; exact ⟨t, by omega, rfl⟩
theorem head_L (p : ℕ → V) (k : ℕ) : ((List.range (k + 1)).map p).head? = some (p 0) := by
  rw [List.head?_map, List.head?_range]
  rfl
theorem last_L (p : ℕ → V) (k : ℕ) : ((List.range (k + 1)).map p).getLast? = some (p k) := by
  rw [List.getLast?_map, List.getLast?_range]
  rfl
theorem pair_ok {G : SimpleGraph V} {p p' : ℕ → V} {k k' : ℕ} (h : IP G p k) (h' : IP G p' k')
    (e : ∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0) ∨ (s = k ∧ t = k'))) :
    ∀ x ∈ (List.range (k + 1)).map p, ∀ y ∈ (List.range (k' + 1)).map p',
      (G.Adj x y ↔ (((List.range (k + 1)).map p).head? = some x ∧
          ((List.range (k' + 1)).map p').head? = some y) ∨
        (((List.range (k + 1)).map p).getLast? = some x ∧
          ((List.range (k' + 1)).map p').getLast? = some y)) := by
  intro x hx y hy
  obtain ⟨s, hs, rfl⟩ := mem_L.mp hx
  obtain ⟨t, ht, rfl⟩ := mem_L.mp hy
  rw [head_L, head_L, last_L, last_L, e s t hs ht]
  simp only [Option.some.injEq]
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl ⟨h.inj _ _ (Nat.zero_le _) hs h1 |>.symm, h'.inj _ _ (Nat.zero_le _) ht h2 |>.symm⟩
    · exact Or.inr ⟨h.inj _ _ le_rfl hs h1 |>.symm, h'.inj _ _ le_rfl ht h2 |>.symm⟩
theorem prism3 {G : SimpleGraph V} (hLP : ¬ ContainsLongPrism G) {p0 p1 p2 : ℕ → V}
    {k0 k1 k2 : ℕ} (h0 : IP G p0 k0) (h1 : IP G p1 k1) (h2 : IP G p2 k2) (hk0 : 1 ≤ k0)
    (hk1 : 1 ≤ k1) (hk2 : 1 ≤ k2)
    (d01 : ∀ s t, s ≤ k0 → t ≤ k1 → p0 s ≠ p1 t) (d02 : ∀ s t, s ≤ k0 → t ≤ k2 → p0 s ≠ p2 t)
    (d12 : ∀ s t, s ≤ k1 → t ≤ k2 → p1 s ≠ p2 t)
    (e01 : ∀ s t, s ≤ k0 → t ≤ k1 → (G.Adj (p0 s) (p1 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k0 ∧ t = k1)))
    (e02 : ∀ s t, s ≤ k0 → t ≤ k2 → (G.Adj (p0 s) (p2 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k0 ∧ t = k2)))
    (e12 : ∀ s t, s ≤ k1 → t ≤ k2 → (G.Adj (p1 s) (p2 t) ↔ (s = 0 ∧ t = 0) ∨ (s = k1 ∧ t = k2))) :
    k0 = 1 ∧ k1 = 1 ∧ k2 = 1 := by
  have sym : ∀ {p p' : ℕ → V} {k k' : ℕ},
      (∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0) ∨ (s = k ∧ t = k'))) →
      (∀ s t, s ≤ k' → t ≤ k → (G.Adj (p' s) (p t) ↔ (s = 0 ∧ t = 0) ∨ (s = k' ∧ t = k))) := by
    intro p p' k k' e s t hs ht
    rw [SimpleGraph.adj_comm, e t s ht hs]
    tauto
  have dsym : ∀ {p p' : ℕ → V} {k k' : ℕ}, (∀ s t, s ≤ k → t ≤ k' → p s ≠ p' t) →
      ∀ x ∈ (List.range (k' + 1)).map p', x ∉ (List.range (k + 1)).map p := by
    intro p p' k k' d x hx hx'
    obtain ⟨s, hs, rfl⟩ := mem_L.mp hx
    obtain ⟨t, ht, ht'⟩ := mem_L.mp hx'
    exact d t s ht hs ht'
  let P : Fin 3 → List V := ![(List.range (k0 + 1)).map p0, (List.range (k1 + 1)).map p1,
    (List.range (k2 + 1)).map p2]
  have hP : IsPrism G P := by
    refine ⟨fun i => ?_, fun i j hij => ?_, fun i j hij => ?_⟩
    · fin_cases i
      · exact ⟨isInducedPath_of_IP h0, by simp [P]; omega⟩
      · exact ⟨isInducedPath_of_IP h1, by simp [P]; omega⟩
      · exact ⟨isInducedPath_of_IP h2, by simp [P]; omega⟩
    · have d10 := fun s t hs ht => (d01 t s ht hs).symm
      have d20 := fun s t hs ht => (d02 t s ht hs).symm
      have d21 := fun s t hs ht => (d12 t s ht hs).symm
      fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [P]
      · exact dsym d10
      · exact dsym d20
      · exact dsym d01
      · exact dsym d21
      · exact dsym d02
      · exact dsym d12
    · fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [P]
      · exact pair_ok h0 h1 e01
      · exact pair_ok h0 h2 e02
      · exact pair_ok h1 h0 (sym e01)
      · exact pair_ok h1 h2 e12
      · exact pair_ok h2 h0 (sym e02)
      · exact pair_ok h2 h1 (sym e12)
  by_contra hne
  apply hLP
  refine ⟨P, hP, ?_⟩
  by_cases a0 : k0 = 1
  · by_cases a1 : k1 = 1
    · exact ⟨2, by simp [P]; omega⟩
    · exact ⟨1, by simp [P]; omega⟩
  · exact ⟨0, by simp [P]; omega⟩
theorem link3 {G : SimpleGraph V} (hB : IsBerge G) (v : V) {p0 p1 p2 : ℕ → V}
    {k0 k1 k2 : ℕ} (h0 : IP G p0 k0) (h1 : IP G p1 k1) (h2 : IP G p2 k2)
    (hv0 : ∀ t, t ≤ k0 → v ≠ p0 t) (hv1 : ∀ t, t ≤ k1 → v ≠ p1 t)
    (hv2 : ∀ t, t ≤ k2 → v ≠ p2 t)
    (d01 : ∀ s t, s ≤ k0 → t ≤ k1 → p0 s ≠ p1 t) (d02 : ∀ s t, s ≤ k0 → t ≤ k2 → p0 s ≠ p2 t)
    (d12 : ∀ s t, s ≤ k1 → t ≤ k2 → p1 s ≠ p2 t)
    (e01 : ∀ s t, s ≤ k0 → t ≤ k1 → (G.Adj (p0 s) (p1 t) ↔ (s = 0 ∧ t = 0)))
    (e02 : ∀ s t, s ≤ k0 → t ≤ k2 → (G.Adj (p0 s) (p2 t) ↔ (s = 0 ∧ t = 0)))
    (e12 : ∀ s t, s ≤ k1 → t ≤ k2 → (G.Adj (p1 s) (p2 t) ↔ (s = 0 ∧ t = 0)))
    (n0 : ∃ t, t ≤ k0 ∧ G.Adj v (p0 t)) (n1 : ∃ t, t ≤ k1 ∧ G.Adj v (p1 t))
    (n2 : ∃ t, t ≤ k2 ∧ G.Adj v (p2 t)) :
    (G.Adj v (p0 0) ∧ G.Adj v (p1 0)) ∨ (G.Adj v (p0 0) ∧ G.Adj v (p2 0)) ∨
      (G.Adj v (p1 0) ∧ G.Adj v (p2 0)) := by
  have sym : ∀ {p p' : ℕ → V} {k k' : ℕ},
      (∀ s t, s ≤ k → t ≤ k' → (G.Adj (p s) (p' t) ↔ (s = 0 ∧ t = 0))) →
      (∀ s t, s ≤ k' → t ≤ k → (G.Adj (p' s) (p t) ↔ (s = 0 ∧ t = 0))) := by
    intro p p' k k' e s t hs ht
    rw [SimpleGraph.adj_comm, e t s ht hs]
    tauto
  have d10 := fun s t hs ht => (d01 t s ht hs).symm
  have d20 := fun s t hs ht => (d02 t s ht hs).symm
  have d21 := fun s t hs ht => (d12 t s ht hs).symm
  obtain ⟨i, j, hij, hi, hj⟩ := link_triangle hB v ![p0, p1, p2] ![k0, k1, k2]
    (fun i => by fin_cases i <;> simpa)
    (fun i t ht => by fin_cases i <;> simp at ht ⊢ <;> [exact hv0 t ht; exact hv1 t ht; exact hv2 t ht])
    (fun i j hij s t hs ht => by
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢ <;> (first | exact d01 s t hs ht | exact d02 s t hs ht | exact d12 s t hs ht | exact d10 s t hs ht | exact d20 s t hs ht | exact d21 s t hs ht))
    (fun i j hij s t hs ht => by
      fin_cases i <;> fin_cases j <;> simp at hij hs ht ⊢ <;> (first | exact e01 s t hs ht | exact e02 s t hs ht | exact e12 s t hs ht | exact sym e01 s t hs ht | exact sym e02 s t hs ht | exact sym e12 s t hs ht))
    (fun i => by fin_cases i <;> simpa)
  fin_cases i <;> fin_cases j <;> simp at hij hi hj <;> tauto
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
theorem claimA {G : SimpleGraph V} (hB : IsBerge G) (hOW : ¬ ContainsOddWheel G)
    {a1 a2 a3 : V} (h12 : G.Adj a1 a2) (h13 : G.Adj a1 a3) (h23 : G.Adj a2 a3)
    {q : ℕ → V} {ℓ : ℕ} (hq : IP G q ℓ) (hℓ : 1 ≤ ℓ)
    (hq1 : ∀ t, t ≤ ℓ → (G.Adj a1 (q t) ↔ t = 0)) (hq2 : ∀ t, t ≤ ℓ → (G.Adj a2 (q t) ↔ t = ℓ))
    (hne : ∀ t, t ≤ ℓ → q t ≠ a1 ∧ q t ≠ a2 ∧ q t ≠ a3)
    (h30 : ¬ G.Adj a3 (q 0)) (h3l : ¬ G.Adj a3 (q ℓ)) :
    ∀ t, t ≤ ℓ → ¬ G.Adj a3 (q t) := by
  intro t ht hadj
  have ht0 : t ≠ 0 := by rintro rfl; exact h30 hadj
  have htl : t ≠ ℓ := by rintro rfl; exact h3l hadj
  have hr : IP G (pair2 a2 a1) 1 := by
    refine ⟨fun i j hi hj hij => ?_, fun i j hi hj => ?_⟩
    · interval_cases i <;> interval_cases j <;> simp_all
    · interval_cases i <;> interval_cases j <;> simp_all [h12.symm]
  have hH : IHole G (app (pair2 a2 a1) 1 q) (1 + ℓ + 2) := by
    refine hole_of_append hr hq (fun i j hi hj => ?_) (fun i j hi hj => ?_) (by omega)
    · interval_cases i
      · simpa using (hne j hj).2.1.symm
      · simpa using (hne j hj).1.symm
    · interval_cases i
      · simp only [pair2_zero]
        rw [hq2 j hj]
        simp
      · simp only [pair2_one]
        rw [hq1 j hj]
        simp
  have hev : Even (1 + ℓ + 2) := hH.even hB.1
  set c := app (pair2 a2 a1) 1 q with hc
  have c0 : c 0 = a2 := by rw [hc, app_le (by omega)]; simp
  have c1 : c 1 = a1 := by rw [hc, app_le (by omega)]; simp
  have c2 : ∀ u, c (u + 2) = q u := by
    intro u; rw [hc, app_gt (by omega)]; congr 1
  obtain ⟨t1, -, ht1l, ht1a, ht1m⟩ := exists_min (P := fun s => G.Adj a3 (q s)) (i := 0) (j := ℓ)
    ⟨t, by omega, ht, hadj⟩
  obtain ⟨t2, -, ht2l, ht2a, ht2m⟩ := exists_max (P := fun s => G.Adj a3 (q s)) (i := 0) (j := ℓ)
    ⟨t, by omega, ht, hadj⟩
  have ht1t : t1 ≤ t := by
    by_contra h; exact ht1m t (by omega) (by omega) hadj
  have ht2t : t ≤ t2 := by
    by_contra h; exact ht2m t (by omega) ht hadj
  have ht1 : 1 ≤ t1 := by
    by_contra h; have : t1 = 0 := by omega
    exact h30 (this ▸ ht1a)
  have ht2 : t2 < ℓ := by
    by_contra h; have : t2 = ℓ := by omega
    exact h3l (this ▸ ht2a)
  have e1 : Even (t1 + 3) := close_even hB.1 (hq.mono_len (k' := t1) (by omega)) ht1
    (x := a3) (y := a1) h13.symm (fun s hs => (hne s (by omega)).2.2)
    (fun s hs => (hne s (by omega)).1) (by rw [SimpleGraph.adj_comm, hq1 0 (by omega)])
    (ht1a.symm) (fun s hs h => ht1m s (by omega) hs h.symm)
    (fun s h1 h2 h => by rw [SimpleGraph.adj_comm, hq1 s (by omega)] at h; omega)
  have e2 : Even (ℓ - t2 + 3) := close_even hB.1
    ((hq.revsub (j := ℓ) le_rfl).mono_len (k' := ℓ - t2) (by omega)) (by omega)
    (x := a3) (y := a2) h23.symm (fun s hs => (hne (ℓ - s) (by omega)).2.2)
    (fun s hs => (hne (ℓ - s) (by omega)).2.1)
    (by show G.Adj (q (ℓ - 0)) a2; rw [SimpleGraph.adj_comm, hq2 _ (by omega)]; omega)
    (by show G.Adj (q (ℓ - (ℓ - t2))) a3; rw [show ℓ - (ℓ - t2) = t2 by omega]; exact ht2a.symm)
    (fun s hs h => ht2m (ℓ - s) (by omega) (by omega) h.symm)
    (fun s h1 h2 h => by
      change G.Adj (q (ℓ - s)) a2 at h
      rw [SimpleGraph.adj_comm, hq2 _ (by omega)] at h; omega)
  rcases consec_or_even hB hq (z := a3) (fun s hs h => (hne s hs).2.2 h.symm) (t2 - t1) t1 t2 rfl
    (by omega) (by omega) ht1a ht2a with ⟨s, hs1, hs2, hs3, hs4⟩ | h
  swap
  · rw [Nat.even_iff] at hev e1 e2 h
    omega
  have hℓ3 : 3 ≤ ℓ := by rw [Nat.even_iff] at hev; omega
  apply hOW
  refine ⟨(List.range (1 + ℓ + 2)).map c, {a3}, ?_⟩
  have hlen : ((List.range (1 + ℓ + 2)).map c).length = 1 + ℓ + 2 := by simp
  have hcyc : ∀ i u v, cyc ((List.range (1 + ℓ + 2)).map c) i u = some v →
      v = c ((i + u) % (1 + ℓ + 2)) := by
    intro i u v h
    rw [cyc_range_map c _ _ _ (by omega)] at h
    exact (Option.some.inj h).symm
  have hC : ∀ v, IsCompleteTo G v {a3} ↔ G.Adj v a3 := by
    intro v; simp [IsCompleteTo]
  have hedge0 : ∀ u, u ≤ 1 → ∀ v, cyc ((List.range (1 + ℓ + 2)).map c) 0 u = some v →
      IsCompleteTo G v {a3} := by
    intro u hu v hv
    rw [hcyc _ _ _ hv, hC, Nat.mod_eq_of_lt (by omega)]
    interval_cases u
    · simpa [c0] using h23
    · simpa [c1] using h13
  refine ⟨isHole_of_IHole hH, by rw [hlen]; omega, ⟨a3, rfl⟩, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    obtain rfl : u = a3 := hu
    obtain rfl : v = u := hv
    exact SimpleGraph.Reachable.refl _
  · intro v hv hvY
    obtain ⟨u, hu, rfl⟩ := mem_range_map.mp hv
    have hvY' : c u = a3 := hvY
    rcases u with _ | _ | u
    · rw [c0] at hvY'; exact h23.ne hvY'
    · rw [c1] at hvY'; exact h13.ne hvY'
    · rw [c2] at hvY'; exact (hne u (by omega)).2.2 hvY'
  · rw [hlen]
    have m1 : (0 + 1) % (1 + ℓ + 2) = 1 := Nat.mod_eq_of_lt (by omega)
    have m2 : (s + 2 + 1) % (1 + ℓ + 2) = s + 3 := Nat.mod_eq_of_lt (by omega)
    refine ⟨0, s + 2, by omega, by omega, by omega, by rw [m1]; omega, by rw [m2]; omega,
      by rw [m1, m2]; omega, hedge0, ?_⟩
    intro u hu v hv
    rw [hcyc _ _ _ hv, hC, Nat.mod_eq_of_lt (by omega)]
    interval_cases u
    · rw [show s + 2 + 0 = s + 2 by rfl, c2]; exact hs3.symm
    · rw [show s + 2 + 1 = (s + 1) + 2 by omega, c2]; exact hs4.symm
  · rw [hlen]
    refine ⟨0, 1, by omega, odd_one, by omega, hedge0, ?_, ?_⟩
    · intro v hv
      rw [hcyc _ _ _ hv, hC, Nat.mod_eq_of_lt (by omega),
        show 0 + (1 + ℓ + 2 - 1) = ℓ + 2 by omega, c2]
      exact fun h => h3l h.symm
    · intro v hv
      rw [hcyc _ _ _ hv, hC, Nat.mod_eq_of_lt (by omega), show 0 + (1 + 1) = 0 + 2 by rfl, c2]
      exact fun h => h30 h.symm
end SPGT.S17
set_option autoImplicit false
namespace SPGT.S17
open StrongPerfectGraph.Main SPGT.RR
variable {V : Type*}
def Refl (G : SimpleGraph V) (a : Fin 3 → V) (F : Finset V) : Prop :=
  ∃ b : Fin 3 → V, (∀ i, b i ∈ F) ∧ (∀ i j, i ≠ j → G.Adj (b i) (b j)) ∧
    ∀ i j, (G.Adj (a i) (b j) ↔ i = j)
theorem third3 : ∀ i1 i2 : Fin 3, i1 ≠ i2 → ∃ i3, i3 ≠ i1 ∧ i3 ≠ i2 := by decide
theorem cover3 : ∀ i1 i2 i3 : Fin 3, i1 ≠ i2 → i3 ≠ i1 → i3 ≠ i2 →
    ∀ i, i = i1 ∨ i = i2 ∨ i = i3 := by decide
theorem core [DecidableEq V] {G : SimpleGraph V} (hB : IsBerge G)
    (hLP : ¬ ContainsLongPrism G) (hOW : ¬ ContainsOddWheel G)
    (a : Fin 3 → V) (ha : ∀ i j, i ≠ j → G.Adj (a i) (a j)) :
    ∀ n (F : Finset V), F.card = n → AC Gᶜ F → (∀ i, a i ∉ F) →
      (∀ i, ∃ f ∈ F, G.Adj (a i) f) →
      (∀ f ∈ F, ∀ i j, i ≠ j → G.Adj f (a i) → G.Adj f (a j) → False) → Refl G a F := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
  intro F hcard hF haF hcatch h2
  have hmin : ∀ F' : Finset V, F' ⊆ F → F' ≠ F → AC Gᶜ F' →
      (∀ i, ∃ f ∈ F', G.Adj (a i) f) → Refl G a F := by
    intro F' hsub hne hF' hc'
    have hlt : F'.card < n := hcard ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
    obtain ⟨b, hb1, hb2, hb3⟩ := IH _ hlt F' rfl hF' (fun i h => haF i (hsub h)) hc'
      (fun f hf => h2 f (hsub hf))
    exact ⟨b, fun i => hsub (hb1 i), hb2, hb3⟩
  have hFr : ∀ u ∈ F, ∀ v ∈ F, (Hgraph G F).Reachable u v := (AC_compl_iff.mp hF).2
  have hne_a : ∀ f ∈ F, ∀ i, f ≠ a i := fun f hf i h => haF i (h ▸ hf)
  have h2c : 2 ≤ F.card := by
    by_contra hlt
    obtain ⟨f0, hf0, hf0a⟩ := hcatch 0
    obtain ⟨f1, hf1, hf1a⟩ := hcatch 1
    have : f0 = f1 := Finset.card_le_one.mp (by omega) f0 hf0 f1 hf1
    subst this
    exact h2 f0 hf0 0 1 (by decide) hf0a.symm hf1a.symm
  obtain ⟨c1, hc1, c2, hc2, hc12, hac1, hac2⟩ := AC.two_noncut _ F rfl hF h2c
  have uniq : ∀ c ∈ F, ((∀ i, ∃ f ∈ F.erase c, G.Adj (a i) f) ∨
      ∃ i, ∀ f ∈ F, (G.Adj (a i) f ↔ f = c)) := by
    intro c hc
    by_cases h : ∀ i, ∃ f ∈ F.erase c, G.Adj (a i) f
    · exact Or.inl h
    · right
      push Not at h
      obtain ⟨i, hi⟩ := h
      refine ⟨i, fun f hf => ⟨fun hfa => ?_, ?_⟩⟩
      · by_contra hfc; exact hi f (Finset.mem_erase.mpr ⟨hfc, hf⟩) hfa
      · rintro rfl
        obtain ⟨f', hf', hf'a⟩ := hcatch i
        by_cases hfc : f' = f
        · exact hfc ▸ hf'a
        · exact absurd hf'a (hi f' (Finset.mem_erase.mpr ⟨hfc, hf'⟩))
  rcases uniq c1 hc1 with hcat | ⟨i1, hN1⟩
  · exact hmin _ (Finset.erase_subset _ _) (Finset.erase_ssubset hc1).ne hac1 hcat
  rcases uniq c2 hc2 with hcat | ⟨i2, hN2⟩
  · exact hmin _ (Finset.erase_subset _ _) (Finset.erase_ssubset hc2).ne hac2 hcat
  have h12 : i1 ≠ i2 := by
    rintro rfl
    exact hc12 (((hN1 c2 hc2).mp ((hN2 c2 hc2).mpr rfl))).symm
  obtain ⟨i3, h31, h32⟩ := third3 i1 i2 h12
  have cover := cover3 i1 i2 i3 h12 h31 h32
  obtain ⟨ℓ, q, hq, hq0, hql, hqF⟩ := exists_induced_path G F hc1 hc2 (hFr c1 hc1 c2 hc2)
  have hℓ : 1 ≤ ℓ := by
    rcases Nat.eq_zero_or_pos ℓ with h | h
    · subst h; exact absurd (hq0.symm.trans hql) hc12
    · exact h
  have hq1 : ∀ t, t ≤ ℓ → (G.Adj (a i1) (q t) ↔ t = 0) := by
    intro t ht
    rw [hN1 _ (hqF t ht), ← hq0]
    exact ⟨fun h => hq.inj _ _ ht (Nat.zero_le _) h, fun h => h ▸ rfl⟩
  have hq2 : ∀ t, t ≤ ℓ → (G.Adj (a i2) (q t) ↔ t = ℓ) := by
    intro t ht
    rw [hN2 _ (hqF t ht), ← hql]
    exact ⟨fun h => hq.inj _ _ ht le_rfl h, fun h => h ▸ rfl⟩
  have hqa : ∀ t, t ≤ ℓ → ∀ i, q t ≠ a i := fun t ht i => hne_a _ (hqF t ht) i
  have h30 : ¬ G.Adj (a i3) (q 0) := fun h =>
    h2 (q 0) (hqF 0 (Nat.zero_le _)) i1 i3 h31.symm ((hq1 0 (Nat.zero_le _)).mpr rfl).symm h.symm
  have h3l : ¬ G.Adj (a i3) (q ℓ) := fun h =>
    h2 (q ℓ) (hqF ℓ le_rfl) i2 i3 h32.symm ((hq2 ℓ le_rfl).mpr rfl).symm h.symm
  have hP3 : ∀ t, t ≤ ℓ → ¬ G.Adj (a i3) (q t) :=
    claimA hB hOW (ha i1 i2 h12) (ha i1 i3 h31.symm) (ha i2 i3 h32.symm) hq hℓ hq1 hq2
      (fun t ht => ⟨hqa t ht i1, hqa t ht i2, hqa t ht i3⟩) h30 h3l
  obtain ⟨f3, hf3, hf3a⟩ := hcatch i3
  obtain ⟨ℓr, r, hr, hr0, hrl, hrF⟩ := exists_induced_path G F hc1 hf3 (hFr c1 hc1 f3 hf3)
  obtain ⟨b0, -, hb0l, hb0a, hb0m⟩ := exists_min (P := fun s => G.Adj (a i3) (r s)) (i := 0)
    (j := ℓr) ⟨ℓr, Nat.zero_le _, le_rfl, by simpa [hrl] using hf3a⟩
  obtain ⟨u0, -, hu0b, ⟨tu, htu, htu'⟩, hu0m⟩ :=
    exists_max (P := fun s => ∃ t, t ≤ ℓ ∧ q t = r s) (i := 0) (j := b0)
      ⟨0, le_rfl, Nat.zero_le _, 0, Nat.zero_le _, by rw [hq0, hr0]⟩
  have hu0b' : u0 < b0 := by
    rcases Nat.lt_or_ge u0 b0 with h | h
    · exact h
    · exfalso
      have : u0 = b0 := by omega
      subst this
      exact hP3 tu htu (htu' ▸ hb0a)
  obtain ⟨m0, hm0a, hm0b, ⟨tx, htx, htxa⟩, hm0m⟩ :=
    exists_max (P := fun s => ∃ t, t ≤ ℓ ∧ G.Adj (r s) (q t)) (i := u0 + 1) (j := b0)
      ⟨u0 + 1, le_rfl, by omega, tu, htu, by
        rw [htu', hr.adj _ _ (by omega) (by omega)]; omega⟩
  have notP : ∀ s, u0 < s → s ≤ b0 → ∀ t, t ≤ ℓ → r s ≠ q t :=
    fun s h1 h2 t ht h => hu0m s h1 h2 ⟨t, ht, h.symm⟩
  have noN : ∀ s, m0 < s → s ≤ b0 → ∀ t, t ≤ ℓ → ¬ G.Adj (r s) (q t) :=
    fun s h1 h2 t ht h => hm0m s h1 h2 ⟨t, ht, h⟩
  have rA1 : ∀ s, u0 < s → s ≤ b0 → ¬ G.Adj (a i1) (r s) := fun s h1 h2 h =>
    notP s h1 h2 0 (Nat.zero_le _) (((hN1 _ (hrF s (by omega))).mp h).trans hq0.symm)
  have rA2 : ∀ s, u0 < s → s ≤ b0 → ¬ G.Adj (a i2) (r s) := fun s h1 h2 h =>
    notP s h1 h2 ℓ le_rfl (((hN2 _ (hrF s (by omega))).mp h).trans hql.symm)
  have rA3 : ∀ s, s < b0 → ¬ G.Adj (a i3) (r s) := fun s hs => hb0m s (Nat.zero_le _) hs
  have hra : ∀ s, s ≤ ℓr → ∀ i, r s ≠ a i := fun s hs i => hne_a _ (hrF s hs) i
  obtain ⟨j1, -, hj1l, hj1a, hj1m⟩ := exists_min (P := fun t => G.Adj (r m0) (q t)) (i := 0)
    (j := ℓ) ⟨tx, Nat.zero_le _, htx, htxa⟩
  obtain ⟨j2, -, hj2l, hj2a, hj2m⟩ := exists_max (P := fun t => G.Adj (r m0) (q t)) (i := 0)
    (j := ℓ) ⟨tx, Nat.zero_le _, htx, htxa⟩
  have hj12 : j1 ≤ j2 := by
    by_contra h; exact hj1m j2 (Nat.zero_le _) (by omega) hj2a
  have hx : ∀ t, t ≤ ℓ → G.Adj (r m0) (q t) → j1 ≤ t ∧ t ≤ j2 := by
    intro t ht h
    constructor
    · by_contra h'; exact hj1m t (Nat.zero_le _) (by omega) h
    · by_contra h'; exact hj2m t (by omega) ht h
  have hP0full : IP G (cons (a i1) q) (ℓ + 1) :=
    hq.cons' (a i1) (fun t ht h => hqa t ht i1 h.symm) hq1
  have hP1full : IP G (cons (a i2) (fun t => q (ℓ - t))) (ℓ + 1) :=
    (hq.revsub (j := ℓ) le_rfl).cons' (a i2) (fun t ht h => hqa (ℓ - t) (by omega) i2 h.symm)
      (fun t ht => by
        show G.Adj (a i2) (q (ℓ - t)) ↔ t = 0
        rw [hq2 _ (by omega)]; omega)
  have hP2full : IP G (cons (a i3) (fun t => r (b0 - t))) (b0 + 1) :=
    (hr.revsub (j := b0) hb0l).cons' (a i3) (fun t ht h => hra (b0 - t) (by omega) i3 h.symm)
      (fun t ht => by
        show G.Adj (a i3) (r (b0 - t)) ↔ t = 0
        constructor
        · intro h; by_contra h'; exact rA3 (b0 - t) (by omega) h
        · rintro rfl; simpa using hb0a)
  rcases (by omega : j1 + 2 ≤ j2 ∨ j2 = j1 + 1 ∨ j2 = j1) with hc | hc | hc
  · 
    have hw : q (j1 + 1) ∈ F := hqF _ (by omega)
    have memT : ∀ v ∈ F, v ≠ q (j1 + 1) → v ∈ F.erase (q (j1 + 1)) :=
      fun v hv hne => Finset.mem_erase.mpr ⟨hne, hv⟩
    have hqw : ∀ t, t ≤ ℓ → t ≠ j1 + 1 → q t ≠ q (j1 + 1) := fun t ht hne h =>
      hne (hq.inj _ _ ht (by omega) h)
    have hrw : ∀ s, u0 < s → s ≤ b0 → r s ≠ q (j1 + 1) := fun s h1 h2 =>
      notP s h1 h2 (j1 + 1) (by omega)
    obtain ⟨K, hKs, hKac, hKr⟩ := comp_exists G (F.erase (q (j1 + 1))) (u := q 0)
      (memT _ (hqF 0 (Nat.zero_le _)) (hqw 0 (Nat.zero_le _) (by omega)))
    have r1 : (Hgraph G (F.erase (q (j1 + 1)))).Reachable (q 0) (q j1) :=
      reach_seg' hq _ (Nat.zero_le _) (by omega)
        (fun t _ ht => memT _ (hqF t (by omega)) (hqw t (by omega) (by omega)))
    have hxT : r m0 ∈ F.erase (q (j1 + 1)) :=
      memT _ (hrF m0 (by omega)) (hrw m0 (by omega) hm0b)
    have r2 : (Hgraph G (F.erase (q (j1 + 1)))).Reachable (q 0) (r m0) :=
      r1.trans (SimpleGraph.Adj.reachable ⟨hj1a.symm,
        memT _ (hqF j1 (by omega)) (hqw j1 (by omega) (by omega)), hxT⟩)
    have r3 : (Hgraph G (F.erase (q (j1 + 1)))).Reachable (q 0) (q ℓ) :=
      (r2.trans (SimpleGraph.Adj.reachable ⟨hj2a, hxT,
        memT _ (hqF j2 hj2l) (hqw j2 hj2l (by omega))⟩)).trans
        (reach_seg' hq _ hj2l le_rfl
          (fun t ht _ => memT _ (hqF t (by omega)) (hqw t (by omega) (by omega))))
    have r4 : (Hgraph G (F.erase (q (j1 + 1)))).Reachable (q 0) (r b0) :=
      r2.trans (reach_seg' hr _ hm0b hb0l
        (fun s h1 h2 => memT _ (hrF s (by omega)) (hrw s (by omega) h2)))
    have hcatK : ∀ i, ∃ f ∈ K, G.Adj (a i) f := by
      intro i
      rcases cover i with h | h | h <;> rw [h]
      · exact ⟨q 0, hKr _ (memT _ (hqF 0 (Nat.zero_le _)) (hqw 0 (Nat.zero_le _) (by omega)))
          (SimpleGraph.Reachable.refl _), (hq1 0 (Nat.zero_le _)).mpr rfl⟩
      · exact ⟨q ℓ, hKr _ (memT _ (hqF ℓ le_rfl) (hqw ℓ le_rfl (by omega))) r3,
          (hq2 ℓ le_rfl).mpr rfl⟩
      · exact ⟨r b0, hKr _ (memT _ (hrF b0 hb0l) (hrw b0 hu0b' le_rfl)) r4, hb0a⟩
    refine hmin K (hKs.trans (Finset.erase_subset _ _)) (fun h => ?_) hKac hcatK
    have := hKs (h ▸ hw)
    exact Finset.notMem_erase _ _ this
  · 
    obtain ⟨k0e, k1e, k2e⟩ := prism3 hLP (p0 := cons (a i1) q) (k0 := j1 + 1)
      (p1 := cons (a i2) (fun t => q (ℓ - t))) (k1 := ℓ - j1)
      (p2 := cons (a i3) (fun t => r (b0 - t))) (k2 := b0 - m0 + 1)
      (hP0full.mono_len (by omega)) (hP1full.mono_len (by omega)) (hP2full.mono_len (by omega))
      (by omega) (by omega) (by omega)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact (ha i1 i2 h12).ne
        · exact fun h => hqa _ (by omega) i1 h.symm
        · exact hqa _ (by omega) i2
        · exact fun h => by have := hq.inj _ _ (by omega) (by omega) h; omega)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact (ha i1 i3 h31.symm).ne
        · exact fun h => hra _ (by omega) i1 h.symm
        · exact hqa _ (by omega) i3
        · exact fun h => notP (b0 - t) (by omega) (by omega) s (by omega) h.symm)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact (ha i2 i3 h32.symm).ne
        · exact fun h => hra _ (by omega) i2 h.symm
        · exact hqa _ (by omega) i3
        · exact fun h => notP (b0 - t) (by omega) (by omega) (ℓ - s) (by omega) h.symm)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · simp [ha i1 i2 h12]
        · rw [hq1 _ (by omega)]; omega
        · rw [SimpleGraph.adj_comm, hq2 _ (by omega)]; omega
        · rw [hq.adj _ _ (by omega) (by omega)]; omega)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · simp [ha i1 i3 h31.symm]
        · simp only [rA1 (b0 - t) (by omega) (by omega), false_iff]; omega
        · rw [SimpleGraph.adj_comm]; simp only [hP3 s (by omega), false_iff]; omega
        · by_cases hbt : b0 - t = m0
          · rw [hbt, SimpleGraph.adj_comm]
            constructor
            · intro h; have := hx s (by omega) h; omega
            · intro h; have : s = j1 := by omega
              rw [this]; exact hj1a
          · rw [SimpleGraph.adj_comm]; simp only [noN (b0 - t) (by omega) (by omega) s (by omega),
              false_iff]
            omega)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · simp [ha i2 i3 h32.symm]
        · simp only [rA2 (b0 - t) (by omega) (by omega), false_iff]; omega
        · rw [SimpleGraph.adj_comm]; simp only [hP3 (ℓ - s) (by omega), false_iff]; omega
        · by_cases hbt : b0 - t = m0
          · rw [hbt, SimpleGraph.adj_comm]
            constructor
            · intro h; have := hx (ℓ - s) (by omega) h; omega
            · intro h; have : ℓ - s = j2 := by omega
              rw [this]; exact hj2a
          · rw [SimpleGraph.adj_comm]; simp only [noN (b0 - t) (by omega) (by omega) (ℓ - s) (by omega),
              false_iff]
            omega)
    have hj10 : j1 = 0 := by omega
    have hl1 : ℓ = 1 := by omega
    have hbm : b0 = m0 := by omega
    subst hj10 hl1 hbm
    let b : Fin 3 → V := fun i => if i = i1 then q 0 else if i = i2 then q 1 else r b0
    have hb1 : b i1 = q 0 := by simp [b]
    have hb2 : b i2 = q 1 := by simp [b, h12.symm]
    have hb3 : b i3 = r b0 := by simp [b, h31, h32]
    have A11 : G.Adj (a i1) (q 0) := (hq1 0 (by omega)).mpr rfl
    have A12 : ¬ G.Adj (a i1) (q 1) := fun h => by have := (hq1 1 le_rfl).mp h; omega
    have A13 : ¬ G.Adj (a i1) (r b0) := rA1 b0 hu0b' le_rfl
    have A21 : ¬ G.Adj (a i2) (q 0) := fun h => by have := (hq2 0 (by omega)).mp h; omega
    have A22 : G.Adj (a i2) (q 1) := (hq2 1 le_rfl).mpr rfl
    have A23 : ¬ G.Adj (a i2) (r b0) := rA2 b0 hu0b' le_rfl
    have A31 : ¬ G.Adj (a i3) (q 0) := hP3 0 (by omega)
    have A32 : ¬ G.Adj (a i3) (q 1) := hP3 1 le_rfl
    have B12 : G.Adj (q 0) (q 1) := by rw [hq.adj 0 1 (by omega) le_rfl]; omega
    have B13 : G.Adj (q 0) (r b0) := hj1a.symm
    have B23 : G.Adj (q 1) (r b0) := by rw [hc] at hj2a; exact hj2a.symm
    refine ⟨b, fun i => ?_, fun i j hij => ?_, fun i j => ?_⟩
    · rcases cover i with h | h | h <;> rw [h]
      · rw [hb1]; exact hqF 0 (by omega)
      · rw [hb2]; exact hqF 1 le_rfl
      · rw [hb3]; exact hrF b0 hb0l
    · rcases cover i with h | h | h <;> rcases cover j with h' | h' | h' <;> rw [h, h'] at hij ⊢ <;>
        simp only [hb1, hb2, hb3] <;>
        (first | exact absurd rfl hij | exact B12 | exact B12.symm | exact B13 | exact B13.symm | exact B23 | exact B23.symm)
    · rcases cover i with h | h | h <;> rcases cover j with h' | h' | h' <;> rw [h, h'] <;>
        simp only [hb1, hb2, hb3] <;>
        simp [A11, A12, A13, A21, A22, A23, A31, A32, hb0a, h12, h12.symm, h31, h31.symm, h32,
          h32.symm]
  · 
    exfalso
    have L := link3 hB (q j1) (p0 := cons (a i1) q) (k0 := j1)
      (p1 := cons (a i2) (fun t => q (ℓ - t))) (k1 := ℓ - j1)
      (p2 := cons (a i3) (fun t => r (b0 - t))) (k2 := b0 - m0 + 1)
      (hP0full.mono_len (by omega)) (hP1full.mono_len (by omega)) (hP2full.mono_len (by omega))
      (by
        intro t ht
        rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact hqa _ (by omega) i1
        · exact fun h => by have := hq.inj _ _ (by omega) (by omega) h; omega)
      (by
        intro t ht
        rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact hqa _ (by omega) i2
        · exact fun h => by have := hq.inj _ _ (by omega) (by omega) h; omega)
      (by
        intro t ht
        rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact hqa _ (by omega) i3
        · exact fun h => notP (b0 - t) (by omega) (by omega) j1 (by omega) h.symm)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact (ha i1 i2 h12).ne
        · exact fun h => hqa _ (by omega) i1 h.symm
        · exact hqa _ (by omega) i2
        · exact fun h => by have := hq.inj _ _ (by omega) (by omega) h; omega)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact (ha i1 i3 h31.symm).ne
        · exact fun h => hra _ (by omega) i1 h.symm
        · exact hqa _ (by omega) i3
        · exact fun h => notP (b0 - t) (by omega) (by omega) s (by omega) h.symm)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · exact (ha i2 i3 h32.symm).ne
        · exact fun h => hra _ (by omega) i2 h.symm
        · exact hqa _ (by omega) i3
        · exact fun h => notP (b0 - t) (by omega) (by omega) (ℓ - s) (by omega) h.symm)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · simp [ha i1 i2 h12]
        · rw [hq1 _ (by omega)]; omega
        · rw [SimpleGraph.adj_comm, hq2 _ (by omega)]; omega
        · rw [hq.adj _ _ (by omega) (by omega)]; omega)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · simp [ha i1 i3 h31.symm]
        · simp only [rA1 (b0 - t) (by omega) (by omega), false_iff]; omega
        · rw [SimpleGraph.adj_comm]; simp only [hP3 s (by omega), false_iff]; omega
        · by_cases hbt : b0 - t = m0
          · rw [hbt, SimpleGraph.adj_comm]
            simp only [Nat.add_one_ne_zero, false_and, iff_false]
            intro h; have := hx s (by omega) h; omega
          · rw [SimpleGraph.adj_comm]; simp only [noN (b0 - t) (by omega) (by omega) s (by omega),
              false_iff]
            omega)
      (by
        intro s t hs ht
        rcases s with _ | s <;> rcases t with _ | t <;> simp only [cons_zero, cons_succ]
        · simp [ha i2 i3 h32.symm]
        · simp only [rA2 (b0 - t) (by omega) (by omega), false_iff]; omega
        · rw [SimpleGraph.adj_comm]; simp only [hP3 (ℓ - s) (by omega), false_iff]; omega
        · by_cases hbt : b0 - t = m0
          · rw [hbt, SimpleGraph.adj_comm]
            simp only [Nat.add_one_ne_zero, false_and, iff_false]
            intro h; have := hx (ℓ - s) (by omega) h; omega
          · rw [SimpleGraph.adj_comm]; simp only [noN (b0 - t) (by omega) (by omega) (ℓ - s) (by omega),
              false_iff]
            omega)
      (by
        rcases Nat.eq_zero_or_pos j1 with h | h
        · refine ⟨0, by omega, ?_⟩
          simp only [cons_zero]
          rw [h, SimpleGraph.adj_comm, hq1 0 (by omega)]
        · refine ⟨j1, le_rfl, ?_⟩
          rw [show j1 = (j1 - 1) + 1 by omega, cons_succ, hq.adj _ _ (by omega) (by omega)]
          omega)
      (by
        rcases Nat.lt_or_ge j1 ℓ with h | h
        · refine ⟨ℓ - j1, le_rfl, ?_⟩
          rw [show ℓ - j1 = (ℓ - j1 - 1) + 1 by omega, cons_succ]
          show G.Adj (q j1) (q (ℓ - (ℓ - j1 - 1)))
          rw [hq.adj _ _ (by omega) (by omega)]
          omega
        · refine ⟨0, by omega, ?_⟩
          simp only [cons_zero]
          rw [SimpleGraph.adj_comm, hq2 _ (by omega)]
          omega)
      (by
        refine ⟨b0 - m0 + 1, le_rfl, ?_⟩
        rw [cons_succ]
        show G.Adj (q j1) (r (b0 - (b0 - m0)))
        rw [show b0 - (b0 - m0) = m0 by omega]
        exact hj1a.symm)
    simp only [cons_zero] at L
    have hqj : q j1 ∈ F := hqF j1 (by omega)
    rcases L with ⟨h1, h2'⟩ | ⟨h1, h2'⟩ | ⟨h1, h2'⟩
    · exact h2 _ hqj i1 i2 h12 h1 h2'
    · exact h2 _ hqj i1 i3 h31.symm h1 h2'
    · exact h2 _ hqj i2 i3 h32.symm h1 h2'
end SPGT.S17
set_option autoImplicit false
open StrongPerfectGraph.Main SPGT SPGT.RR SPGT.S17
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : F7 G) (a : Fin 3 → V) (ha : ∀ i j, i ≠ j → G.Adj (a i) (a j)) (F : Set V)
    (hFc : IsConnectedSet G F) (hFa : ∀ i, a i ∉ F) (hcatch : ∀ i, ∃ f ∈ F, G.Adj (a i) f) :
    (∃ b : Fin 3 → V, (∀ i, b i ∈ F) ∧ (∀ i j, i ≠ j → G.Adj (b i) (b j)) ∧
        ∀ i j, (G.Adj (a i) (b j) ↔ i = j)) ∨
      ∃ f ∈ F, ∃ i j, i ≠ j ∧ G.Adj f (a i) ∧ G.Adj f (a j) := by
  classical
  by_cases hex : ∃ f ∈ F, ∃ i j, i ≠ j ∧ G.Adj f (a i) ∧ G.Adj f (a j)
  · exact Or.inr hex
  left
  let Fs : Finset V := Finset.univ.filter (· ∈ F)
  have hmem : ∀ v, v ∈ Fs ↔ v ∈ F := by simp [Fs]
  have hAC : AC Gᶜ Fs := by
    rw [AC_compl_iff]
    obtain ⟨f0, hf0, -⟩ := hcatch 0
    refine ⟨⟨f0, (hmem f0).mpr hf0⟩, fun u hu v hv => ?_⟩
    have hr := hFc u ((hmem u).mp hu) v ((hmem v).mp hv)
    let f : G.induce F →g Hgraph G Fs :=
      ⟨fun x => x.1, fun {x y} hxy => ⟨hxy, (hmem _).mpr x.2, (hmem _).mpr y.2⟩⟩
    exact hr.map f
  obtain ⟨b, hb1, hb2, hb3⟩ := core hG.1.1.1.1 hG.1.1.2.1 hG.2.1 a ha _ Fs rfl hAC
    (fun i h => hFa i ((hmem _).mp h))
    (fun i => by obtain ⟨f, hf, hfa⟩ := hcatch i; exact ⟨f, (hmem f).mpr hf, hfa⟩)
    (fun f hf i j hij h1 h2 => hex ⟨f, (hmem f).mp hf, i, j, hij, h1, h2⟩)
  exact ⟨b, fun i => (hmem _).mp (hb1 i), hb2, hb3⟩
