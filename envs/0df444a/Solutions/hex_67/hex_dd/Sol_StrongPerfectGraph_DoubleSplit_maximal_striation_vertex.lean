-- Prove2me | solution 1 for StrongPerfectGraph.DoubleSplit.maximal_striation_vertex
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:11:29.389286+00:00
-- url     : https://prove2.me/submissions/11598f3a-81a8-4640-b3e1-411748b6ad2f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_a9.hex_c6.Thm_StrongPerfectGraph_DoubleSplit_knot_attachments
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
theorem S9C_ipr {V : Type*} {G : SimpleGraph V} {P : List V} (h : IsInducedPath G P) :
    IsInducedPath G P.reverse := by
  obtain ⟨hne, hnd, hadj⟩ := h
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2; have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hadj ⟨P.length - 1 - i, by omega⟩ ⟨P.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]; omega
theorem S9C_getD_mem {V : Type*} (P : List V) (d : V) (t : ℕ) (ht : t < P.length) :
    P.getD t d ∈ P := by
  rw [SPGT.RR.getD_eq_getElem' d ht]; exact List.getElem_mem _
theorem S9C_mem_getD {V : Type*} (P : List V) (d v : V) (hv : v ∈ P) :
    ∃ t, t < P.length ∧ P.getD t d = v := by
  obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
  exact ⟨t, ht, SPGT.RR.getD_eq_getElem' d ht⟩
theorem S9C_head_getD {V : Type*} (P : List V) (d v : V) (h : P.head? = some v) :
    P.getD 0 d = v := SPGT.RR.getD_of_getElem? (by rwa [← List.head?_eq_getElem?])
theorem S9C_last_getD {V : Type*} (P : List V) (d v : V) (h : P.getLast? = some v) :
    P.getD (P.length - 1) d = v := SPGT.RR.getD_of_getElem? (by rw [← List.getLast?_eq_getElem?]; exact h)
theorem S9C_getD_head_iff {V : Type*} (P : List V) (hnd : P.Nodup) (d : V) (t : ℕ) (ht : t < P.length) :
    P.head? = some (P.getD t d) ↔ t = 0 := by
  rw [SPGT.RR.getD_eq_getElem' d ht, List.head?_eq_getElem?]
  constructor
  · intro h
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact ((hnd.getElem_inj_iff).mp (Option.some.inj h)).symm
  · rintro rfl; rw [List.getElem?_eq_getElem (by omega)]
theorem S9C_getD_last_iff {V : Type*} (P : List V) (hnd : P.Nodup) (d : V) (t : ℕ) (ht : t < P.length) :
    P.getLast? = some (P.getD t d) ↔ t = P.length - 1 := by
  rw [SPGT.RR.getD_eq_getElem' d ht, List.getLast?_eq_getElem?]
  constructor
  · intro h
    rw [List.getElem?_eq_getElem (by omega)] at h
    exact ((hnd.getElem_inj_iff).mp (Option.some.inj h)).symm
  · rintro rfl; rw [List.getElem?_eq_getElem (by omega)]
theorem S9C_hole3 {V : Type*} {H : SimpleGraph V} (hB : ∀ c : List V, IsHole H c → Even c.length)
    (P : List V) (hP : IsInducedPath H P) (u w z : V) (hu : u ∉ P) (hw : w ∉ P) (hz : z ∉ P)
    (huw : u ≠ w) (huz : u ≠ z) (hwz : w ≠ z)
    (hu1 : ∀ v ∈ P, (H.Adj u v ↔ P.head? = some v)) (hw1 : ∀ v ∈ P, (H.Adj w v ↔ P.getLast? = some v))
    (hz1 : ∀ v ∈ P, ¬ H.Adj z v) (hzu : H.Adj z u) (hzw : H.Adj z w) (hnuw : ¬ H.Adj u w) :
    Even (P.length + 3) := by
  have hpos : 0 < P.length := List.length_pos_iff.mpr hP.1
  set k := P.length - 1 with hk
  set p : ℕ → V := fun t => P.getD t u with hpdef
  have hIP : SPGT.RR.IP H p k := SPGT.RR.IP_of_isInducedPath hP u
  have pmem : ∀ t, t ≤ k → p t ∈ P := fun t ht => S9C_getD_mem P u t (by omega)
  have h1 := SPGT.RR.IP.append (SPGT.RR.IP.single H u) hIP
    (fun i j _ hj h => hu (h ▸ pmem j hj))
    (fun i j hi hj => by
      have hi0 : i = 0 := by omega
      subst hi0
      rw [hu1 _ (pmem j hj), S9C_getD_head_iff P hP.2.1 u j (by omega)]
      omega)
  set q := SPGT.RR.app (fun _ => u) 0 p with hq
  have qval : ∀ t, 1 ≤ t → t ≤ k + 1 → q t = p (t - 1) := fun t h1 _ => by
    rw [hq, SPGT.RR.app_gt (by omega)]; congr 1
  have q0 : q 0 = u := by rw [hq, SPGT.RR.app_le (le_refl 0)]
  have h2 := SPGT.RR.IP.append (k := 0 + k + 1) (l := 0) h1 (SPGT.RR.IP.single H w)
    (fun i j hi _ h => by
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · exact huw (q0 ▸ h)
      · rw [qval i hi0 (by omega)] at h; exact hw (h ▸ pmem (i - 1) (by omega)))
    (fun i j hi hj => by
      have hj0 : j = 0 := by omega
      subst hj0
      rcases Nat.eq_zero_or_pos i with rfl | hi0
      · rw [q0]; simp only [hnuw, false_iff]; omega
      · rw [qval i hi0 (by omega), H.adj_comm, hw1 _ (pmem _ (by omega)),
          S9C_getD_last_iff P hP.2.1 u _ (by omega)]
        omega)
  set r := SPGT.RR.app q (0 + k + 1) (fun _ => w) with hr
  have rlow : ∀ t, t ≤ k + 1 → r t = q t := fun t ht => by rw [hr, SPGT.RR.app_le (by omega)]
  have rtop : r (k + 2) = w := by rw [hr, SPGT.RR.app_gt (by omega)]
  have hev := SPGT.RR.apex_even (H := H) (fun L hL => hB L hL) h2 (by omega) z
    (fun t ht h => by
      rcases Nat.lt_or_ge t (k + 2) with h' | h'
      · rw [rlow t (by omega)] at h
        rcases Nat.eq_zero_or_pos t with rfl | ht0
        · exact huz (q0 ▸ h).symm
        · rw [qval t ht0 (by omega)] at h; exact hz (h ▸ pmem (t - 1) (by omega))
      · have : t = 0 + k + 1 + 0 + 1 := by omega
        rw [this, show 0 + k + 1 + 0 + 1 = k + 2 by omega, rtop] at h
        exact hwz h.symm)
    (by rw [rlow 0 (by omega), q0]; exact hzu)
    (by rw [show 0 + k + 1 + 0 + 1 = k + 2 by omega, rtop]; exact hzw)
    (fun t ht0 htl => by
      rw [rlow t (by omega), qval t ht0 (by omega)]
      exact hz1 _ (pmem _ (by omega)))
  have : 0 + k + 1 + 0 + 1 = P.length + 1 := by omega
  rw [this] at hev
  rcases hev with ⟨r', hr'⟩
  exact ⟨r' + 1, by omega⟩
theorem S9C_len2 {V : Type*} {p : List V} {a b : V} (ha : p.head? = some a) (hb : p.getLast? = some b)
    (hab : a ≠ b) : 2 ≤ p.length := by
  match p, ha, hb with
  | [x], ha, hb => simp at ha hb; exact absurd (ha ▸ hb) hab
  | _ :: _ :: _, _, _ => simp
theorem S9C_rung_ends {V : Type*} {H : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung H A C B p) : ∃ a b, p.head? = some a ∧ p.getLast? = some b ∧ a ∈ A ∧ b ∈ B ∧
      (∀ v ∈ p, v ∈ A ↔ v = a) ∧ (∀ v ∈ p, v ∈ B ↔ v = b) ∧ ∀ v ∈ p, v ≠ a → v ≠ b → v ∈ C := by
  obtain ⟨_, a, b, ha, hb, hA, hB, hC⟩ := h
  have haP : a ∈ p := List.mem_of_mem_head? ha
  have hbP : b ∈ p := List.mem_of_getLast? hb
  exact ⟨a, b, ha, hb, (hA a haP).mpr rfl, (hB b hbP).mpr rfl, hA, hB, hC⟩
theorem S9C_rung_mem {V : Type*} {H : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung H A C B p) (v : V) (hv : v ∈ p) : v ∈ A ∪ C ∪ B := by
  obtain ⟨a, b, -, -, ha, hb, hA, hB, hC⟩ := S9C_rung_ends h
  by_cases h1 : v = a
  · subst h1; exact Or.inl (Or.inl ha)
  by_cases h2 : v = b
  · subst h2; exact Or.inr hb
  exact Or.inl (Or.inr (hC v hv h1 h2))
theorem S9C_rung_len {V : Type*} {H : SimpleGraph V} {A C B : Set V} {p : List V}
    (hAB : Disjoint A B) (h : IsRung H A C B p) : 2 ≤ p.length := by
  obtain ⟨a, b, ha, hb, haA, hbB, -⟩ := S9C_rung_ends h
  exact S9C_len2 ha hb (fun e => Set.disjoint_left.mp hAB haA (e ▸ hbB))
theorem S9C_rung_rev {V : Type*} {H : SimpleGraph V} {A C B : Set V} {p : List V}
    (h : IsRung H A C B p) : IsRung H B C A p.reverse := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨S9C_ipr hp, b, a, by rw [List.head?_reverse]; exact hb,
    by rw [List.getLast?_reverse]; exact ha, fun v hv => hB v (List.mem_reverse.mp hv),
    fun v hv => hA v (List.mem_reverse.mp hv), fun v hv h1 h2 => hC v (List.mem_reverse.mp hv) h2 h1⟩
theorem S9C_pat_rev {V : Type*} {G : SimpleGraph V} {p q : List V} (h : KnotPattern G p q) :
    KnotPattern G p.reverse q.reverse := by
  intro a b x y ha hb hx hy
  rw [List.head?_reverse] at ha hx
  rw [List.getLast?_reverse] at hb hy
  obtain ⟨h1, h2⟩ := h b a y x hb ha hy hx
  refine ⟨fun u hu => ?_, fun w hw => ?_⟩
  · have := h1 u (List.mem_reverse.mp hu); exact ⟨this.2, this.1⟩
  · have := h2 w (List.mem_reverse.mp hw); exact ⟨this.2, this.1⟩
theorem S9C_pat_rev' {V : Type*} {G : SimpleGraph V} {p q : List V} (h : KnotPattern G p.reverse q.reverse) :
    KnotPattern G p q := by
  have := S9C_pat_rev h; simpa using this
theorem S9C_pat {V : Type*} {G : SimpleGraph V} {A C B X Z Y : Set V} {p q : List V}
    (hpar : IsParallel G A C B X Z Y) (hp : IsRung G A C B p) (hq : IsRung Gᶜ X Z Y q)
    (hAB : Disjoint A B) (hXY : Disjoint X Y) : KnotPattern G p q := by
  obtain ⟨a, b, ha, hb, haA, hbB, hA, hB, hC⟩ := S9C_rung_ends hp
  obtain ⟨x, y, hx, hy, hxX, hyY, hX, hY, hZ⟩ := S9C_rung_ends hq
  obtain ⟨c1, c2, c3, c4⟩ := hpar
  intro a' b' x' y' ha' hb' hx' hy'
  rw [ha] at ha'; rw [hb] at hb'; rw [hx] at hx'; rw [hy] at hy'
  cases ha'; cases hb'; cases hx'; cases hy'
  have hab : a ≠ b := fun e => Set.disjoint_left.mp hAB haA (e ▸ hbB)
  have hxy : x ≠ y := fun e => Set.disjoint_left.mp hXY hxX (e ▸ hyY)
  refine ⟨fun u hu => ⟨⟨fun hadj => ?_, fun e => e ▸ c1 a haA x (Or.inl hxX)⟩,
    ⟨fun hadj => ?_, fun e => e ▸ c2 b hbB y (Or.inl hyY)⟩⟩, fun w hw => ⟨⟨fun hn => ?_, ?_⟩, ⟨fun hn => ?_, ?_⟩⟩⟩
  · by_contra hne
    by_cases hub : u = b
    · exact c3 x hxX u (Or.inl (hub ▸ hbB)) hadj.symm
    · exact c3 x hxX u (Or.inr (hC u hu hne hub)) hadj.symm
  · by_contra hne
    by_cases hua : u = a
    · exact c4 y hyY u (Or.inl (hua ▸ haA)) hadj.symm
    · exact c4 y hyY u (Or.inr (hC u hu hua hne)) hadj.symm
  · by_contra hne
    by_cases hwx : w = x
    · exact hn (c1 a haA w (Or.inl (hwx ▸ hxX)))
    · exact hn (c1 a haA w (Or.inr (hZ w hw hwx hne)))
  · rintro rfl hadj; exact c4 w hyY a (Or.inl haA) hadj.symm
  · by_contra hne
    by_cases hwy : w = y
    · exact hn (c2 b hbB w (Or.inl (hwy ▸ hyY)))
    · exact hn (c2 b hbB w (Or.inr (hZ w hw hne hwy)))
  · rintro rfl hadj; exact c3 w hxX b (Or.inl hbB) hadj.symm
section
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_strip (hS : IsStriation G L) (i : Fin L.m) : IsStrip G (L.A i) (L.C i) (L.B i) := hS.1 i
theorem S9C_astrip (hS : IsStriation G L) (j : Fin L.n) : IsStrip Gᶜ (L.X j) (L.Z j) (L.Y j) := hS.2.1 j
theorem S9C_par_pat (hS : IsStriation G L) {i : Fin L.m} {j : Fin L.n} {p q : List V}
    (hp : IsRung G (L.A i) (L.C i) (L.B i) p) (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q)
    (h : L.Par G i j) : KnotPattern G p q :=
  S9C_pat h hp hq (S9C_strip hS i).1 (S9C_astrip hS j).1
theorem S9C_copar_pat (hS : IsStriation G L) {i : Fin L.m} {j : Fin L.n} {p q : List V}
    (hp : IsRung G (L.A i) (L.C i) (L.B i) p) (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q)
    (h : L.CoPar G i j) : KnotPattern G p q.reverse :=
  S9C_pat h hp (S9C_rung_rev hq) (S9C_strip hS i).1 (S9C_astrip hS j).1.symm
theorem S9C_excl (hS : IsStriation G L) (i : Fin L.m) (j : Fin L.n) :
    ¬ (L.Par G i j ∧ L.CoPar G i j) := by
  rintro ⟨hp, hc⟩
  obtain ⟨a, ha⟩ := (hS.1 i).2.2.2.1
  obtain ⟨x, hx⟩ := (hS.2.1 j).2.2.2.1
  exact hc.2.2.2 x hx a (Or.inl ha) (hp.1 a ha x (Or.inl hx)).symm
theorem S9C_co_iff (hS : IsStriation G L) (i : Fin L.m) (j : Fin L.n) :
    L.CoPar G i j ↔ ¬ L.Par G i j := by
  have h1 := S9C_excl hS i j
  have h2 := hS.2.2.2.2.2.2.2.2.2.2.2.1 i j
  tauto
theorem S9C_twist_iff (hS : IsStriation G L) (i i' : Fin L.m) (j j' : Fin L.n) :
    L.IsTwist G i i' j j' ↔
      ¬ ((L.Par G i j ↔ L.Par G i' j) ↔ (L.Par G i j' ↔ L.Par G i' j')) := by
  unfold Striation.IsTwist Striation.Agree Striation.Disagree
  rw [S9C_co_iff hS i j, S9C_co_iff hS i' j, S9C_co_iff hS i j', S9C_co_iff hS i' j']
  tauto
theorem S9C_exists_twist_j (hS : IsStriation G L) {i i' : Fin L.m} (hii : i ≠ i') (j : Fin L.n) :
    ∃ j', j' ≠ j ∧ L.IsTwist G i i' j j' := by
  have ax := hS.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨k, k', hkk, ht⟩ : ∃ k k', k ≠ k' ∧ L.IsTwist G i i' k k' := by
    rcases lt_or_gt_of_ne hii with h | h
    · exact ax i i' h
    · obtain ⟨k, k', hkk, ht⟩ := ax i' i h
      refine ⟨k, k', hkk, ?_⟩
      rw [S9C_twist_iff hS] at ht ⊢; tauto
  rw [S9C_twist_iff hS] at ht
  by_cases h1 : k = j
  · subst h1; exact ⟨k', fun e => hkk e.symm, by rw [S9C_twist_iff hS]; exact ht⟩
  by_cases h2 : k' = j
  · subst h2; exact ⟨k, h1, by rw [S9C_twist_iff hS]; tauto⟩
  by_cases h3 : ((L.Par G i j ↔ L.Par G i' j) ↔ (L.Par G i k ↔ L.Par G i' k))
  · exact ⟨k', h2, by rw [S9C_twist_iff hS]; tauto⟩
  · exact ⟨k, h1, by rw [S9C_twist_iff hS]; tauto⟩
theorem S9C_exists_twist_i (hS : IsStriation G L) {j j' : Fin L.n} (hjj : j ≠ j') (i : Fin L.m) :
    ∃ i', i' ≠ i ∧ L.IsTwist G i i' j j' := by
  have ax := hS.2.2.2.2.2.2.2.2.2.2.2.2.2
  obtain ⟨k, k', hkk, ht⟩ : ∃ k k', k ≠ k' ∧ L.IsTwist G k k' j j' := by
    rcases lt_or_gt_of_ne hjj with h | h
    · exact ax j j' h
    · obtain ⟨k, k', hkk, ht⟩ := ax j' j h
      refine ⟨k, k', hkk, ?_⟩
      rw [S9C_twist_iff hS] at ht ⊢; tauto
  rw [S9C_twist_iff hS] at ht
  by_cases h1 : k = i
  · subst h1; exact ⟨k', fun e => hkk e.symm, by rw [S9C_twist_iff hS]; exact ht⟩
  by_cases h2 : k' = i
  · subst h2; exact ⟨k, h1, by rw [S9C_twist_iff hS]; tauto⟩
  by_cases h3 : ((L.Par G i j ↔ L.Par G k j) ↔ (L.Par G i j' ↔ L.Par G k j'))
  · exact ⟨k', h2, by rw [S9C_twist_iff hS]; tauto⟩
  · exact ⟨k, h1, by rw [S9C_twist_iff hS]; tauto⟩
theorem S9C_rung_strip (_hS : IsStriation G L) {i : Fin L.m} {p : List V}
    (hp : IsRung G (L.A i) (L.C i) (L.B i) p) {v : V} (hv : v ∈ p) : v ∈ L.stripVerts i :=
  S9C_rung_mem hp v hv
theorem S9C_rung_astrip (_hS : IsStriation G L) {j : Fin L.n} {q : List V}
    (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q) {v : V} (hv : v ∈ q) : v ∈ L.antistripVerts j :=
  S9C_rung_mem hq v hv
theorem S9C_mkknot {p P₂ Q₁ Q₂ p' q q' : List V}
    (hP2 : P₂ = p' ∨ P₂ = p'.reverse) (hQ1 : Q₁ = q ∨ Q₁ = q.reverse) (hQ2 : Q₂ = q' ∨ Q₂ = q'.reverse)
    (ip : IsInducedPath G p) (ip' : IsInducedPath G p') (iq : IsInducedPath Gᶜ q)
    (iq' : IsInducedPath Gᶜ q')
    (d1 : ∀ v ∈ p, v ∉ p' ∧ v ∉ q ∧ v ∉ q') (d2 : ∀ v ∈ p', v ∉ q ∧ v ∉ q') (d3 : ∀ v ∈ q, v ∉ q')
    (l1 : 2 ≤ p.length) (l2 : 2 ≤ p'.length) (l3 : 2 ≤ q.length) (l4 : 2 ≤ q'.length)
    (e1 : ∀ u ∈ p, ∀ v ∈ p', ¬ G.Adj u v) (e2 : ∀ u ∈ q, ∀ v ∈ q', G.Adj u v)
    (k1 : KnotPattern G p Q₁) (k2 : KnotPattern G p Q₂) (k3 : KnotPattern G P₂ Q₁)
    (k4 : KnotPattern G P₂ Q₂.reverse) : IsKnot G p P₂ Q₁ Q₂ := by
  have m2 : ∀ v, v ∈ P₂ ↔ v ∈ p' := fun v => by rcases hP2 with rfl | rfl <;> simp
  have m3 : ∀ v, v ∈ Q₁ ↔ v ∈ q := fun v => by rcases hQ1 with rfl | rfl <;> simp
  have m4 : ∀ v, v ∈ Q₂ ↔ v ∈ q' := fun v => by rcases hQ2 with rfl | rfl <;> simp
  have n2 : P₂.length = p'.length := by rcases hP2 with rfl | rfl <;> simp
  have n3 : Q₁.length = q.length := by rcases hQ1 with rfl | rfl <;> simp
  have n4 : Q₂.length = q'.length := by rcases hQ2 with rfl | rfl <;> simp
  have i2 : IsInducedPath G P₂ := by rcases hP2 with rfl | rfl; exact ip'; exact S9C_ipr ip'
  have i3 : IsInducedPath Gᶜ Q₁ := by rcases hQ1 with rfl | rfl; exact iq; exact S9C_ipr iq
  have i4 : IsInducedPath Gᶜ Q₂ := by rcases hQ2 with rfl | rfl; exact iq'; exact S9C_ipr iq'
  refine ⟨ip, i2, i3, i4, fun v hv => ?_, fun v hv => ?_, fun v hv => ?_, l1, by omega, by omega,
    by omega, fun u hu v hv => e1 u hu v ((m2 v).mp hv), fun u hu v hv => e2 u ((m3 u).mp hu) v ((m4 v).mp hv),
    k1, k2, k3, k4⟩
  · rw [m2, m3, m4]; exact d1 v hv
  · rw [m2] at hv; rw [m3, m4]; exact d2 v hv
  · rw [m3] at hv; rw [m4]; exact d3 v hv
theorem S9C_knot (hS : IsStriation G L) {i i' : Fin L.m} {j j' : Fin L.n}
    (hii : i ≠ i') (hjj : j ≠ j') (ht : L.IsTwist G i i' j j') {p p' q q' : List V}
    (hp : IsRung G (L.A i) (L.C i) (L.B i) p) (hp' : IsRung G (L.A i') (L.C i') (L.B i') p')
    (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q) (hq' : IsRung Gᶜ (L.X j') (L.Z j') (L.Y j') q') :
    ∃ P₂ Q₁ Q₂, (P₂ = p' ∨ P₂ = p'.reverse) ∧ (Q₁ = q ∨ Q₁ = q.reverse) ∧
      (Q₂ = q' ∨ Q₂ = q'.reverse) ∧ IsKnot G p P₂ Q₁ Q₂ := by
  obtain ⟨_, _, hdS, hdT, hdST, _, _, _, _, hac, hco, _⟩ := id hS
  have d1 : ∀ v ∈ p, v ∉ p' ∧ v ∉ q ∧ v ∉ q' := fun v hv => by
    have h0 := S9C_rung_strip hS hp hv
    refine ⟨fun h => Set.disjoint_left.mp (hdS i i' hii) h0 (S9C_rung_strip hS hp' h),
      fun h => Set.disjoint_left.mp (hdST i j) h0 (S9C_rung_astrip hS hq h),
      fun h => Set.disjoint_left.mp (hdST i j') h0 (S9C_rung_astrip hS hq' h)⟩
  have d2 : ∀ v ∈ p', v ∉ q ∧ v ∉ q' := fun v hv => by
    have h0 := S9C_rung_strip hS hp' hv
    exact ⟨fun h => Set.disjoint_left.mp (hdST i' j) h0 (S9C_rung_astrip hS hq h),
      fun h => Set.disjoint_left.mp (hdST i' j') h0 (S9C_rung_astrip hS hq' h)⟩
  have d3 : ∀ v ∈ q, v ∉ q' := fun v hv h =>
    Set.disjoint_left.mp (hdT j j' hjj) (S9C_rung_astrip hS hq hv) (S9C_rung_astrip hS hq' h)
  have e1 : ∀ u ∈ p, ∀ v ∈ p', ¬ G.Adj u v := fun u hu v hv =>
    hac i i' hii u (S9C_rung_strip hS hp hu) v (S9C_rung_strip hS hp' hv)
  have e2 : ∀ u ∈ q, ∀ v ∈ q', G.Adj u v := fun u hu v hv =>
    hco j j' hjj u (S9C_rung_astrip hS hq hu) v (S9C_rung_astrip hS hq' hv)
  have l1 := S9C_rung_len (S9C_strip hS i).1 hp
  have l2 := S9C_rung_len (S9C_strip hS i').1 hp'
  have l3 := S9C_rung_len (S9C_astrip hS j).1 hq
  have l4 := S9C_rung_len (S9C_astrip hS j').1 hq'
  have mk := fun {P₂ Q₁ Q₂ : List V} (a : P₂ = p' ∨ P₂ = p'.reverse) (b : Q₁ = q ∨ Q₁ = q.reverse)
    (c : Q₂ = q' ∨ Q₂ = q'.reverse) => S9C_mkknot (G := G) (p := p) a b c hp.1 hp'.1 hq.1 hq'.1
      d1 d2 d3 l1 l2 l3 l4 e1 e2
  have PP := fun {k : Fin L.m} {l : Fin L.n} {r s : List V} (hr : IsRung G (L.A k) (L.C k) (L.B k) r)
    (hs : IsRung Gᶜ (L.X l) (L.Z l) (L.Y l) s) (h : L.Par G k l) => S9C_par_pat hS hr hs h
  have CP := fun {k : Fin L.m} {l : Fin L.n} {r s : List V} (hr : IsRung G (L.A k) (L.C k) (L.B k) r)
    (hs : IsRung Gᶜ (L.X l) (L.Z l) (L.Y l) s) (h : L.CoPar G k l) => S9C_copar_pat hS hr hs h
  rcases ht with ⟨hA, hD⟩ | ⟨hD, hA⟩
  · rcases hA with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hD with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact ⟨p', q, q', Or.inl rfl, Or.inl rfl, Or.inl rfl,
        mk (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) (PP hp hq a1) (PP hp hq' b1) (PP hp' hq a2) (CP hp' hq' b2)⟩
    · exact ⟨p', q, q'.reverse, Or.inl rfl, Or.inl rfl, Or.inr rfl,
        mk (Or.inl rfl) (Or.inl rfl) (Or.inr rfl) (PP hp hq a1) (CP hp hq' b1) (PP hp' hq a2)
          (by simpa using PP hp' hq' b2)⟩
    · exact ⟨p', q.reverse, q', Or.inl rfl, Or.inr rfl, Or.inl rfl,
        mk (Or.inl rfl) (Or.inr rfl) (Or.inl rfl) (CP hp hq a1) (PP hp hq' b1) (CP hp' hq a2) (CP hp' hq' b2)⟩
    · exact ⟨p', q.reverse, q'.reverse, Or.inl rfl, Or.inr rfl, Or.inr rfl,
        mk (Or.inl rfl) (Or.inr rfl) (Or.inr rfl) (CP hp hq a1) (CP hp hq' b1) (CP hp' hq a2)
          (by simpa using PP hp' hq' b2)⟩
  · rcases hD with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;> rcases hA with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · exact ⟨p'.reverse, q, q', Or.inr rfl, Or.inl rfl, Or.inl rfl,
        mk (Or.inr rfl) (Or.inl rfl) (Or.inl rfl) (PP hp hq a1) (PP hp hq' b1)
          (S9C_pat_rev' (by simpa using CP hp' hq a2)) (S9C_pat_rev (PP hp' hq' b2))⟩
    · exact ⟨p'.reverse, q, q'.reverse, Or.inr rfl, Or.inl rfl, Or.inr rfl,
        mk (Or.inr rfl) (Or.inl rfl) (Or.inr rfl) (PP hp hq a1) (CP hp hq' b1)
          (S9C_pat_rev' (by simpa using CP hp' hq a2)) (by simpa using S9C_pat_rev (CP hp' hq' b2))⟩
    · exact ⟨p'.reverse, q.reverse, q', Or.inr rfl, Or.inr rfl, Or.inl rfl,
        mk (Or.inr rfl) (Or.inr rfl) (Or.inl rfl) (CP hp hq a1) (PP hp hq' b1)
          (S9C_pat_rev (PP hp' hq a2)) (S9C_pat_rev (PP hp' hq' b2))⟩
    · exact ⟨p'.reverse, q.reverse, q'.reverse, Or.inr rfl, Or.inr rfl, Or.inr rfl,
        mk (Or.inr rfl) (Or.inr rfl) (Or.inr rfl) (CP hp hq a1) (CP hp hq' b1)
          (S9C_pat_rev (PP hp' hq a2)) (by simpa using S9C_pat_rev (CP hp' hq' b2))⟩
end
theorem S9C_single_list {V : Type*} {G : SimpleGraph V} {R : List V} {f : V} (hR : IsInducedPath G R)
    (hRF : ∀ v ∈ R, v ∈ ({f} : Set V)) : R = [f] := by
  obtain ⟨hne, hnd, -⟩ := hR
  match R, hne, hnd, hRF with
  | [x], _, _, h => simp at h; simp [h]
  | x :: y :: t, _, hnd, h =>
    have hx : x = f := h x (by simp)
    have hy : y = f := h y (by simp)
    simp [hx, hy] at hnd
theorem S9C_conn_single {V : Type*} (G : SimpleGraph V) (f : V) : IsConnectedSet G {f} := by
  intro u hu v hv
  have h1 : u = f := hu
  have h2 : v = f := hv
  subst h1; subst h2
  exact SimpleGraph.Reachable.refl _
theorem S9C_single {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂) {f : V} (hf : f ∉ knotVerts P₁ P₂ Q₁ Q₂)
    (hnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) {f})) :
    (∀ v ∈ Q₁, G.Adj f v) ∨ (∀ v ∈ Q₂, G.Adj f v) ∨
    (∃ e, (P₁.head? = some e ∨ P₁.getLast? = some e) ∧
      ∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj f w ↔ G.Adj e w)) ∨
    (∃ e, (P₂.head? = some e ∨ P₂.getLast? = some e) ∧
      ∀ w, (w ∈ P₁ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj f w ↔ G.Adj e w)) := by
  have hQQ : ∀ u ∈ Q₁, ∀ v ∈ Q₂, G.Adj u v := hK.2.2.2.2.2.2.2.2.2.2.2.2.1
  have h := StrongPerfectGraph.DoubleSplit.knot_attachments G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv {f}
    (S9C_conn_single G f) (Set.disjoint_singleton_left.mpr hf) hnl
  rcases h with ⟨f', hf', hres⟩ | h2 | h3 | h4
  · have hf'f : f' = f := hf'
    subst hf'f
    rcases hres.2.1 with h | h
    · left; intro v hv
      by_contra hc
      exact h v hv ⟨Or.inr (Or.inr (Or.inl hv)), fun hh => hc hh.2⟩
    · right; left; intro v hv
      by_contra hc
      exact h v hv ⟨Or.inr (Or.inr (Or.inr hv)), fun hh => hc hh.2⟩
  · rcases h2 with h | h | h | h <;>
      obtain ⟨R, a, r1, r2, ha, hR, hRF, hr1, hr2, hsame, -, -, -⟩ := h <;>
      rw [S9C_single_list hR hRF] at hr1 <;> simp only [List.head?_cons, Option.some.injEq] at hr1 <;>
      subst hr1
    · exact Or.inr (Or.inr (Or.inl ⟨a, Or.inl ha, hsame⟩))
    · refine Or.inr (Or.inr (Or.inl ⟨a, Or.inr (by rw [List.head?_reverse] at ha; exact ha), ?_⟩))
      intro w hw; exact hsame w (by simpa using hw)
    · refine Or.inr (Or.inr (Or.inr ⟨a, Or.inr (by rw [List.head?_reverse] at ha; exact ha), ?_⟩))
      intro w hw; exact hsame w (by simp only [List.mem_reverse]; tauto)
    · refine Or.inr (Or.inr (Or.inr ⟨a, Or.inl ha, ?_⟩))
      intro w hw; exact hsame w (by simp only [List.mem_reverse]; tauto)
  · exfalso
    rcases h3 with h | h | h | h <;>
      obtain ⟨R, -, -, -, -, -, -, hR, hodd, hRF, -⟩ := h <;>
      rw [S9C_single_list hR hRF] at hodd <;> simp at hodd
  · rcases h4 with h | h | h | h <;> obtain ⟨x, y, hx, hy, f', hf', hsame, -⟩ := h <;>
      have hf'f : f' = f := hf' <;> subst hf'f
    · right; left; intro v hv
      rw [hsame v (by tauto)]; exact hQQ x (List.mem_of_mem_head? hx) v hv
    · right; left; intro v hv
      rw [hsame v (by simp only [List.mem_reverse]; tauto)]
      exact hQQ x (by rw [List.head?_reverse] at hx; exact List.mem_of_getLast? hx) v hv
    · left; intro v hv
      rw [hsame v (by simp only [List.mem_reverse]; tauto)]
      exact (hQQ v hv x (List.mem_of_mem_head? hx)).symm
    · left; intro v hv
      rw [hsame v (by simp only [List.mem_reverse]; tauto)]
      exact (hQQ v hv x (by rw [List.head?_reverse] at hx; exact List.mem_of_getLast? hx)).symm
theorem S9C_knot_rev {V : Type*} {G : SimpleGraph V} {P₁ P₂ Q₁ Q₂ : List V} (h : IsKnot G P₁ P₂ Q₁ Q₂) :
    IsKnot G P₁.reverse P₂.reverse Q₁.reverse Q₂.reverse := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := h
  refine ⟨S9C_ipr i1, S9C_ipr i2, S9C_ipr i3, S9C_ipr i4, ?_, ?_, ?_, by simpa using l1,
    by simpa using l2, by simpa using l3, by simpa using l4, ?_, ?_, S9C_pat_rev k1, S9C_pat_rev k2,
    S9C_pat_rev k3, by simpa using S9C_pat_rev k4⟩
  · intro v hv; simp only [List.mem_reverse] at hv ⊢; exact d1 v hv
  · intro v hv; simp only [List.mem_reverse] at hv ⊢; exact d2 v hv
  · intro v hv; simp only [List.mem_reverse] at hv ⊢; exact d3 v hv
  · intro u hu v hv; simp only [List.mem_reverse] at hu hv; exact e1 u hu v hv
  · intro u hu v hv; simp only [List.mem_reverse] at hu hv; exact e2 u hu v hv
theorem S9C_pair_adj {V : Type*} {H : SimpleGraph V} {Q : List V} (hQ : IsInducedPath H Q)
    (h2 : Q.length = 2) {x y : V} (hx : Q.head? = some x) (hy : Q.getLast? = some y) : H.Adj x y := by
  match Q, h2, hx, hy with
  | [a, b], _, hx, hy =>
    simp at hx hy; subst hx; subst hy
    have := (hQ.2.2 ⟨0, by simp⟩ ⟨1, by simp⟩).mpr (Or.inl rfl)
    simpa using this
theorem S9C_ends_ne {V : Type*} {H : SimpleGraph V} {Q : List V} (hQ : IsInducedPath H Q)
    (h2 : 2 ≤ Q.length) {x y : V} (hx : Q.head? = some x) (hy : Q.getLast? = some y) : x ≠ y := by
  intro hxy; subst hxy
  rw [List.head?_eq_getElem?] at hx
  rw [List.getLast?_eq_getElem?] at hy
  rw [List.getElem?_eq_getElem (by omega)] at hx hy
  have := hQ.2.1.getElem_inj_iff.mp ((Option.some.inj hx).trans (Option.some.inj hy).symm)
  omega
theorem S9C_len2_mem {V : Type*} {Q : List V} (h2 : Q.length = 2) {x y : V} (hx : Q.head? = some x)
    (hy : Q.getLast? = some y) (v : V) (hv : v ∈ Q) : v = x ∨ v = y := by
  match Q, h2, hx, hy with
  | [a, b], _, hx, hy => simp at hx hy hv; subst hx; subst hy; exact hv
theorem S9C_head_some {V : Type*} {Q : List V} (h : Q ≠ []) : ∃ x, Q.head? = some x := by
  cases Q with
  | nil => exact absurd rfl h
  | cons a t => exact ⟨a, rfl⟩
theorem S9C_last_some {V : Type*} {Q : List V} (h : Q ≠ []) : ∃ x, Q.getLast? = some x :=
  ⟨Q.getLast h, List.getLast?_eq_getLast h⟩
section
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_rung_through (hS : IsStriation G L) (i : Fin L.m) (v : V) (hv : v ∈ L.stripVerts i) :
    ∃ p, IsRung G (L.A i) (L.C i) (L.B i) p ∧ v ∈ p := by
  apply (S9C_strip hS i).2.2.2.2.2 v
  rcases hv with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · exact Or.inl (Or.inr h)
theorem S9C_arung_through (hS : IsStriation G L) (j : Fin L.n) (v : V) (hv : v ∈ L.antistripVerts j) :
    ∃ q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q ∧ v ∈ q := by
  apply (S9C_astrip hS j).2.2.2.2.2 v
  rcases hv with (h | h) | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr h
  · exact Or.inl (Or.inr h)
theorem S9C_exists_rung (hS : IsStriation G L) (i : Fin L.m) : ∃ p, IsRung G (L.A i) (L.C i) (L.B i) p := by
  obtain ⟨a, ha⟩ := (S9C_strip hS i).2.2.2.1
  obtain ⟨p, hp, -⟩ := S9C_rung_through hS i a (Or.inl (Or.inl ha))
  exact ⟨p, hp⟩
theorem S9C_exists_arung (hS : IsStriation G L) (j : Fin L.n) : ∃ q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q := by
  obtain ⟨a, ha⟩ := (S9C_astrip hS j).2.2.2.1
  obtain ⟨p, hp, -⟩ := S9C_arung_through hS j a (Or.inl (Or.inl ha))
  exact ⟨p, hp⟩
theorem S9C_fin_other {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : ∃ i' : Fin k, i' ≠ i := by
  by_cases h : i.val = 0
  · exact ⟨⟨1, by omega⟩, fun e => by rw [← e] at h; simp at h⟩
  · exact ⟨⟨0, by omega⟩, fun e => h (by rw [← e])⟩
theorem S9C_other_i (hS : IsStriation G L) (i : Fin L.m) : ∃ i', i' ≠ i :=
  S9C_fin_other hS.2.2.2.2.2.2.2.1 i
theorem S9C_other_j (hS : IsStriation G L) (j : Fin L.n) : ∃ j', j' ≠ j :=
  S9C_fin_other hS.2.2.2.2.2.2.2.2.1 j
theorem S9C_knot_pq (hS : IsStriation G L) {i : Fin L.m} {j : Fin L.n} {p q : List V}
    (hp : IsRung G (L.A i) (L.C i) (L.B i) p) (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q) :
    ∃ P₂ Q₁ Q₂, (Q₁ = q ∨ Q₁ = q.reverse) ∧ IsKnot G p P₂ Q₁ Q₂ := by
  obtain ⟨i', hi'⟩ := S9C_other_i hS i
  obtain ⟨j', hj', ht⟩ := S9C_exists_twist_j hS (Ne.symm hi') j
  obtain ⟨p', hp'⟩ := S9C_exists_rung hS i'
  obtain ⟨q', hq'⟩ := S9C_exists_arung hS j'
  obtain ⟨P₂, Q₁, Q₂, -, h1, -, hK⟩ := S9C_knot hS (Ne.symm hi') (Ne.symm hj') ht hp hp' hq hq'
  exact ⟨P₂, Q₁, Q₂, h1, hK⟩
theorem S9C_len_dich [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L)
    {i : Fin L.m} {j : Fin L.n} {p q : List V}
    (hp : IsRung G (L.A i) (L.C i) (L.B i) p) (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q) :
    p.length = 2 ∨ q.length = 2 := by
  obtain ⟨P₂, Q₁, Q₂, h1, hK⟩ := S9C_knot_pq hS hp hq
  have := (StrongPerfectGraph.DoubleSplit.knot_odd_lengths G hG _ _ _ _ hK).2
  have hl : Q₁.length = q.length := by rcases h1 with rfl | rfl <;> simp
  have l1 := hK.2.2.2.2.2.2.2.1
  have l3 := hK.2.2.2.2.2.2.2.2.2.1
  omega
end
section
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_sv (i : Fin L.m) {v : V} (h : v ∈ L.stripVerts i) : v ∈ L.verts :=
  Or.inl (Set.mem_iUnion.mpr ⟨i, h⟩)
theorem S9C_av (j : Fin L.n) {v : V} (h : v ∈ L.antistripVerts j) : v ∈ L.verts :=
  Or.inr (Set.mem_iUnion.mpr ⟨j, h⟩)
theorem S9C_claim1 [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L) (f : V)
    (hf : f ∉ L.verts) {i : Fin L.m} {j : Fin L.n} {p q : List V}
    (hp : IsRung G (L.A i) (L.C i) (L.B i) p) (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q)
    (hpn : ∀ v ∈ p, ¬ G.Adj f v) (hqa : ∀ v ∈ q, G.Adj f v) : False := by
  obtain ⟨P₂, Q₁, Q₂, h1, hK⟩ := S9C_knot_pq hS hp hq
  have h91 := StrongPerfectGraph.DoubleSplit.knot_odd_lengths G hG _ _ _ _ hK
  obtain ⟨i1, -, i3, -, d1, -, -, l1, -, l3, -, -, -, k1, -, -, -⟩ := id hK
  have mQ : ∀ v, v ∈ Q₁ ↔ v ∈ q := fun v => by rcases h1 with rfl | rfl <;> simp
  have fp : f ∉ p := fun h => hf (S9C_sv i (S9C_rung_strip hS hp h))
  have fQ : f ∉ Q₁ := fun h => hf (S9C_av j (S9C_rung_astrip hS hq ((mQ f).mp h)))
  obtain ⟨a, ha⟩ := S9C_head_some i1.1
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨x, hx⟩ := S9C_head_some i3.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  have aP : a ∈ p := List.mem_of_mem_head? ha
  have bP : b ∈ p := List.mem_of_getLast? hb
  have xQ : x ∈ Q₁ := List.mem_of_mem_head? hx
  have yQ : y ∈ Q₁ := List.mem_of_getLast? hy
  obtain ⟨kp, kq⟩ := k1 a b x y ha hb hx hy
  have hab := S9C_ends_ne i1 l1 ha hb
  have hxy := S9C_ends_ne i3 l3 hx hy
  obtain ⟨⟨r, hr⟩, -, ⟨s, hs⟩, -⟩ := h91.1
  rcases h91.2 with ⟨hp1, -⟩ | ⟨hq1, -⟩
  · have hev := S9C_hole3 (H := Gᶜ) hG.2 Q₁ i3 b a f (fun h => (d1 b bP).2.1 h)
      (fun h => (d1 a aP).2.1 h) fQ (Ne.symm hab) (fun e => fp (e ▸ bP)) (fun e => fp (e ▸ aP))
      (fun v hv => by
        rw [SimpleGraph.compl_adj, hx, Option.some.injEq]
        constructor
        · rintro ⟨-, h⟩; exact ((kq v hv).2.mp h).symm
        · rintro rfl; exact ⟨fun e => (d1 b bP).2.1 (e ▸ hv), (kq x hv).2.mpr rfl⟩)
      (fun v hv => by
        rw [SimpleGraph.compl_adj, hy, Option.some.injEq]
        constructor
        · rintro ⟨-, h⟩; exact ((kq v hv).1.mp h).symm
        · rintro rfl; exact ⟨fun e => (d1 a aP).2.1 (e ▸ hv), (kq y hv).1.mpr rfl⟩)
      (fun v hv h => h.2 (hqa v ((mQ v).mp hv)))
      ⟨fun e => fp (e ▸ bP), hpn b bP⟩ ⟨fun e => fp (e ▸ aP), hpn a aP⟩
      (fun h => h.2 (S9C_pair_adj i1 (by omega) ha hb).symm)
    obtain ⟨t, ht⟩ := hev
    omega
  · have hev := S9C_hole3 (H := G) hG.1 p i1 x y f (fun h => (d1 x h).2.1 xQ)
      (fun h => (d1 y h).2.1 yQ) fp hxy (fun e => fQ (e ▸ xQ)) (fun e => fQ (e ▸ yQ))
      (fun v hv => by
        rw [ha, Option.some.injEq, G.adj_comm, (kp v hv).1]; exact eq_comm)
      (fun v hv => by
        rw [hb, Option.some.injEq, G.adj_comm, (kp v hv).2]; exact eq_comm)
      hpn (hqa x ((mQ x).mp xQ)) (hqa y ((mQ y).mp yQ))
      (S9C_pair_adj i3 (by omega) hx hy).2
    obtain ⟨t, ht⟩ := hev
    omega
theorem S9C_claim2 [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hS : IsStriation G L) (f : V) (hf : f ∉ L.verts)
    (hA : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → ∃ v ∈ q, ¬ G.Adj f v)
    {i i' : Fin L.m} (hii : i ≠ i') {u u' : V} (hu : u ∈ L.stripVerts i) (hu' : u' ∈ L.stripVerts i')
    (hfu : G.Adj f u) (hfu' : G.Adj f u') : False := by
  have j : Fin L.n := ⟨0, by have := hS.2.2.2.2.2.2.2.2.1; omega⟩
  obtain ⟨j', -, ht⟩ := S9C_exists_twist_j hS hii j
  have hjj : j ≠ j' := by
    intro e; subst e
    rw [S9C_twist_iff hS] at ht; exact ht (Iff.rfl)
  obtain ⟨p, hp, hup⟩ := S9C_rung_through hS i u hu
  obtain ⟨p', hp', hup'⟩ := S9C_rung_through hS i' u' hu'
  obtain ⟨q, hq⟩ := S9C_exists_arung hS j
  obtain ⟨q', hq'⟩ := S9C_exists_arung hS j'
  obtain ⟨P₂, Q₁, Q₂, h2, h3, h4, hK⟩ := S9C_knot hS hii hjj ht hp hp' hq hq'
  have m2 : ∀ v, v ∈ P₂ ↔ v ∈ p' := fun v => by rcases h2 with rfl | rfl <;> simp
  have m3 : ∀ v, v ∈ Q₁ ↔ v ∈ q := fun v => by rcases h3 with rfl | rfl <;> simp
  have m4 : ∀ v, v ∈ Q₂ ↔ v ∈ q' := fun v => by rcases h4 with rfl | rfl <;> simp
  have e1 := hK.2.2.2.2.2.2.2.2.2.2.2.1
  have hfK : f ∉ knotVerts p P₂ Q₁ Q₂ := by
    rintro (h | h | h | h)
    · exact hf (S9C_sv i (S9C_rung_strip hS hp h))
    · exact hf (S9C_sv i' (S9C_rung_strip hS hp' ((m2 f).mp h)))
    · exact hf (S9C_av j (S9C_rung_astrip hS hq ((m3 f).mp h)))
    · exact hf (S9C_av j' (S9C_rung_astrip hS hq' ((m4 f).mp h)))
  have hnl : ¬ IsLocalForKnot G p P₂ Q₁ Q₂ (attachments G (knotVerts p P₂ Q₁ Q₂) {f}) := by
    intro hloc
    rcases hloc.2.1 with h | h
    · exact h u hup ⟨Or.inl hup, f, rfl, hfu.symm⟩
    · exact h u' ((m2 u').mpr hup') ⟨Or.inr (Or.inl ((m2 u').mpr hup')), f, rfl, hfu'.symm⟩
  rcases S9C_single hG hEnl hOv hK hfK hnl with h | h | ⟨e, he, hm⟩ | ⟨e, he, hm⟩
  · obtain ⟨v, hv, hn⟩ := hA j q hq; exact hn (h v ((m3 v).mpr hv))
  · obtain ⟨v, hv, hn⟩ := hA j' q' hq'; exact hn (h v ((m4 v).mpr hv))
  · have eP : e ∈ p := by rcases he with he | he; exact List.mem_of_mem_head? he; exact List.mem_of_getLast? he
    exact e1 e eP u' ((m2 u').mpr hup') ((hm u' (Or.inl ((m2 u').mpr hup'))).mp hfu')
  · have eP : e ∈ P₂ := by rcases he with he | he; exact List.mem_of_mem_head? he; exact List.mem_of_getLast? he
    exact e1 u hup e eP ((hm u (Or.inl hup)).mp hfu).symm
theorem S9C_core [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hS : IsStriation G L) (f : V) (hf : f ∉ L.verts)
    (hA : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → ∃ v ∈ q, ¬ G.Adj f v)
    {i : Fin L.m} (hoth : ∀ i', i' ≠ i → ∀ v ∈ L.stripVerts i', ¬ G.Adj f v)
    {p : List V} (hp : IsRung G (L.A i) (L.C i) (L.B i) p) {e : V}
    (he : p.head? = some e ∨ p.getLast? = some e) {u : V} (hu : u ∈ p) (hue : u ≠ e)
    (hfu : G.Adj f u) {j : Fin L.n} {q : List V} (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q) {w : V}
    (hwq : q.head? = some w ∨ q.getLast? = some w) (hwe : G.Adj w e) (hfw : G.Adj f w) :
    ∀ j', j' ≠ j → ∀ v ∈ L.antistripVerts j', (G.Adj f v ↔ G.Adj e v) := by
  intro j' hj' v hv
  obtain ⟨q', hq', hvq'⟩ := S9C_arung_through hS j' v hv
  obtain ⟨i', hi', ht⟩ := S9C_exists_twist_i hS (Ne.symm hj') i
  obtain ⟨p', hp'⟩ := S9C_exists_rung hS i'
  obtain ⟨P₂, Q₁, Q₂, h2, h3, h4, hK0⟩ := S9C_knot hS (Ne.symm hi') (Ne.symm hj') ht hp hp' hq hq'
  obtain ⟨P₁, P₂, Q₁, Q₂, g1, g2, g3, g4, hP1e, hK⟩ : ∃ P₁ P₂' Q₁' Q₂' : List V,
      (∀ x, x ∈ P₁ ↔ x ∈ p) ∧ (∀ x, x ∈ P₂' ↔ x ∈ p') ∧ (Q₁' = q ∨ Q₁' = q.reverse) ∧
      (∀ x, x ∈ Q₂' ↔ x ∈ q') ∧ P₁.head? = some e ∧ IsKnot G P₁ P₂' Q₁' Q₂' := by
    rcases he with he | he
    · refine ⟨p, P₂, Q₁, Q₂, fun x => Iff.rfl, fun x => by rcases h2 with rfl | rfl <;> simp, h3,
        fun x => by rcases h4 with rfl | rfl <;> simp, he, hK0⟩
    · refine ⟨p.reverse, P₂.reverse, Q₁.reverse, Q₂.reverse, fun x => by simp,
        fun x => by rcases h2 with rfl | rfl <;> simp, ?_,
        fun x => by rcases h4 with rfl | rfl <;> simp, by rw [List.head?_reverse]; exact he,
        S9C_knot_rev hK0⟩
      rcases h3 with rfl | rfl
      · exact Or.inr rfl
      · exact Or.inl (by simp)
  have g3' : ∀ x, x ∈ Q₁ ↔ x ∈ q := fun x => by rcases g3 with rfl | rfl <;> simp
  obtain ⟨i1, -, i3, -, -, -, -, l1, -, -, -, e1, -, k1, -, -, -⟩ := id hK
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨x, hx⟩ := S9C_head_some i3.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  obtain ⟨kp, kq⟩ := k1 e b x y hP1e hb hx hy
  have heb := S9C_ends_ne i1 l1 hP1e hb
  have hwQ : w = x ∨ w = y := by
    rcases g3 with rfl | rfl
    · rcases hwq with h | h
      · rw [hx] at h; exact Or.inl (Option.some.inj h).symm
      · rw [hy] at h; exact Or.inr (Option.some.inj h).symm
    · rw [List.head?_reverse] at hx; rw [List.getLast?_reverse] at hy
      rcases hwq with h | h
      · rw [hy] at h; exact Or.inr (Option.some.inj h).symm
      · rw [hx] at h; exact Or.inl (Option.some.inj h).symm
  have wQ : w ∈ Q₁ := by rcases hwQ with rfl | rfl; exact List.mem_of_mem_head? hx; exact List.mem_of_getLast? hy
  have hwx : w = x := by
    rcases hwQ with h | h
    · exact h
    · exact absurd hwe.symm ((kq w wQ).1.mpr h)
  subst hwx
  have uP : u ∈ P₁ := (g1 u).mpr hu
  have bP : b ∈ P₁ := List.mem_of_getLast? hb
  have hnuw : ¬ G.Adj u w := fun h => hue ((kp u uP).1.mp h)
  have mem_verts : ∀ z ∈ knotVerts P₁ P₂ Q₁ Q₂, z ∈ L.verts := by
    rintro z (h | h | h | h)
    · exact S9C_sv i (S9C_rung_strip hS hp ((g1 z).mp h))
    · exact S9C_sv i' (S9C_rung_strip hS hp' ((g2 z).mp h))
    · exact S9C_av j (S9C_rung_astrip hS hq ((g3' z).mp h))
    · exact S9C_av j' (S9C_rung_astrip hS hq' ((g4 z).mp h))
  have hfK : f ∉ knotVerts P₁ P₂ Q₁ Q₂ := fun h => hf (mem_verts f h)
  have hnl : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) {f}) := by
    intro hloc
    exact hnuw (hloc.2.2.2.2 u ⟨Or.inl uP, f, rfl, hfu.symm⟩ w ⟨Or.inr (Or.inr (Or.inl wQ)), f, rfl, hfw.symm⟩
      (Or.inl uP) (Or.inl wQ))
  rcases S9C_single hG hEnl hOv hK hfK hnl with h | h | ⟨e', he', hm⟩ | ⟨e', he', hm⟩
  · obtain ⟨z, hz, hn⟩ := hA j q hq; exact absurd (h z ((g3' z).mpr hz)) hn
  · obtain ⟨z, hz, hn⟩ := hA j' q' hq'; exact absurd (h z ((g4 z).mpr hz)) hn
  · rcases he' with he' | he'
    · rw [hP1e] at he'; cases he'
      exact hm v (Or.inr (Or.inr ((g4 v).mpr hvq')))
    · rw [hb] at he'; cases he'
      exact absurd ((hm w (Or.inr (Or.inl wQ))).mp hfw) (fun h => heb ((kp b bP).1.mp h).symm)
  · have eP : e' ∈ P₂ := by rcases he' with he' | he'; exact List.mem_of_mem_head? he'; exact List.mem_of_getLast? he'
    exact absurd ((hm u (Or.inl uP)).mp hfu) (fun h => e1 u uP e' eP h.symm)
end
theorem S9C_head_iff_idx {V : Type*} {l : List V} (hnd : l.Nodup) (t : ℕ) (ht : t < l.length) :
    l.head? = some l[t] ↔ t = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.some.injEq]
  constructor
  · intro h; exact ((hnd.getElem_inj_iff).mp h).symm
  · rintro rfl; rfl
theorem S9C_cons_ip {V : Type*} {G : SimpleGraph V} {x : V} {l : List V}
    (h : IsInducedPath G (x :: l)) (hl : l ≠ []) :
    IsInducedPath G l ∧ ∀ v ∈ l, (G.Adj x v ↔ l.head? = some v) := by
  obtain ⟨-, hnd, hadj⟩ := h
  have hnd' := (List.nodup_cons.mp hnd).2
  refine ⟨⟨hl, hnd', fun i j => ?_⟩, fun v hv => ?_⟩
  · have := hadj ⟨i.1 + 1, by simp⟩ ⟨j.1 + 1, by simp⟩
    simp only [List.get_eq_getElem, List.getElem_cons_succ] at this
    simp only [List.get_eq_getElem]
    rw [this]; omega
  · obtain ⟨t, ht, rfl⟩ := List.getElem_of_mem hv
    have := hadj ⟨0, by simp⟩ ⟨t + 1, by simp; omega⟩
    simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_cons_zero] at this
    rw [this, S9C_head_iff_idx hnd' t ht]; omega
def S9C_addA {V : Type*} (L : Striation V) (i : Fin L.m) (f : V) : Striation V :=
  ⟨L.m, L.n, fun k => if k = i then insert f (L.A k) else L.A k, L.C, L.B, L.X, L.Z, L.Y⟩
section
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_rung_ins {A C B : Set V} {f : V} {r : List V} (h : IsRung G (insert f A) C B r) (hf : f ∉ r) :
    IsRung G A C B r := by
  obtain ⟨hr, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨hr, a, b, ha, hb, fun v hv => ?_, hB, hC⟩
  rw [← hA v hv]
  exact ⟨fun h => Or.inr h, fun h => h.resolve_left (fun e => hf (e ▸ hv))⟩
theorem S9C_rung_ins' {A C B : Set V} {f : V} {r : List V} (h : IsRung G A C B r) (hf : f ∉ r) :
    IsRung G (insert f A) C B r := by
  obtain ⟨hr, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨hr, a, b, ha, hb, fun v hv => ?_, hB, hC⟩
  rw [← hA v hv]
  exact ⟨fun h => h.resolve_left (fun e => hf (e ▸ hv)), fun h => Or.inr h⟩
theorem S9C_frung {A C B : Set V} {p : List V} (hp : IsRung G A C B p) (hAB : Disjoint A B)
    {f : V} (hfp : f ∉ p) (hfB : f ∉ B) (hfC : f ∉ C) {u : V} (hu : u ∈ p) (hua : p.head? ≠ some u)
    (hfu : G.Adj f u) : ∃ r, IsRung G (insert f A) C B r ∧ f ∈ r := by
  obtain ⟨a, b, ha, hb, haA, hbB, hA, hB, hC⟩ := S9C_rung_ends hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hp.1.1
  set n := p.length - 1 with hn
  set pf : ℕ → V := fun t => p.getD t a with hpf
  have hIP : SPGT.RR.IP G pf n := SPGT.RR.IP_of_isInducedPath hp.1 a
  have pmem : ∀ t, t ≤ n → pf t ∈ p := fun t ht => S9C_getD_mem p a t (by omega)
  have p0 : pf 0 = a := S9C_head_getD p a a ha
  have pn : pf n = b := S9C_last_getD p a b hb
  obtain ⟨t0, ht0, hut0⟩ := S9C_mem_getD p a u hu
  have ht0' : t0 ≠ 0 := by
    rintro rfl; apply hua; rw [← hut0]; rw [S9C_getD_head_iff p hp.1.2.1 a 0 (by omega)]
  classical
  set k := Nat.findGreatest (fun t => G.Adj f (pf t)) n with hk
  have hk0 : t0 ≤ k := Nat.le_findGreatest (by omega) (by show G.Adj f (pf t0); rw [hpf]; simp only; rw [hut0]; exact hfu)
  have hkn : k ≤ n := Nat.findGreatest_le n
  have hfk : G.Adj f (pf k) := Nat.findGreatest_spec (P := fun t => G.Adj f (pf t)) (m := t0) (by omega)
    (by show G.Adj f (pf t0); rw [hpf]; simp only; rw [hut0]; exact hfu)
  have hgt : ∀ t, k < t → t ≤ n → ¬ G.Adj f (pf t) := fun t h1 h2 => Nat.findGreatest_is_greatest h1 h2
  have hsub := SPGT.RR.IP.sub hIP k n hkn le_rfl
  have hq := SPGT.RR.IP.append (SPGT.RR.IP.single G f) hsub
    (fun i j _ hj h => hfp (h ▸ pmem (k + j) (by omega)))
    (fun i j hi hj => by
      have : i = 0 := by omega
      subst this
      constructor
      · intro h; by_contra hc; exact hgt (k + j) (by omega) (by omega) h
      · rintro ⟨-, rfl⟩; simpa using hfk)
  set q := SPGT.RR.app (fun _ => f) 0 (fun t => pf (k + t)) with hqdef
  have q0 : q 0 = f := by rw [hqdef, SPGT.RR.app_le (le_refl 0)]
  have qs : ∀ t, 1 ≤ t → q t = pf (k + (t - 1)) := fun t ht => by
    rw [hqdef, SPGT.RR.app_gt (by omega)]; congr 1
  refine ⟨(List.range (0 + (n - k) + 1 + 1)).map q, ⟨SPGT.RR.isInducedPath_of_IP hq, f, b, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [List.head?_eq_getElem?, List.getElem?_map, List.getElem?_range (by omega)]; simp [q0]
  · rw [List.getLast?_eq_getElem?]; simp only [List.length_map, List.length_range]
    rw [List.getElem?_map, List.getElem?_range (by omega)]
    simp only [Option.map_some, Option.some.injEq]
    rw [qs _ (by omega), show k + (0 + (n - k) + 1 + 1 - 1 - 1) = n by omega, pn]
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    rw [List.mem_range] at ht
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · simp [q0]
    · rw [qs t htp]
      constructor
      · rintro (h | h)
        · exact absurd (h ▸ pmem _ (by omega)) hfp
        · rw [hA _ (pmem _ (by omega)), ← p0] at h
          have := hIP.inj _ 0 (by omega) (by omega) h; omega
      · intro h; exact absurd (h ▸ pmem _ (by omega)) hfp
  · intro v hv
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    rw [List.mem_range] at ht
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · rw [q0]; exact ⟨fun h => absurd h hfB, fun h => absurd (h ▸ hbB) hfB⟩
    · rw [qs t htp, hB _ (pmem _ (by omega)), ← pn]
  · intro v hv h1 h2
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
    rw [List.mem_range] at ht
    rcases Nat.eq_zero_or_pos t with rfl | htp
    · exact absurd q0 h1
    · rw [qs t htp] at h2 ⊢
      refine hC _ (pmem _ (by omega)) (fun h => ?_) h2
      rw [← p0] at h; have := hIP.inj _ 0 (by omega) (by omega) h; omega
  · exact List.mem_map.mpr ⟨0, by simp, q0⟩
end
section
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_nearfar (hS : IsStriation G L) (i : Fin L.m) {j₁ j₂ : Fin L.n} {a : V} (ha : a ∈ L.A i) :
    ∃ x y, x ∈ L.antistripVerts j₁ ∧ y ∈ L.antistripVerts j₂ ∧ G.Adj a x ∧ ¬ G.Adj a y ∧
      (∀ v, v ∈ L.B i ∨ v ∈ L.C i → ¬ G.Adj x v) ∧ (∀ v ∈ L.B i, G.Adj y v) ∧
      (∀ v ∈ L.C i, ¬ G.Adj y v) := by
  have hd := hS.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨x, hxa, hx1, hx2⟩ : ∃ x, x ∈ L.antistripVerts j₁ ∧ G.Adj a x ∧
      ∀ v, v ∈ L.B i ∨ v ∈ L.C i → ¬ G.Adj x v := by
    rcases hd i j₁ with ⟨c1, -, c3, -⟩ | ⟨c1, -, c3, -⟩
    · obtain ⟨x, hx⟩ := (S9C_astrip hS j₁).2.2.2.1
      exact ⟨x, Or.inl (Or.inl hx), c1 a ha x (Or.inl hx), fun v hv => c3 x hx v hv⟩
    · obtain ⟨x, hx⟩ := (S9C_astrip hS j₁).2.2.2.2.1
      exact ⟨x, Or.inr hx, c1 a ha x (Or.inl hx), fun v hv => c3 x hx v hv⟩
  obtain ⟨y, hya, hy1, hy2, hy3⟩ : ∃ y, y ∈ L.antistripVerts j₂ ∧ ¬ G.Adj a y ∧
      (∀ v ∈ L.B i, G.Adj y v) ∧ (∀ v ∈ L.C i, ¬ G.Adj y v) := by
    rcases hd i j₂ with ⟨-, c2, -, c4⟩ | ⟨-, c2, -, c4⟩
    · obtain ⟨y, hy⟩ := (S9C_astrip hS j₂).2.2.2.2.1
      exact ⟨y, Or.inr hy, fun h => c4 y hy a (Or.inl ha) h.symm, fun v hv => (c2 v hv y (Or.inl hy)).symm,
        fun v hv => c4 y hy v (Or.inr hv)⟩
    · obtain ⟨y, hy⟩ := (S9C_astrip hS j₂).2.2.2.1
      exact ⟨y, Or.inl (Or.inl hy), fun h => c4 y hy a (Or.inl ha) h.symm,
        fun v hv => (c2 v hv y (Or.inl hy)).symm, fun v hv => c4 y hy v (Or.inr hv)⟩
  exact ⟨x, y, hxa, hya, hx1, hy1, hx2, hy2, hy3⟩
theorem S9C_addA_sv (i : Fin L.m) (f : V) (k : Fin L.m) (v : V) :
    v ∈ (S9C_addA L i f).stripVerts k ↔ v ∈ L.stripVerts k ∨ (k = i ∧ v = f) := by
  simp only [Striation.stripVerts, S9C_addA]
  split_ifs with h
  · simp only [Set.mem_union, Set.mem_insert_iff]; tauto
  · simp only [Set.mem_union]; tauto
theorem S9C_addA_verts (i : Fin L.m) (f : V) : (S9C_addA L i f).verts = insert f L.verts := by
  ext v
  simp only [Striation.verts, Striation.allStripVerts, Striation.allAntistripVerts, Set.mem_union,
    Set.mem_iUnion, Set.mem_insert_iff]
  constructor
  · rintro (⟨k, hk⟩ | ⟨j, hj⟩)
    · rcases (S9C_addA_sv i f k v).mp hk with h | ⟨-, rfl⟩
      · exact Or.inr (Or.inl ⟨k, h⟩)
      · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨j, hj⟩)
  · rintro (h | ⟨k, hk⟩ | ⟨j, hj⟩)
    · exact Or.inl ⟨i, (S9C_addA_sv i f i v).mpr (Or.inr ⟨rfl, h⟩)⟩
    · exact Or.inl ⟨k, (S9C_addA_sv i f k v).mpr (Or.inl hk)⟩
    · exact Or.inr ⟨j, hj⟩
theorem S9C_frung_odd [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L)
    (i : Fin L.m) {f : V} (hf : f ∉ L.verts) {a : V} (ha : a ∈ L.A i)
    (hmim : ∀ j, ∀ v ∈ L.antistripVerts j, (G.Adj f v ↔ G.Adj a v)) {r : List V}
    (hr : IsRung G (insert f (L.A i)) (L.C i) (L.B i) r) (hfr : f ∈ r) : Odd (r.length - 1) := by
  obtain ⟨a', b, ha', hb, -, hbB, hA, hB, hC⟩ := S9C_rung_ends hr
  have hfa : f = a' := (hA f hfr).mp (Set.mem_insert f _)
  subst hfa
  have hfB : f ∉ L.B i := fun h => hf (S9C_sv i (Or.inr h))
  have hlen := S9C_rung_len (Set.disjoint_insert_left.mpr ⟨hfB, (S9C_strip hS i).1⟩) hr
  obtain ⟨r', rfl⟩ : ∃ r', r = f :: r' := by
    cases r with
    | nil => simp at ha'
    | cons x t => simp at ha'; exact ⟨t, by rw [ha']⟩
  have hr' : r' ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨ipr', hfadj⟩ := S9C_cons_ip hr.1 hr'
  have fnr' : f ∉ r' := (List.nodup_cons.mp hr.1.2.1).1
  have r'CB : ∀ v ∈ r', (v ∈ L.B i ↔ r'.getLast? = some v) ∧ (v ∉ L.B i → v ∈ L.C i) := by
    intro v hv
    have hvr : v ∈ f :: r' := List.mem_cons_of_mem f hv
    have hvf : v ≠ f := fun e => fnr' (e ▸ hv)
    have hl : (f :: r').getLast? = r'.getLast? := by
      cases r' with
      | nil => exact absurd rfl hr'
      | cons x t => simp
    refine ⟨?_, fun hn => hC v hvr hvf (fun e => hn ((hB v hvr).mpr e))⟩
    rw [hB v hvr, ← hl, hb, Option.some.injEq]; exact eq_comm
  have r'S : ∀ v ∈ r', v ∈ L.stripVerts i := fun v hv => by
    by_cases h : v ∈ L.B i
    · exact Or.inr h
    · exact Or.inl (Or.inr ((r'CB v hv).2 h))
  obtain ⟨j₁, j₂, hj⟩ : ∃ j₁ j₂ : Fin L.n, j₁ ≠ j₂ := by
    have := hS.2.2.2.2.2.2.2.2.1
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨x, y, hx, hy, hax, hay, hx1, hy1, hy2⟩ := S9C_nearfar hS i (j₁ := j₁) (j₂ := j₂) ha
  have hxv : x ∈ L.verts := S9C_av j₁ hx
  have hyv : y ∈ L.verts := S9C_av j₂ hy
  have hev := S9C_hole3 (H := G) hG.1 r' ipr' f y x fnr'
    (fun h => Set.disjoint_left.mp (hS.2.2.2.2.1 i j₂) (r'S y h) hy)
    (fun h => Set.disjoint_left.mp (hS.2.2.2.2.1 i j₁) (r'S x h) hx)
    (fun e => hf (e ▸ hyv)) (fun e => hf (e ▸ hxv))
    (fun e => Set.disjoint_left.mp (hS.2.2.2.1 j₂ j₁ (Ne.symm hj)) hy (e ▸ hx))
    hfadj
    (fun v hv => by
      rw [← (r'CB v hv).1]
      constructor
      · intro h; by_contra hn; exact hy2 v ((r'CB v hv).2 hn) h
      · intro h; exact hy1 v h)
    (fun v hv h => by
      by_cases hb' : v ∈ L.B i
      · exact hx1 v (Or.inl hb') h
      · exact hx1 v (Or.inr ((r'CB v hv).2 hb')) h)
    ((hmim j₁ x hx).mpr hax).symm
    (hS.2.2.2.2.2.2.2.2.2.2.1 j₁ j₂ hj x hx y hy)
    (fun h => hay ((hmim j₂ y hy).mp h))
  simp only [List.length_cons, Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ := hev
  exact ⟨t - 2, by omega⟩
theorem S9C_bmono (a b c d A B C D a' b' c' d' A' B' C' D' : Prop) (ha : a → a') (hb : b → b')
    (hc : c → c') (hd : d → d') (hA : A → A') (hB : B → B') (hC : C → C') (hD : D → D') :
    ((((a ∧ b) ∨ (A ∧ B)) ∧ ((c ∧ D) ∨ (C ∧ d))) ∨ (((a ∧ B) ∨ (A ∧ b)) ∧ ((c ∧ d) ∨ (C ∧ D)))) →
    ((((a' ∧ b') ∨ (A' ∧ B')) ∧ ((c' ∧ D') ∨ (C' ∧ d'))) ∨
      (((a' ∧ B') ∨ (A' ∧ b')) ∧ ((c' ∧ d') ∨ (C' ∧ D')))) :=
  Or.imp (And.imp (Or.imp (And.imp ha hb) (And.imp hA hB)) (Or.imp (And.imp hc hD) (And.imp hC hd)))
    (And.imp (Or.imp (And.imp ha hB) (And.imp hA hb)) (Or.imp (And.imp hc hd) (And.imp hC hD)))
theorem S9C_extA [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L) (i : Fin L.m)
    (f : V) (hf : f ∉ L.verts) (hoth : ∀ i', i' ≠ i → ∀ v ∈ L.stripVerts i', ¬ G.Adj f v)
    (a : V) (ha : a ∈ L.A i) (hmim : ∀ j, ∀ v ∈ L.antistripVerts j, (G.Adj f v ↔ G.Adj a v))
    (p : List V) (hp : IsRung G (L.A i) (L.C i) (L.B i) p) (u : V) (hu : u ∈ p)
    (hua : p.head? ≠ some u) (hfu : G.Adj f u) : IsStriation G (S9C_addA L i f) := by
  obtain ⟨hst, hast, hdS, hdT, hdST, hoddS, hoddT, hm, hn, hac, hco, hpc, htw1, htw2⟩ := id hS
  have fS : ∀ k, f ∉ L.stripVerts k := fun k h => hf (S9C_sv k h)
  have fT : ∀ j, f ∉ L.antistripVerts j := fun j h => hf (S9C_av j h)
  have parP : ∀ k j, L.Par G k j → (S9C_addA L i f).Par G k j := by
    intro k j h
    show IsParallel G (if k = i then insert f (L.A k) else L.A k) (L.C k) (L.B k) (L.X j) (L.Z j) (L.Y j)
    split_ifs with hk
    · subst hk
      obtain ⟨c1, c2, c3, c4⟩ := h
      refine ⟨fun w hw v hv => ?_, c2, c3, fun v hv w hw => ?_⟩
      · rcases hw with rfl | hw
        · exact (hmim j v (by rcases hv with hv | hv; exact Or.inl (Or.inl hv); exact Or.inl (Or.inr hv))).mpr
            (c1 a ha v hv)
        · exact c1 w hw v hv
      · rcases hw with (rfl | hw) | hw
        · exact fun h' => c4 v hv a (Or.inl ha) ((hmim j v (Or.inr hv)).mp h'.symm).symm
        · exact c4 v hv w (Or.inl hw)
        · exact c4 v hv w (Or.inr hw)
    · exact h
  have parC : ∀ k j, L.CoPar G k j → (S9C_addA L i f).CoPar G k j := by
    intro k j h
    show IsParallel G (if k = i then insert f (L.A k) else L.A k) (L.C k) (L.B k) (L.Y j) (L.Z j) (L.X j)
    split_ifs with hk
    · subst hk
      obtain ⟨c1, c2, c3, c4⟩ := h
      refine ⟨fun w hw v hv => ?_, c2, c3, fun v hv w hw => ?_⟩
      · rcases hw with rfl | hw
        · exact (hmim j v (by rcases hv with hv | hv; exact Or.inr hv; exact Or.inl (Or.inr hv))).mpr
            (c1 a ha v hv)
        · exact c1 w hw v hv
      · rcases hw with (rfl | hw) | hw
        · exact fun h' => c4 v hv a (Or.inl ha) ((hmim j v (Or.inl (Or.inl hv))).mp h'.symm).symm
        · exact c4 v hv w (Or.inl hw)
        · exact c4 v hv w (Or.inr hw)
    · exact h
  have twist : ∀ k k' j j', L.IsTwist G k k' j j' → (S9C_addA L i f).IsTwist G k k' j j' := by
    intro k k' j j' h
    exact S9C_bmono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (parP k j) (parP k' j) (parP k j') (parP k' j')
      (parC k j) (parC k' j) (parC k j') (parC k' j') h
  refine ⟨fun k => ?_, hast, fun k k' hkk => ?_, hdT, fun k j => ?_, fun k r hr => ?_, hoddT, hm, hn,
    fun k k' hkk => ?_, hco, fun k j => ?_, fun k k' hkk => ?_, fun j j' hjj => ?_⟩
  · simp only [S9C_addA]
    split_ifs with hk
    · subst k
      obtain ⟨d1, d2, d3, n1, n2, hvr0⟩ := hst i
      refine ⟨Set.disjoint_insert_left.mpr ⟨fun h => fS i (Or.inr h), d1⟩,
        Set.disjoint_insert_left.mpr ⟨fun h => fS i (Or.inl (Or.inr h)), d2⟩, d3,
        Set.insert_nonempty _ _, n2, fun v hv => ?_⟩
      by_cases hvf : v = f
      · subst v
        exact S9C_frung hp d1 (fun h => fS i (S9C_rung_strip hS hp h)) (fun h => fS i (Or.inr h))
          (fun h => fS i (Or.inl (Or.inr h))) hu hua hfu
      · have hv' : v ∈ L.A i ∪ L.B i ∪ L.C i := by
          rcases hv with (h | h) | h
          · exact Or.inl (Or.inl (h.resolve_left hvf))
          · exact Or.inl (Or.inr h)
          · exact Or.inr h
        obtain ⟨r, hr, hvr⟩ := hvr0 v hv'
        exact ⟨r, S9C_rung_ins' hr (fun h => fS i (S9C_rung_strip hS hr h)), hvr⟩
    · exact hst k
  · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rcases (S9C_addA_sv i f k v).mp h1 with h1 | ⟨hk, h1'⟩ <;>
      rcases (S9C_addA_sv i f k' v).mp h2 with h2 | ⟨hk', h2'⟩
    · exact Set.disjoint_left.mp (hdS k k' hkk) h1 h2
    · subst v; exact fS k h1
    · subst v; exact fS k' h2
    · exact hkk (hk.trans hk'.symm)
  · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rcases (S9C_addA_sv i f k v).mp h1 with h1 | ⟨-, h1'⟩
    · exact Set.disjoint_left.mp (hdST k j) h1 h2
    · subst v; exact fT j h2
  · simp only [S9C_addA] at hr
    split_ifs at hr with hk
    · subst k
      by_cases hfr : f ∈ r
      · exact S9C_frung_odd hG hS i hf ha hmim hr hfr
      · exact hoddS i r (S9C_rung_ins hr hfr)
    · exact hoddS k r hr
  · intro u' hu' v hv
    rcases (S9C_addA_sv i f k u').mp hu' with h1 | ⟨hk, hu'f⟩ <;>
      rcases (S9C_addA_sv i f k' v).mp hv with h2 | ⟨hk', hvf⟩
    · exact hac k k' hkk u' h1 v h2
    · subst v; exact fun h => hoth k (fun e => hkk (e.trans hk'.symm)) u' h1 h.symm
    · subst u'; exact hoth k' (fun e => hkk (hk.trans e.symm)) v h2
    · exact absurd (hk.trans hk'.symm) hkk
  · rcases hpc k j with h | h
    · exact Or.inl (parP k j h)
    · exact Or.inr (parC k j h)
  · obtain ⟨j, j', hjj, ht⟩ := htw1 k k' hkk
    exact ⟨j, j', hjj, twist k k' j j' ht⟩
  · obtain ⟨k, k', hkk, ht⟩ := htw2 j j' hjj
    exact ⟨k, k', hkk, twist k k' j j' ht⟩
end
theorem S9w_par_compl {V : Type*} (G : SimpleGraph V) (A C B X Z Y : Set V)
    (hne : ∀ u ∈ A ∪ C ∪ B, ∀ v ∈ X ∪ Z ∪ Y, u ≠ v)
    (h : IsParallel G A C B X Z Y) : IsParallel Gᶜ X Z Y B C A := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro u hu v hv
    refine ⟨(hne v (by rcases hv with h | h <;> simp [h]) u (by simp [hu])).symm, h3 u hu v hv⟩
  · intro u hu v hv
    refine ⟨(hne v (by rcases hv with h | h <;> simp [h]) u (by simp [hu])).symm, h4 u hu v hv⟩
  · intro u hu v hv hc
    exact hc.2 (h2 u hu v (by rcases hv with h | h; exact Or.inl h; exact Or.inr h))
  · intro u hu v hv hc
    exact hc.2 (h1 u hu v (by rcases hv with h | h; exact Or.inl h; exact Or.inr h))
theorem S9w_par_rev {V : Type*} (G : SimpleGraph V) (A C B X Z Y : Set V) :
    IsParallel G A C B X Z Y → IsParallel G B C A Y Z X := by
  rintro ⟨h1, h2, h3, h4⟩; exact ⟨h2, h1, h4, h3⟩
theorem S9w_verts_swap {V : Type*} (L : Striation V) : L.swap.verts = L.verts := by
  simp only [Striation.verts, Striation.allStripVerts, Striation.allAntistripVerts,
    Striation.stripVerts, Striation.antistripVerts, Striation.swap]
  exact Set.union_comm _ _
theorem S9w_excl {V : Type*} (G : SimpleGraph V) (L : Striation V) (h : IsStriation G L)
    (i : Fin L.m) (j : Fin L.n) : ¬ (L.Par G i j ∧ L.CoPar G i j) := by
  rintro ⟨hp, hc⟩
  obtain ⟨a, ha⟩ := (h.1 i).2.2.2.1
  obtain ⟨x, hx⟩ := (h.2.1 j).2.2.2.1
  exact hc.2.2.2 x hx a (Or.inl ha) (hp.1 a ha x (Or.inl hx)).symm
theorem S9w_bool (a b c d A B C D : Prop) (ea : ¬ (a ∧ A)) (eb : ¬ (b ∧ B)) (ec : ¬ (c ∧ C))
    (ed : ¬ (d ∧ D)) (ta : a ∨ A) (tb : b ∨ B) (tc : c ∨ C) (td : d ∨ D)
    (h : (((a ∧ b) ∨ (A ∧ B)) ∧ ((c ∧ D) ∨ (C ∧ d))) ∨ (((a ∧ B) ∨ (A ∧ b)) ∧ ((c ∧ d) ∨ (C ∧ D)))) :
    (((A ∧ C) ∨ (a ∧ c)) ∧ ((B ∧ d) ∨ (b ∧ D))) ∨ (((A ∧ c) ∨ (a ∧ C)) ∧ ((B ∧ D) ∨ (b ∧ d))) := by
  have hA : A ↔ ¬ a := ⟨fun hA ha => ea ⟨ha, hA⟩, fun h => ta.resolve_left h⟩
  have hB : B ↔ ¬ b := ⟨fun hB hb => eb ⟨hb, hB⟩, fun h => tb.resolve_left h⟩
  have hC : C ↔ ¬ c := ⟨fun hC hc => ec ⟨hc, hC⟩, fun h => tc.resolve_left h⟩
  have hD : D ↔ ¬ d := ⟨fun hD hd => ed ⟨hd, hD⟩, fun h => td.resolve_left h⟩
  rw [hA, hB, hC, hD] at h ⊢
  rcases Classical.em a with ha | ha <;> rcases Classical.em b with hb | hb <;>
    rcases Classical.em c with hc | hc <;> rcases Classical.em d with hd | hd <;> simp_all
theorem S9w_twist_transfer {V : Type*} (G : SimpleGraph V) (L : Striation V) (k k' : Fin L.m)
    (i i' : Fin L.n) (htw : L.IsTwist G k k' i i')
    (e1 : ¬ (L.Par G k i ∧ L.CoPar G k i)) (e2 : ¬ (L.Par G k' i ∧ L.CoPar G k' i))
    (e3 : ¬ (L.Par G k i' ∧ L.CoPar G k i')) (e4 : ¬ (L.Par G k' i' ∧ L.CoPar G k' i'))
    (t1 : L.Par G k i ∨ L.CoPar G k i) (t2 : L.Par G k' i ∨ L.CoPar G k' i)
    (t3 : L.Par G k i' ∨ L.CoPar G k i') (t4 : L.Par G k' i' ∨ L.CoPar G k' i')
    (tP : ∀ i j, L.Par G i j → L.swap.CoPar Gᶜ j i)
    (tC : ∀ i j, L.CoPar G i j → L.swap.Par Gᶜ j i) :
    L.swap.IsTwist Gᶜ i i' k k' := by
  have key := S9w_bool _ _ _ _ _ _ _ _ e1 e2 e3 e4 t1 t2 t3 t4 htw
  simp only [Striation.IsTwist, Striation.Agree, Striation.Disagree]
  rcases key with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tC _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tP _ _ y⟩
    · rcases h2 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tP _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tC _ _ y⟩
  · right
    refine ⟨?_, ?_⟩
    · rcases h1 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tP _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tC _ _ y⟩
    · rcases h2 with ⟨x, y⟩ | ⟨x, y⟩
      · exact Or.inl ⟨tC _ _ x, tC _ _ y⟩
      · exact Or.inr ⟨tP _ _ x, tP _ _ y⟩
theorem S9w_swap {V : Type*} (G : SimpleGraph V) (L : Striation V) (h : IsStriation G L) :
    IsStriation Gᶜ L.swap := by
  classical
  have h0 := h
  obtain ⟨hS, hT, hdS, hdT, hdST, hrS, hrT, hm, hn, hantiS, hcompT, hpar, htw1, htw2⟩ := h
  have hne : ∀ (i : Fin L.m) (j : Fin L.n), ∀ u ∈ L.A i ∪ L.C i ∪ L.B i,
      ∀ v ∈ L.X j ∪ L.Z j ∪ L.Y j, u ≠ v :=
    fun i j u hu v hv huv => Set.disjoint_left.mp (hdST i j) hu (huv ▸ hv)
  have hne' : ∀ (i : Fin L.m) (j : Fin L.n), ∀ u ∈ L.A i ∪ L.C i ∪ L.B i,
      ∀ v ∈ L.Y j ∪ L.Z j ∪ L.X j, u ≠ v := by
    intro i j u hu v hv
    apply hne i j u hu v
    rcases hv with (h | h) | h
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
    · exact Or.inl (Or.inl h)
  have tP : ∀ i j, L.Par G i j → L.swap.CoPar Gᶜ j i := fun i j hp =>
    S9w_par_compl G _ _ _ _ _ _ (hne i j) hp
  have tC : ∀ i j, L.CoPar G i j → L.swap.Par Gᶜ j i := fun i j hc =>
    S9w_par_rev _ _ _ _ _ _ _ (S9w_par_compl G _ _ _ _ _ _ (hne' i j) hc)
  have hex := S9w_excl G L h0
  refine ⟨hT, ?_, hdT, hdS, fun i j => (hdST j i).symm, hrT, ?_, hn, hm, ?_, ?_, ?_, ?_, ?_⟩
  · rw [compl_compl]; exact hS
  · rw [compl_compl]; exact hrS
  · intro i i' hii' u hu v hv hc
    exact hc.2 (hcompT i i' hii' u hu v hv)
  · intro j j' hjj' u hu v hv
    refine ⟨fun huv => ?_, hantiS j j' hjj' u hu v hv⟩
    subst huv
    exact Set.disjoint_left.mp (hdS j j' hjj') hu hv
  · intro i j
    rcases hpar j i with hp | hc
    · exact Or.inr (tP j i hp)
    · exact Or.inl (tC j i hc)
  · intro i i' hii'
    obtain ⟨k, k', hkk', htw⟩ := htw2 i i' hii'
    exact ⟨k, k', hkk', S9w_twist_transfer G L k k' i i' htw (hex k i) (hex k' i) (hex k i') (hex k' i')
      (hpar k i) (hpar k' i) (hpar k i') (hpar k' i') tP tC⟩
  · intro j j' hjj'
    obtain ⟨l, l', hll', htw⟩ := htw1 j j' hjj'
    refine ⟨l, l', hll', ?_⟩
    have := S9w_twist_transfer G L j j' l l' htw (hex j l) (hex j' l) (hex j l') (hex j' l')
      (hpar j l) (hpar j' l) (hpar j l') (hpar j' l') tP tC
    simp only [Striation.IsTwist, Striation.Agree, Striation.Disagree] at this ⊢
    tauto
theorem S9w_swap_maximal {V : Type*} (G : SimpleGraph V) (L : Striation V)
    (h : IsMaximalStriation G L) : IsMaximalStriation Gᶜ L.swap := by
  refine ⟨S9w_swap G L h.1, fun L' hL' hsub => ?_⟩
  have h2 := S9w_swap Gᶜ L' hL'
  rw [compl_compl] at h2
  apply h.2 L'.swap h2
  rw [S9w_verts_swap, ← S9w_verts_swap L]; exact hsub
def S9C_revS {V : Type*} (L : Striation V) (i : Fin L.m) : Striation V :=
  ⟨L.m, L.n, fun k => if k = i then L.B k else L.A k, L.C, fun k => if k = i then L.A k else L.B k,
    L.X, L.Z, L.Y⟩
section
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_revS_sv (i k : Fin L.m) (v : V) : v ∈ (S9C_revS L i).stripVerts k ↔ v ∈ L.stripVerts k := by
  simp only [Striation.stripVerts, S9C_revS]
  split_ifs <;> simp only [Set.mem_union] <;> tauto
theorem S9C_revS_verts (i : Fin L.m) : (S9C_revS L i).verts = L.verts := by
  ext v
  simp only [Striation.verts, Striation.allStripVerts, Striation.allAntistripVerts, Set.mem_union,
    Set.mem_iUnion]
  constructor
  · rintro (⟨k, hk⟩ | ⟨j, hj⟩)
    · exact Or.inl ⟨k, (S9C_revS_sv i k v).mp hk⟩
    · exact Or.inr ⟨j, hj⟩
  · rintro (⟨k, hk⟩ | ⟨j, hj⟩)
    · exact Or.inl ⟨k, (S9C_revS_sv i k v).mpr hk⟩
    · exact Or.inr ⟨j, hj⟩
theorem S9C_par_swapAB {A C B X Z Y : Set V} :
    IsParallel G B C A X Z Y ↔ IsParallel G A C B Y Z X := by
  constructor <;> rintro ⟨a, b, c, d⟩ <;> exact ⟨b, a, d, c⟩
theorem S9C_revS_par (i k : Fin L.m) (j : Fin L.n) :
    (S9C_revS L i).Par G k j ↔ (k = i ∧ L.CoPar G k j) ∨ (k ≠ i ∧ L.Par G k j) := by
  simp only [Striation.Par, Striation.CoPar, S9C_revS]
  split_ifs with hk
  · rw [S9C_par_swapAB]; simp [hk]
  · simp [hk]
theorem S9C_revS_copar (i k : Fin L.m) (j : Fin L.n) :
    (S9C_revS L i).CoPar G k j ↔ (k = i ∧ L.Par G k j) ∨ (k ≠ i ∧ L.CoPar G k j) := by
  simp only [Striation.Par, Striation.CoPar, S9C_revS]
  split_ifs with hk
  · rw [S9C_par_swapAB]; simp [hk]
  · simp [hk]
theorem S9C_xor4 (a b c d s t : Prop) (h : ¬((a ↔ b) ↔ (c ↔ d))) :
    ¬(((s ∧ ¬a ∨ ¬s ∧ a) ↔ (t ∧ ¬b ∨ ¬t ∧ b)) ↔ ((s ∧ ¬c ∨ ¬s ∧ c) ↔ (t ∧ ¬d ∨ ¬t ∧ d))) := by
  by_cases hs : s <;> by_cases ht : t <;>
    simp only [hs, ht, true_and, false_and, not_true_eq_false, not_false_eq_true, or_false,
      false_or, not_not] <;>
    by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> by_cases hd : d <;> simp_all
theorem S9C_twist_iff' (L : Striation V) (k k' : Fin L.m) (j j' : Fin L.n)
    (h1 : L.CoPar G k j ↔ ¬ L.Par G k j) (h2 : L.CoPar G k' j ↔ ¬ L.Par G k' j)
    (h3 : L.CoPar G k j' ↔ ¬ L.Par G k j') (h4 : L.CoPar G k' j' ↔ ¬ L.Par G k' j') :
    L.IsTwist G k k' j j' ↔
      ¬ ((L.Par G k j ↔ L.Par G k' j) ↔ (L.Par G k j' ↔ L.Par G k' j')) := by
  unfold Striation.IsTwist Striation.Agree Striation.Disagree
  rw [h1, h2, h3, h4]
  by_cases ha : L.Par G k j <;> by_cases hb : L.Par G k' j <;> by_cases hc : L.Par G k j' <;>
    by_cases hd : L.Par G k' j' <;> simp_all
theorem S9C_revS_par' (hS : IsStriation G L) (i k : Fin L.m) (j : Fin L.n) :
    (S9C_revS L i).Par G k j ↔ (k = i ∧ ¬ L.Par G k j) ∨ (¬ k = i ∧ L.Par G k j) := by
  rw [S9C_revS_par, S9C_co_iff hS]
theorem S9C_revS_co' (hS : IsStriation G L) (i k : Fin L.m) (j : Fin L.n) :
    (S9C_revS L i).CoPar G k j ↔ ¬ (S9C_revS L i).Par G k j := by
  rw [S9C_revS_par, S9C_revS_copar, S9C_co_iff hS]
  by_cases hk : k = i <;> simp [hk]
theorem S9C_revS_striation (hS : IsStriation G L) (i : Fin L.m) : IsStriation G (S9C_revS L i) := by
  obtain ⟨hst, hast, hdS, hdT, hdST, hoddS, hoddT, hm, hn, hac, hco, hpc, htw1, htw2⟩ := id hS
  have tw : ∀ k k' j j', L.IsTwist G k k' j j' → (S9C_revS L i).IsTwist G k k' j j' := by
    intro k k' j j' h
    rw [S9C_twist_iff hS] at h
    rw [S9C_twist_iff' (S9C_revS L i) k k' j j' (S9C_revS_co' hS i k j) (S9C_revS_co' hS i k' j)
      (S9C_revS_co' hS i k j') (S9C_revS_co' hS i k' j'), S9C_revS_par' hS, S9C_revS_par' hS,
      S9C_revS_par' hS, S9C_revS_par' hS]
    exact S9C_xor4 _ _ _ _ _ _ h
  refine ⟨fun k => ?_, hast, fun k k' hkk => ?_, hdT, fun k j => ?_, fun k r hr => ?_, hoddT, hm, hn,
    fun k k' hkk => ?_, hco, fun k j => ?_, fun k k' hkk => ?_, fun j j' hjj => ?_⟩
  · simp only [S9C_revS]
    split_ifs with hk
    · subst k
      obtain ⟨d1, d2, d3, n1, n2, hv⟩ := hst i
      refine ⟨d1.symm, d3, d2, n2, n1, fun v hv' => ?_⟩
      have hv'' : v ∈ L.A i ∪ L.B i ∪ L.C i := by
        rcases hv' with (h | h) | h
        · exact Or.inl (Or.inr h)
        · exact Or.inl (Or.inl h)
        · exact Or.inr h
      obtain ⟨r, hr, hvr⟩ := hv v hv''
      exact ⟨r.reverse, S9C_rung_rev hr, List.mem_reverse.mpr hvr⟩
    · exact hst k
  · exact Set.disjoint_left.mpr fun v h1 h2 =>
      Set.disjoint_left.mp (hdS k k' hkk) ((S9C_revS_sv i k v).mp h1) ((S9C_revS_sv i k' v).mp h2)
  · exact Set.disjoint_left.mpr fun v h1 h2 => Set.disjoint_left.mp (hdST k j) ((S9C_revS_sv i k v).mp h1) h2
  · simp only [S9C_revS] at hr
    split_ifs at hr with hk
    · have := hoddS k r.reverse (by subst k; simpa using S9C_rung_rev hr)
      simpa using this
    · exact hoddS k r hr
  · intro u hu v hv
    exact hac k k' hkk u ((S9C_revS_sv i k u).mp hu) v ((S9C_revS_sv i k' v).mp hv)
  · by_cases hk : k = i
    · rcases hpc k j with h | h
      · exact Or.inr ((S9C_revS_copar (G := G) i k j).mpr (Or.inl ⟨hk, h⟩))
      · exact Or.inl ((S9C_revS_par (G := G) i k j).mpr (Or.inl ⟨hk, h⟩))
    · rcases hpc k j with h | h
      · exact Or.inl ((S9C_revS_par (G := G) i k j).mpr (Or.inr ⟨hk, h⟩))
      · exact Or.inr ((S9C_revS_copar (G := G) i k j).mpr (Or.inr ⟨hk, h⟩))
  · obtain ⟨j, j', hjj, ht⟩ := htw1 k k' hkk
    exact ⟨j, j', hjj, tw k k' j j' ht⟩
  · obtain ⟨k, k', hkk, ht⟩ := htw2 j j' hjj
    exact ⟨k, k', hkk, tw k k' j j' ht⟩
end
section
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_main94 [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hL : IsMaximalStriation G L) (f : V) (hf : f ∉ L.verts)
    (hA : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → ∃ v ∈ q, ¬ G.Adj f v) :
    IsLocalForStriation G L {v | v ∈ L.verts ∧ G.Adj f v} := by
  have hS := hL.1
  refine ⟨fun v hv => hv.1, ?_, ?_, ?_⟩
  · rintro k k' ⟨u, hu⟩ ⟨u', hu'⟩
    by_contra hkk
    exact S9C_claim2 hG hEnl hOv hS f hf hA hkk hu.2 hu'.2 hu.1.2 hu'.1.2
  · intro j q hq
    obtain ⟨v, hv, hn⟩ := hA j q hq
    exact ⟨v, hv, fun h => hn h.2⟩
  · rintro u ⟨⟨-, hfu⟩, hu⟩ w ⟨⟨-, hfw⟩, hw⟩
    by_contra huw
    obtain ⟨i, hui⟩ := Set.mem_iUnion.mp hu
    obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp hw
    obtain ⟨p, hp, hup⟩ := S9C_rung_through hS i u hui
    obtain ⟨q, hq, hwq⟩ := S9C_arung_through hS j w hwj
    have hdich := S9C_len_dich hG hS hp hq
    have hoth : ∀ i', i' ≠ i → ∀ v ∈ L.stripVerts i', ¬ G.Adj f v := fun i' hi' v hv hfv =>
      S9C_claim2 hG hEnl hOv hS f hf hA (Ne.symm hi') hui hv hfu hfv
    obtain ⟨Q, hQ, hKP⟩ : ∃ Q, (Q = q ∨ Q = q.reverse) ∧ KnotPattern G p Q := by
      rcases hS.2.2.2.2.2.2.2.2.2.2.2.1 i j with h | h
      · exact ⟨q, Or.inl rfl, S9C_par_pat hS hp hq h⟩
      · exact ⟨q.reverse, Or.inr rfl, S9C_copar_pat hS hp hq h⟩
    have mQ : ∀ v, v ∈ Q ↔ v ∈ q := fun v => by rcases hQ with rfl | rfl <;> simp
    have lQ : Q.length = q.length := by rcases hQ with rfl | rfl <;> simp
    obtain ⟨a, ha⟩ := S9C_head_some hp.1.1
    obtain ⟨b, hb⟩ := S9C_last_some hp.1.1
    have iQ : IsInducedPath Gᶜ Q := by rcases hQ with rfl | rfl; exact hq.1; exact S9C_ipr hq.1
    obtain ⟨x, hx⟩ := S9C_head_some iQ.1
    obtain ⟨y, hy⟩ := S9C_last_some iQ.1
    obtain ⟨kp, kq⟩ := hKP a b x y ha hb hx hy
    have aP : a ∈ p := List.mem_of_mem_head? ha
    have bP : b ∈ p := List.mem_of_getLast? hb
    have wQ : w ∈ Q := (mQ w).mpr hwq
    have endQ : ∀ z, (z = x ∨ z = y) → (q.head? = some z ∨ q.getLast? = some z) := by
      rintro z (rfl | rfl)
      · rcases hQ with rfl | rfl
        · exact Or.inl hx
        · rw [List.head?_reverse] at hx; exact Or.inr hx
      · rcases hQ with rfl | rfl
        · exact Or.inr hy
        · rw [List.getLast?_reverse] at hy; exact Or.inl hy
    obtain ⟨e, he, hwe, hue, hea⟩ : ∃ e, (p.head? = some e ∨ p.getLast? = some e) ∧ G.Adj w e ∧
        u ≠ e ∧ ((w = x ∧ e = a) ∨ (w = y ∧ e = b)) := by
      by_cases hwx : w = x
      · subst hwx
        have h1 : G.Adj a w := (kp a aP).1.mpr rfl
        exact ⟨a, Or.inl ha, h1.symm, fun e => huw (e ▸ h1), Or.inl ⟨rfl, rfl⟩⟩
      by_cases hwy : w = y
      · subst hwy
        have h1 : G.Adj b w := (kp b bP).2.mpr rfl
        exact ⟨b, Or.inr hb, h1.symm, fun e => huw (e ▸ h1), Or.inr ⟨rfl, rfl⟩⟩
      exfalso
      have h1 : G.Adj a w := by by_contra h; exact hwy ((kq w wQ).1.mp h)
      have h2 : G.Adj b w := by by_contra h; exact hwx ((kq w wQ).2.mp h)
      rcases hdich with h | h
      · rcases S9C_len2_mem h ha hb u hup with rfl | rfl
        · exact huw h1
        · exact huw h2
      · rcases S9C_len2_mem (by omega) hx hy w wQ with h' | h'
        · exact hwx h'
        · exact hwy h'
    have hwend : q.head? = some w ∨ q.getLast? = some w := endQ w (by
      rcases hea with ⟨h, -⟩ | ⟨h, -⟩; exact Or.inl h; exact Or.inr h)
    have core1 := S9C_core hG hEnl hOv hS f hf hA hoth hp he hup hue hfu hq hwend hwe hfw
    obtain ⟨j₂, hj₂⟩ := S9C_other_j hS j
    obtain ⟨q₂, hq₂⟩ := S9C_exists_arung hS j₂
    obtain ⟨Q₂, hQ₂, hKP₂⟩ : ∃ Q₂, (Q₂ = q₂ ∨ Q₂ = q₂.reverse) ∧ KnotPattern G p Q₂ := by
      rcases hS.2.2.2.2.2.2.2.2.2.2.2.1 i j₂ with h | h
      · exact ⟨q₂, Or.inl rfl, S9C_par_pat hS hp hq₂ h⟩
      · exact ⟨q₂.reverse, Or.inr rfl, S9C_copar_pat hS hp hq₂ h⟩
    have iQ₂ : IsInducedPath Gᶜ Q₂ := by rcases hQ₂ with rfl | rfl; exact hq₂.1; exact S9C_ipr hq₂.1
    obtain ⟨x₂, hx₂⟩ := S9C_head_some iQ₂.1
    obtain ⟨y₂, hy₂⟩ := S9C_last_some iQ₂.1
    obtain ⟨kp₂, -⟩ := hKP₂ a b x₂ y₂ ha hb hx₂ hy₂
    obtain ⟨w₂, hw₂end, hw₂e, hw₂T⟩ : ∃ w₂, (q₂.head? = some w₂ ∨ q₂.getLast? = some w₂) ∧
        G.Adj w₂ e ∧ w₂ ∈ L.antistripVerts j₂ := by
      have ends2 : ∀ z, (z = x₂ ∨ z = y₂) → (q₂.head? = some z ∨ q₂.getLast? = some z) := by
        rintro z (rfl | rfl)
        · rcases hQ₂ with rfl | rfl
          · exact Or.inl hx₂
          · rw [List.head?_reverse] at hx₂; exact Or.inr hx₂
        · rcases hQ₂ with rfl | rfl
          · exact Or.inr hy₂
          · rw [List.getLast?_reverse] at hy₂; exact Or.inl hy₂
      have memT : ∀ z, (q₂.head? = some z ∨ q₂.getLast? = some z) → z ∈ L.antistripVerts j₂ := by
        rintro z (h | h)
        · exact S9C_rung_astrip hS hq₂ (List.mem_of_mem_head? h)
        · exact S9C_rung_astrip hS hq₂ (List.mem_of_getLast? h)
      rcases hea with ⟨-, rfl⟩ | ⟨-, rfl⟩
      · exact ⟨x₂, ends2 x₂ (Or.inl rfl), ((kp₂ e aP).1.mpr rfl).symm, memT x₂ (ends2 x₂ (Or.inl rfl))⟩
      · exact ⟨y₂, ends2 y₂ (Or.inr rfl), ((kp₂ e bP).2.mpr rfl).symm, memT y₂ (ends2 y₂ (Or.inr rfl))⟩
    have hfw₂ : G.Adj f w₂ := (core1 j₂ hj₂ w₂ hw₂T).mpr hw₂e.symm
    have core2 := S9C_core hG hEnl hOv hS f hf hA hoth hp he hup hue hfu hq₂ hw₂end hw₂e hfw₂
    have hmim : ∀ j', ∀ v ∈ L.antistripVerts j', (G.Adj f v ↔ G.Adj e v) := by
      intro j' v hv
      by_cases h : j' = j₂
      · subst h; exact core1 j' hj₂ v hv
      · exact core2 j' h v hv
    obtain ⟨a', b', ha', hb', haA, hbB, -⟩ := S9C_rung_ends hp
    rcases he with he | he
    · rw [ha'] at he; cases he
      have hS' := S9C_extA hG hS i f hf hoth e haA hmim p hp u hup
        (by rw [ha']; intro h; exact hue (Option.some.inj h).symm) hfu
      apply hL.2 _ hS'
      rw [S9C_addA_verts]; exact Set.ssubset_insert hf
    · rw [hb'] at he; cases he
      have hS'' := S9C_revS_striation hS i
      have hf' : f ∉ (S9C_revS L i).verts := by rw [S9C_revS_verts]; exact hf
      have hoth' : ∀ i', i' ≠ i → ∀ v ∈ (S9C_revS L i).stripVerts i', ¬ G.Adj f v :=
        fun i' hi' v hv => hoth i' hi' v ((S9C_revS_sv i i' v).mp hv)
      have heA : e ∈ (S9C_revS L i).A i := by
        show e ∈ (if i = i then L.B i else L.A i); rw [if_pos rfl]; exact hbB
      have hp' : IsRung G ((S9C_revS L i).A i) ((S9C_revS L i).C i) ((S9C_revS L i).B i) p.reverse := by
        show IsRung G (if i = i then L.B i else L.A i) (L.C i) (if i = i then L.A i else L.B i) p.reverse
        rw [if_pos rfl, if_pos rfl]; exact S9C_rung_rev hp
      have hS3 := S9C_extA (L := S9C_revS L i) hG hS'' i f hf' hoth' e heA hmim p.reverse hp' u
        (List.mem_reverse.mpr hup)
        (by rw [List.head?_reverse, hb']; intro h; exact hue (Option.some.inj h).symm) hfu
      apply hL.2 _ hS3
      have hvv := S9C_addA_verts (L := S9C_revS L i) i f
      rw [hvv, S9C_revS_verts]; exact Set.ssubset_insert hf
end
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L) (f : V) (hf : f ∉ L.verts) :
    IsLocalForStriation G L {v | v ∈ L.verts ∧ G.Adj f v} ∨
      ResolvesStriation G L {v | v ∈ L.verts ∧ G.Adj f v} := by
  by_cases hA : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → ∃ v ∈ q, ¬ G.Adj f v
  · exact Or.inl (S9C_main94 hG hEnl hOv hL f hf hA)
  · right
    push Not at hA
    obtain ⟨j0, q0, hq0, hall⟩ := hA
    have hG' : IsBerge Gᶜ := ⟨hG.2, by rw [compl_compl]; exact hG.1⟩
    have hEnl' : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ ∧
        ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜᶜ :=
      ⟨hEnl.2, by rw [compl_compl]; exact hEnl.1⟩
    have hOv' : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ ∧
        ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜᶜ :=
      ⟨hOv.2, by rw [compl_compl]; exact hOv.1⟩
    have hL' := S9w_swap_maximal G L hL
    have hf' : f ∉ L.swap.verts := by rw [S9w_verts_swap]; exact hf
    have hA' : ∀ j q, IsRung Gᶜᶜ (L.swap.X j) (L.swap.Z j) (L.swap.Y j) q → ∃ v ∈ q, ¬ Gᶜ.Adj f v := by
      intro j q hq
      rw [compl_compl] at hq
      by_contra hc
      push Not at hc
      exact S9C_claim1 hG hL.1 f hf (p := q) (i := j) hq hq0 (fun v hv => (hc v hv).2) hall
    have key := S9C_main94 hG' hEnl' hOv' hL' f hf' hA'
    have hset : L.verts \ {v | v ∈ L.verts ∧ G.Adj f v} = {v | v ∈ L.swap.verts ∧ Gᶜ.Adj f v} := by
      ext v
      simp only [Set.mem_diff, Set.mem_setOf_eq, S9w_verts_swap, SimpleGraph.compl_adj]
      constructor
      · rintro ⟨hv, hn⟩; exact ⟨hv, fun e => hf (e ▸ hv), fun h => hn ⟨hv, h⟩⟩
      · rintro ⟨hv, -, hn⟩; exact ⟨hv, fun h => hn h.2⟩
    unfold ResolvesStriation
    rw [hset]
    exact key
