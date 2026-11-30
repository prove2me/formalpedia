-- Prove2me | solution 1 for SPGT.S9C.striation_claim2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T11:59:41.469282+00:00
-- url     : https://prove2.me/submissions/f6a930a9-7af6-40d2-9373-717de95677db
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
section N2
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_conn_ip {f : List V} (hf : IsInducedPath G f) : IsConnectedSet G {v | v ∈ f} := by
  have hpos : 0 < f.length := List.length_pos_iff.mpr hf.1
  have hstep : ∀ i (hi : i < f.length),
      (G.induce {v | v ∈ f}).Reachable ⟨f[0], List.getElem_mem _⟩ ⟨f[i], List.getElem_mem _⟩ := by
    intro i hi
    induction i with
    | zero => rfl
    | succ k ih =>
      refine (ih (by omega)).trans (SimpleGraph.Adj.reachable ?_)
      show G.Adj f[k] f[k + 1]
      have := (hf.2.2 ⟨k, by omega⟩ ⟨k + 1, hi⟩).mpr (Or.inl rfl)
      simpa using this
  intro u hu v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
  exact (hstep i hi).symm.trans (hstep j hj)
theorem S9C_knot_swap {P₁ P₂ Q₁ Q₂ : List V} (h : IsKnot G P₁ P₂ Q₁ Q₂) :
    IsKnot G P₂.reverse P₁ Q₂ Q₁.reverse := by
  obtain ⟨i1, i2, i3, i4, d1, d2, d3, l1, l2, l3, l4, e1, e2, k1, k2, k3, k4⟩ := h
  refine ⟨S9C_ipr i2, i1, i4, S9C_ipr i3, ?_, ?_, ?_, by simpa using l2, l1, l4, by simpa using l3,
    ?_, ?_, ?_, S9C_pat_rev k3, k2, by simpa using k1⟩
  · intro v hv; rw [List.mem_reverse] at hv; simp only [List.mem_reverse]
    exact ⟨fun h => (d1 v h).1 hv, (d2 v hv).2, (d2 v hv).1⟩
  · intro v hv; simp only [List.mem_reverse]; exact ⟨(d1 v hv).2.2, (d1 v hv).2.1⟩
  · intro v hv; rw [List.mem_reverse]; exact fun h => d3 v h hv
  · intro u hu v hv; rw [List.mem_reverse] at hu; exact fun h => e1 v hv u hu h.symm
  · intro u hu v hv; rw [List.mem_reverse] at hv; exact (e2 v hv u hu).symm
  · simpa using S9C_pat_rev k4
theorem S9C_genC {F : Set V}
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {R : List V} (hR : IsInducedPath G R) (hRF : ∀ v ∈ R, v ∈ F)
    (hnl : ¬ IsLocalForStriation G L (attachments G L.verts {v | v ∈ R}))
    {uB : V} (huB : ∃ f ∈ F, G.Adj uB f) (hno : ∀ v ∈ R, ¬ G.Adj v uB) : False := by
  by_cases hEq : {v | v ∈ R} = F
  · obtain ⟨f, hf, hadj⟩ := huB
    rw [← hEq] at hf
    exact hno f hf hadj.symm
  · exact hnl (hmin _ (Set.ssubset_iff_subset_ne.mpr ⟨fun v hv => hRF v hv, hEq⟩) (S9C_conn_ip hR))
theorem S9C_genO2 {F : Set V}
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {A B C D : List V} (hK : IsKnot G A B C D) (hO : KnotOutcome2 G A B C D F)
    (hAs : ∀ v ∈ A, v ∈ L.allStripVerts) (hCa : ∀ v ∈ C, v ∈ L.allAntistripVerts)
    {uB : V} (huBm : uB ∈ B) (huB : ∃ f ∈ F, G.Adj uB f) : False := by
  obtain ⟨R, a, r1, r2, ha, hR, hRF, hr1, hr2, hsame, hnoW, ⟨u₀, hu₀A, hu₀a, hr2u₀⟩, -⟩ := hO
  obtain ⟨i1, -, i3, -, -, -, -, -, -, -, -, e1, -, k1, -, -, -⟩ := hK
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨x, hx⟩ := S9C_head_some i3.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  have pat := (k1 a b x y ha hb hx hy).1
  have hxC : x ∈ C := List.mem_of_mem_head? hx
  have aA : a ∈ A := List.mem_of_mem_head? ha
  have hax : G.Adj a x := (pat a aA).1.mpr rfl
  have hu₀x : ¬ G.Adj u₀ x := fun h => hu₀a ((pat u₀ hu₀A).1.mp h)
  have hr1x : G.Adj r1 x := (hsame x (Or.inr (Or.inl hxC))).mpr hax
  have r1R : r1 ∈ R := List.mem_of_mem_head? hr1
  have r2R : r2 ∈ R := List.mem_of_getLast? hr2
  refine S9C_genC hmin hR hRF ?_ huB ?_
  · intro hloc
    exact hu₀x (hloc.2.2.2 u₀ ⟨⟨Or.inl (hAs u₀ hu₀A), r2, r2R, hr2u₀.symm⟩, hAs u₀ hu₀A⟩ x
      ⟨⟨Or.inr (hCa x hxC), r1, r1R, hr1x.symm⟩, hCa x hxC⟩)
  · intro v hv hadj
    by_cases hv1 : v = r1
    · subst hv1; exact e1 a aA uB huBm ((hsame uB (Or.inl huBm)).mp hadj)
    · exact hnoW v hv hv1 uB (Or.inl huBm) hadj
theorem S9C_genO3 {F : Set V}
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {A B C D : List V} (hK : IsKnot G A B C D) (hO : KnotOutcome3 G A B C D F)
    (hCq : ∃ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q ∧ ∀ v ∈ q, v ∈ C ∧ v ∈ L.verts)
    {uB : V} (huBm : uB ∈ B) (huB : ∃ f ∈ F, G.Adj uB f) : False := by
  obtain ⟨R, a, b, r1, r2, ha, hb, hR, -, hRF, hr1, hr2, hs1, hs2, hint, -⟩ := hO
  obtain ⟨-, -, i3, -, -, -, -, -, -, l3, -, e1, -, k1, -, -, -⟩ := hK
  obtain ⟨x, hx⟩ := S9C_head_some i3.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  have pat := (k1 a b x y ha hb hx hy).2
  have hxy : x ≠ y := S9C_ends_ne i3 l3 hx hy
  have aA : a ∈ A := List.mem_of_mem_head? ha
  have bA : b ∈ A := List.mem_of_getLast? hb
  have r1R : r1 ∈ R := List.mem_of_mem_head? hr1
  have r2R : r2 ∈ R := List.mem_of_getLast? hr2
  have cover : ∀ w ∈ C, G.Adj r1 w ∨ G.Adj r2 w := by
    intro w hw
    by_cases h1 : G.Adj a w
    · exact Or.inl ((hs1 w (Or.inr (Or.inl hw))).mpr h1)
    · by_cases h2 : G.Adj b w
      · exact Or.inr ((hs2 w (Or.inr (Or.inl hw))).mpr h2)
      · exact absurd (((pat w hw).2.mp h2).symm.trans ((pat w hw).1.mp h1)) hxy
  refine S9C_genC hmin hR hRF ?_ huB ?_
  · intro hloc
    obtain ⟨j, q, hq, hqC⟩ := hCq
    obtain ⟨v, hv, hvn⟩ := hloc.2.2.1 j q hq
    apply hvn
    refine ⟨(hqC v hv).2, ?_⟩
    rcases cover v (hqC v hv).1 with h | h
    · exact ⟨r1, r1R, h.symm⟩
    · exact ⟨r2, r2R, h.symm⟩
  · intro v hv hadj
    by_cases hv1 : v = r1
    · subst hv1; exact e1 a aA uB huBm ((hs1 uB (Or.inl huBm)).mp hadj)
    · by_cases hv2 : v = r2
      · subst hv2; exact e1 b bA uB huBm ((hs2 uB (Or.inl huBm)).mp hadj)
      · exact hint v hv hv1 hv2 uB (Or.inl huBm) hadj
theorem S9C_genO4 {F : Set V} {A B C D : List V} (hK : IsKnot G A B C D) (hO : KnotOutcome4 G A B C D F) :
    ∃ g ∈ F, ∃ v ∈ A, ∃ v' ∈ B, G.Adj g v ∧ G.Adj g v' := by
  obtain ⟨x, y, hx, hy, g, hg, hsame, -⟩ := hO
  obtain ⟨i1, i2, -, -, -, -, -, -, -, -, -, -, -, k1, -, k3, -⟩ := hK
  obtain ⟨a, ha⟩ := S9C_head_some i1.1
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨a', ha'⟩ := S9C_head_some i2.1
  obtain ⟨b', hb'⟩ := S9C_last_some i2.1
  have aA : a ∈ A := List.mem_of_mem_head? ha
  have aB : a' ∈ B := List.mem_of_mem_head? ha'
  have h1 : G.Adj a x := ((k1 a b x y ha hb hx hy).1 a aA).1.mpr rfl
  have h2 : G.Adj a' x := ((k3 a' b' x y ha' hb' hx hy).1 a' aB).1.mpr rfl
  exact ⟨g, hg, a, aA, a', aB, (hsame a (Or.inl aA)).mpr h1.symm, (hsame a' (Or.inr (Or.inl aB))).mpr h2.symm⟩
end N2
theorem solution {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (F : Set V) (hFdisj : Disjoint F L.verts) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hFloc : ∀ f ∈ F, IsLocalForStriation G L {v | v ∈ L.verts ∧ G.Adj f v})
    (hnl : ¬ IsLocalForStriation G L (attachments G L.verts F))
    (hmin : ∀ F' : Set V, F' ⊂ F → StrongPerfectGraph.Main.IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F')) :
    (∀ i i' : Fin L.m, (attachments G L.verts F ∩ L.stripVerts i).Nonempty →
      (attachments G L.verts F ∩ L.stripVerts i').Nonempty → i = i')
  := by
  rintro i i' ⟨u, ⟨-, f, hf, hfu⟩, hui⟩ ⟨u', ⟨-, f', hf', hfu'⟩, hui'⟩
  by_contra hii
  have hS := hL.1
  have j : Fin L.n := ⟨0, by have := hS.2.2.2.2.2.2.2.2.1; omega⟩
  obtain ⟨j', -, ht⟩ := S9C_exists_twist_j hS hii j
  have hjj : j ≠ j' := by
    intro e; subst e
    rw [S9C_twist_iff hS] at ht; exact ht (Iff.rfl)
  obtain ⟨p, hp, hup⟩ := S9C_rung_through hS i u hui
  obtain ⟨p', hp', hup'⟩ := S9C_rung_through hS i' u' hui'
  obtain ⟨q, hq⟩ := S9C_exists_arung hS j
  obtain ⟨q', hq'⟩ := S9C_exists_arung hS j'
  obtain ⟨P₂, Q₁, Q₂, h2, h3, h4, hK⟩ := S9C_knot hS hii hjj ht hp hp' hq hq'
  have m2 : ∀ v, v ∈ P₂ ↔ v ∈ p' := fun v => by rcases h2 with rfl | rfl <;> simp
  have m3 : ∀ v, v ∈ Q₁ ↔ v ∈ q := fun v => by rcases h3 with rfl | rfl <;> simp
  have m4 : ∀ v, v ∈ Q₂ ↔ v ∈ q' := fun v => by rcases h4 with rfl | rfl <;> simp
  have hpS : ∀ v ∈ p, v ∈ L.allStripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨i, S9C_rung_strip hS hp hv⟩
  have hP2S : ∀ v ∈ P₂, v ∈ L.allStripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨i', S9C_rung_strip hS hp' ((m2 v).mp hv)⟩
  have hQ1A : ∀ v ∈ Q₁, v ∈ L.allAntistripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨j, S9C_rung_astrip hS hq ((m3 v).mp hv)⟩
  have hQ2A : ∀ v ∈ Q₂, v ∈ L.allAntistripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨j', S9C_rung_astrip hS hq' ((m4 v).mp hv)⟩
  have hKL : ∀ v ∈ knotVerts p P₂ Q₁ Q₂, v ∈ L.verts := by
    rintro v (h | h | h | h)
    · exact Or.inl (hpS v h)
    · exact Or.inl (hP2S v h)
    · exact Or.inr (hQ1A v h)
    · exact Or.inr (hQ2A v h)
  have hFK : Disjoint F (knotVerts p P₂ Q₁ Q₂) :=
    Set.disjoint_left.mpr fun v hv hvK => Set.disjoint_left.mp hFdisj hv (hKL v hvK)
  have up2 : u' ∈ P₂ := (m2 u').mpr hup'
  have hnlK : ¬ IsLocalForKnot G p P₂ Q₁ Q₂ (attachments G (knotVerts p P₂ Q₁ Q₂) F) := by
    intro hloc
    rcases hloc.2.1 with h | h
    · exact h u hup ⟨Or.inl hup, f, hf, hfu⟩
    · exact h u' up2 ⟨Or.inr (Or.inl up2), f', hf', hfu'⟩
  have two : ∀ g ∈ F, ∀ v ∈ p, ∀ v' ∈ P₂, G.Adj g v → G.Adj g v' → False := by
    intro g hg v hv v' hv' h1 h2
    exact hii ((hFloc g hg).2.1 i i' ⟨v, ⟨Or.inl (hpS v hv), h1⟩, S9C_rung_strip hS hp hv⟩
      ⟨v', ⟨Or.inl (hP2S v' hv'), h2⟩, S9C_rung_strip hS hp' ((m2 v').mp hv')⟩)
  have hrev := S9C_knot_rev hK
  have hsw := S9C_knot_swap hK
  have hsw' : IsKnot G P₂ p.reverse Q₂.reverse Q₁ := by
    have := S9C_knot_rev hsw; simpa using this
  have hqv : ∀ (jj : Fin L.n) (qq : List V), IsRung Gᶜ (L.X jj) (L.Z jj) (L.Y jj) qq → ∀ v ∈ qq,
      v ∈ L.verts := fun jj qq hqq v hv => S9C_av jj (S9C_rung_astrip hS hqq hv)
  rcases StrongPerfectGraph.DoubleSplit.knot_attachments G hG p P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFK hnlK with
    ⟨g, hg, hres⟩ | h2 | h3 | h4
  · obtain ⟨-, -, hn1, hn2, -⟩ := hres
    simp only [not_forall] at hn1 hn2
    obtain ⟨v, hv, hvn⟩ := hn1
    obtain ⟨v', hv', hv'n⟩ := hn2
    refine two g hg v hv v' hv' ?_ ?_
    · by_contra h; exact hvn ⟨Or.inl hv, fun hh => h hh.2⟩
    · by_contra h; exact hv'n ⟨Or.inr (Or.inl hv'), fun hh => h hh.2⟩
  · rcases h2 with h | h | h | h
    · exact S9C_genO2 hmin hK h hpS hQ1A up2 ⟨f', hf', hfu'⟩
    · exact S9C_genO2 hmin hrev h (fun v hv => hpS v (List.mem_reverse.mp hv))
        (fun v hv => hQ1A v (List.mem_reverse.mp hv)) (List.mem_reverse.mpr up2) ⟨f', hf', hfu'⟩
    · exact S9C_genO2 hmin hsw h (fun v hv => hP2S v (List.mem_reverse.mp hv)) hQ2A hup ⟨f, hf, hfu⟩
    · exact S9C_genO2 hmin hsw' h hP2S (fun v hv => hQ2A v (List.mem_reverse.mp hv))
        (List.mem_reverse.mpr hup) ⟨f, hf, hfu⟩
  · rcases h3 with h | h | h | h
    · exact S9C_genO3 hmin hK h ⟨j, q, hq, fun v hv => ⟨(m3 v).mpr hv, hqv j q hq v hv⟩⟩ up2 ⟨f', hf', hfu'⟩
    · exact S9C_genO3 hmin hrev h
        ⟨j, q, hq, fun v hv => ⟨List.mem_reverse.mpr ((m3 v).mpr hv), hqv j q hq v hv⟩⟩
        (List.mem_reverse.mpr up2) ⟨f', hf', hfu'⟩
    · exact S9C_genO3 hmin hsw h ⟨j', q', hq', fun v hv => ⟨(m4 v).mpr hv, hqv j' q' hq' v hv⟩⟩
        hup ⟨f, hf, hfu⟩
    · exact S9C_genO3 hmin hsw' h
        ⟨j', q', hq', fun v hv => ⟨List.mem_reverse.mpr ((m4 v).mpr hv), hqv j' q' hq' v hv⟩⟩
        (List.mem_reverse.mpr hup) ⟨f, hf, hfu⟩
  · rcases h4 with h | h | h | h
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4 hK h
      exact two g hg v hv v' hv' a1 a2
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4 hrev h
      exact two g hg v (List.mem_reverse.mp hv) v' (List.mem_reverse.mp hv') a1 a2
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4 hsw h
      exact two g hg v' hv' v (List.mem_reverse.mp hv) a2 a1
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4 hsw' h
      exact two g hg v' (List.mem_reverse.mp hv') v hv a2 a1
