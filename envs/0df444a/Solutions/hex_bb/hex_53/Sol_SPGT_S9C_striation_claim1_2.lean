-- Prove2me | solution 2 for SPGT.S9C.striation_claim1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:46:52.191061+00:00
-- url     : https://prove2.me/submissions/61e56bda-ecd3-49d2-a00a-3786e3dbe609

import Mathlib
import Definitions.hex_91.hex_d8.Def_SPGT_RRLib
import Definitions.hex_ee.hex_a6.Def_SPGT_S13ELib2
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_b7.hex_a0.Def_StrongPerfectGraph_LineGraph_Appears
import Definitions.hex_a5.hex_3a.Def_StrongPerfectGraph_LineGraph_IsOvershadowed
import Definitions.hex_64.hex_1b.Def_StrongPerfectGraph_DoubleSplit_IsKnot
import Definitions.hex_f0.hex_4a.Def_StrongPerfectGraph_DoubleSplit_KnotOutcomes
import Definitions.hex_9a.hex_e9.Def_StrongPerfectGraph_DoubleSplit_IsStriation
import Theorems.hex_64.hex_5b.Thm_StrongPerfectGraph_DoubleSplit_knot_odd_lengths
import Definitions.hex_7e.hex_93.Def_SPGT_S9D_KnotOutcome4b
import Theorems.hex_b3.hex_72.Thm_SPGT_S9D_knot_attachments_b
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
section N2
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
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
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
def S9E_add {V : Type*} (L : Striation V) (i : Fin L.m) (A' C' B' : Set V) : Striation V :=
  ⟨L.m, L.n, fun k => if k = i then L.A k ∪ A' else L.A k, fun k => if k = i then L.C k ∪ C' else L.C k,
    fun k => if k = i then L.B k ∪ B' else L.B k, L.X, L.Z, L.Y⟩
section S9E
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9E_rung_odd [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L) (i : Fin L.m)
    (A₂ C₂ B₂ : Set V)
    (hA : ∀ v ∈ A₂, ∃ a ∈ L.A i, ∀ j, ∀ w ∈ L.antistripVerts j, (G.Adj v w ↔ G.Adj a w))
    (hB : ∀ v ∈ B₂, ∃ b ∈ L.B i, ∀ j, ∀ w ∈ L.antistripVerts j, (G.Adj v w ↔ G.Adj b w))
    (hC : ∀ v ∈ C₂, v ∈ L.C i ∨ ∀ j, ∀ w ∈ L.antistripVerts j, ¬ G.Adj v w)
    (hT : ∀ v, v ∈ A₂ ∨ v ∈ C₂ ∨ v ∈ B₂ → ∀ j, v ∉ L.antistripVerts j)
    (hAB : Disjoint A₂ B₂) (r : List V) (hr : IsRung G A₂ C₂ B₂ r) : Odd (r.length - 1) := by
  obtain ⟨a, b, ha, hb, haA, hbB, hAr, hBr, hCr⟩ := S9C_rung_ends hr
  have hlen := S9C_rung_len hAB hr
  obtain ⟨r', rfl⟩ : ∃ r', r = a :: r' := by
    cases r with
    | nil => simp at ha
    | cons x t => simp at ha; exact ⟨t, by rw [ha]⟩
  have hr' : r' ≠ [] := by rintro rfl; simp at hlen
  obtain ⟨ipr', hadj⟩ := S9C_cons_ip hr.1 hr'
  have anr' : a ∉ r' := (List.nodup_cons.mp hr.1.2.1).1
  have hl : (a :: r').getLast? = r'.getLast? := by
    cases r' with
    | nil => exact absurd rfl hr'
    | cons x t => simp
  have r'CB : ∀ v ∈ r', (v ∈ B₂ ↔ r'.getLast? = some v) ∧ (v ∉ B₂ → v ∈ C₂) := by
    intro v hv
    have hvr : v ∈ a :: r' := List.mem_cons_of_mem a hv
    have hva : v ≠ a := fun e => anr' (e ▸ hv)
    refine ⟨?_, fun hn => hCr v hvr hva (fun e => hn ((hBr v hvr).mpr e))⟩
    rw [hBr v hvr, ← hl, hb, Option.some.injEq]; exact eq_comm
  obtain ⟨a0, ha0, hmima⟩ := hA a haA
  obtain ⟨j₁, j₂, hj⟩ : ∃ j₁ j₂ : Fin L.n, j₁ ≠ j₂ := by
    have := hS.2.2.2.2.2.2.2.2.1
    exact ⟨⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff]⟩
  obtain ⟨x, y, hx, hy, hax, hay, hx1, hy1, hy2⟩ := S9C_nearfar hS i (j₁ := j₁) (j₂ := j₂) ha0
  have r'T : ∀ v ∈ r', ∀ j, v ∉ L.antistripVerts j := by
    intro v hv
    have hvr : v ∈ a :: r' := List.mem_cons_of_mem a hv
    by_cases hvB : v ∈ B₂
    · exact hT v (Or.inr (Or.inr hvB))
    · exact hT v (Or.inr (Or.inl ((r'CB v hv).2 hvB)))
  have yr : ∀ v ∈ r', (G.Adj y v ↔ r'.getLast? = some v) := by
    intro v hv
    rw [← (r'CB v hv).1]
    constructor
    · intro h; by_contra hn
      rcases hC v ((r'CB v hv).2 hn) with hc | hc
      · exact hy2 v hc h
      · exact hc j₂ y hy h.symm
    · intro hvB
      obtain ⟨b0, hb0, hm⟩ := hB v hvB
      exact ((hm j₂ y hy).mpr (hy1 b0 hb0).symm).symm
  have xr : ∀ v ∈ r', ¬ G.Adj x v := by
    intro v hv h
    by_cases hvB : v ∈ B₂
    · obtain ⟨b0, hb0, hm⟩ := hB v hvB
      exact hx1 b0 (Or.inl hb0) ((hm j₁ x hx).mp h.symm).symm
    · rcases hC v ((r'CB v hv).2 hvB) with hc | hc
      · exact hx1 v (Or.inr hc) h
      · exact hc j₁ x hx h.symm
  have hev := S9C_hole3 (H := G) hG.1 r' ipr' a y x anr'
    (fun h => r'T y h j₂ hy) (fun h => r'T x h j₁ hx)
    (fun e => hT a (Or.inl haA) j₂ (e ▸ hy)) (fun e => hT a (Or.inl haA) j₁ (e ▸ hx))
    (fun e => Set.disjoint_left.mp (hS.2.2.2.1 j₂ j₁ (Ne.symm hj)) hy (e ▸ hx))
    hadj yr xr ((hmima j₁ x hx).mpr hax).symm
    (hS.2.2.2.2.2.2.2.2.2.2.1 j₁ j₂ hj x hx y hy)
    (fun h => hay ((hmima j₂ y hy).mp h))
  simp only [List.length_cons, Nat.add_sub_cancel]
  obtain ⟨t, ht⟩ := hev
  exact ⟨t - 2, by omega⟩
theorem S9E_add_sv (i : Fin L.m) (A' C' B' : Set V) (k : Fin L.m) (v : V) :
    v ∈ (S9E_add L i A' C' B').stripVerts k ↔
      v ∈ L.stripVerts k ∨ (k = i ∧ (v ∈ A' ∨ v ∈ C' ∨ v ∈ B')) := by
  simp only [Striation.stripVerts, S9E_add]
  split_ifs with h
  · simp only [Set.mem_union]; tauto
  · simp only [Set.mem_union]; tauto
theorem S9E_add_verts (i : Fin L.m) (A' C' B' : Set V) :
    (S9E_add L i A' C' B').verts = L.verts ∪ (A' ∪ C' ∪ B') := by
  ext v
  simp only [Striation.verts, Striation.allStripVerts, Striation.allAntistripVerts, Set.mem_union,
    Set.mem_iUnion]
  constructor
  · rintro (⟨k, hk⟩ | ⟨j, hj⟩)
    · rcases (S9E_add_sv i A' C' B' k v).mp hk with h | ⟨-, h⟩
      · exact Or.inl (Or.inl ⟨k, h⟩)
      · right; tauto
    · exact Or.inl (Or.inr ⟨j, hj⟩)
  · rintro ((⟨k, hk⟩ | ⟨j, hj⟩) | h)
    · exact Or.inl ⟨k, (S9E_add_sv i A' C' B' k v).mpr (Or.inl hk)⟩
    · exact Or.inr ⟨j, hj⟩
    · exact Or.inl ⟨i, (S9E_add_sv i A' C' B' i v).mpr (Or.inr ⟨rfl, by tauto⟩)⟩
theorem S9E_ext [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L) (i : Fin L.m)
    (A' C' B' : Set V)
    (hnew : ∀ v, v ∈ A' ∨ v ∈ C' ∨ v ∈ B' → v ∉ L.verts)
    (hAC : Disjoint A' C') (hAB : Disjoint A' B') (hBC : Disjoint B' C')
    (hoth : ∀ v, v ∈ A' ∨ v ∈ C' ∨ v ∈ B' → ∀ i', i' ≠ i → ∀ w ∈ L.stripVerts i', ¬ G.Adj v w)
    (hAm : ∀ v ∈ A', ∃ a ∈ L.A i, ∀ j, ∀ w ∈ L.antistripVerts j, (G.Adj v w ↔ G.Adj a w))
    (hBm : ∀ v ∈ B', ∃ b ∈ L.B i, ∀ j, ∀ w ∈ L.antistripVerts j, (G.Adj v w ↔ G.Adj b w))
    (hCm : ∀ v ∈ C', ∀ j, ∀ w ∈ L.antistripVerts j, ¬ G.Adj v w)
    (hrung : ∀ v, v ∈ A' ∨ v ∈ C' ∨ v ∈ B' →
      ∃ r, IsRung G (L.A i ∪ A') (L.C i ∪ C') (L.B i ∪ B') r ∧ v ∈ r) :
    IsStriation G (S9E_add L i A' C' B') := by
  obtain ⟨hst, hast, hdS, hdT, hdST, hoddS, hoddT, hm, hn, hac, hco, hpc, htw1, htw2⟩ := id hS
  have nS : ∀ v, v ∈ A' ∨ v ∈ C' ∨ v ∈ B' → ∀ k, v ∉ L.stripVerts k := fun v hv k h =>
    hnew v hv (S9C_sv k h)
  have nT : ∀ v, v ∈ A' ∨ v ∈ C' ∨ v ∈ B' → ∀ j, v ∉ L.antistripVerts j := fun v hv j h =>
    hnew v hv (S9C_av j h)
  have hAm' : ∀ v ∈ L.A i ∪ A', ∃ a ∈ L.A i, ∀ j, ∀ w ∈ L.antistripVerts j, (G.Adj v w ↔ G.Adj a w) := by
    rintro v (h | h)
    · exact ⟨v, h, fun _ _ _ => Iff.rfl⟩
    · exact hAm v h
  have hBm' : ∀ v ∈ L.B i ∪ B', ∃ b ∈ L.B i, ∀ j, ∀ w ∈ L.antistripVerts j, (G.Adj v w ↔ G.Adj b w) := by
    rintro v (h | h)
    · exact ⟨v, h, fun _ _ _ => Iff.rfl⟩
    · exact hBm v h
  have parX : ∀ (j : Fin L.n) (X Y : Set V), (X ⊆ L.antistripVerts j) → (Y ⊆ L.antistripVerts j) →
      IsParallel G (L.A i) (L.C i) (L.B i) X (L.Z j) Y →
      IsParallel G (L.A i ∪ A') (L.C i ∪ C') (L.B i ∪ B') X (L.Z j) Y := by
    intro j X Y hX hY h
    obtain ⟨c1, c2, c3, c4⟩ := h
    have hZ : L.Z j ⊆ L.antistripVerts j := fun v hv => Or.inl (Or.inr hv)
    refine ⟨fun w hw v hv => ?_, fun w hw v hv => ?_, fun v hv w hw => ?_, fun v hv w hw => ?_⟩
    · obtain ⟨a, ha, hm⟩ := hAm' w hw
      have hvT : v ∈ L.antistripVerts j := by rcases hv with hv | hv; exact hX hv; exact hZ hv
      exact (hm j v hvT).mpr (c1 a ha v hv)
    · obtain ⟨b, hb, hm⟩ := hBm' w hw
      have hvT : v ∈ L.antistripVerts j := by rcases hv with hv | hv; exact hY hv; exact hZ hv
      exact (hm j v hvT).mpr (c2 b hb v hv)
    · rcases hw with hw | hw
      · obtain ⟨b, hb, hm⟩ := hBm' w hw
        exact fun h' => c3 v hv b (Or.inl hb) ((hm j v (hX hv)).mp h'.symm).symm
      · rcases hw with hw | hw
        · exact c3 v hv w (Or.inr hw)
        · exact fun h' => hCm w hw j v (hX hv) h'.symm
    · rcases hw with hw | hw
      · obtain ⟨a, ha, hm⟩ := hAm' w hw
        exact fun h' => c4 v hv a (Or.inl ha) ((hm j v (hY hv)).mp h'.symm).symm
      · rcases hw with hw | hw
        · exact c4 v hv w (Or.inr hw)
        · exact fun h' => hCm w hw j v (hY hv) h'.symm
  have hXs : ∀ j, L.X j ⊆ L.antistripVerts j := fun j v hv => Or.inl (Or.inl hv)
  have hYs : ∀ j, L.Y j ⊆ L.antistripVerts j := fun j v hv => Or.inr hv
  have parP : ∀ k j, L.Par G k j → (S9E_add L i A' C' B').Par G k j := by
    intro k j h
    show IsParallel G (if k = i then L.A k ∪ A' else L.A k) (if k = i then L.C k ∪ C' else L.C k)
      (if k = i then L.B k ∪ B' else L.B k) (L.X j) (L.Z j) (L.Y j)
    split_ifs with hk
    · subst hk; exact parX j _ _ (hXs j) (hYs j) h
    · exact h
  have parC : ∀ k j, L.CoPar G k j → (S9E_add L i A' C' B').CoPar G k j := by
    intro k j h
    show IsParallel G (if k = i then L.A k ∪ A' else L.A k) (if k = i then L.C k ∪ C' else L.C k)
      (if k = i then L.B k ∪ B' else L.B k) (L.Y j) (L.Z j) (L.X j)
    split_ifs with hk
    · subst hk; exact parX j _ _ (hYs j) (hXs j) h
    · exact h
  have twist : ∀ k k' j j', L.IsTwist G k k' j j' → (S9E_add L i A' C' B').IsTwist G k k' j j' := by
    intro k k' j j' h
    exact S9C_bmono _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (parP k j) (parP k' j) (parP k j') (parP k' j')
      (parC k j) (parC k' j) (parC k j') (parC k' j') h
  have oldS : ∀ v ∈ L.stripVerts i, ¬ (v ∈ A' ∨ v ∈ C' ∨ v ∈ B') := fun v hv h => nS v h i hv
  refine ⟨fun k => ?_, hast, fun k k' hkk => ?_, hdT, fun k j => ?_, fun k r hr => ?_, hoddT, hm, hn,
    fun k k' hkk => ?_, hco, fun k j => ?_, fun k k' hkk => ?_, fun j j' hjj => ?_⟩
  · simp only [S9E_add]
    split_ifs with hk
    · subst k
      obtain ⟨d1, d2, d3, n1, n2, hvr0⟩ := hst i
      refine ⟨?_, ?_, ?_, n1.mono Set.subset_union_left, n2.mono Set.subset_union_left, fun v hv => ?_⟩
      · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Set.disjoint_left.mp d1 h1 h2
        · exact nS v (Or.inr (Or.inr h2)) i (Or.inl (Or.inl h1))
        · exact nS v (Or.inl h1) i (Or.inr h2)
        · exact Set.disjoint_left.mp hAB h1 h2
      · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Set.disjoint_left.mp d2 h1 h2
        · exact nS v (Or.inr (Or.inl h2)) i (Or.inl (Or.inl h1))
        · exact nS v (Or.inl h1) i (Or.inl (Or.inr h2))
        · exact Set.disjoint_left.mp hAC h1 h2
      · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Set.disjoint_left.mp d3 h1 h2
        · exact nS v (Or.inr (Or.inl h2)) i (Or.inr h1)
        · exact nS v (Or.inr (Or.inr h1)) i (Or.inl (Or.inr h2))
        · exact Set.disjoint_left.mp hBC h1 h2
      · by_cases hnv : v ∈ A' ∨ v ∈ C' ∨ v ∈ B'
        · exact hrung v hnv
        · have hv' : v ∈ L.A i ∪ L.B i ∪ L.C i := by
            rcases hv with (h | h) | h
            · exact Or.inl (Or.inl (h.resolve_right (fun h' => hnv (Or.inl h'))))
            · exact Or.inl (Or.inr (h.resolve_right (fun h' => hnv (Or.inr (Or.inr h')))))
            · exact Or.inr (h.resolve_right (fun h' => hnv (Or.inr (Or.inl h'))))
          obtain ⟨r, hr, hvr⟩ := hvr0 v hv'
          obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := hr
          have hrS : ∀ w ∈ r, w ∈ L.stripVerts i := fun w hw =>
            S9C_rung_mem ⟨hp, a, b, ha, hb, hA, hB, hC⟩ w hw
          refine ⟨r, ⟨hp, a, b, ha, hb, fun w hw => ?_, fun w hw => ?_, fun w hw h1 h2 => ?_⟩, hvr⟩
          · rw [← hA w hw]
            exact ⟨fun h => h.resolve_right (fun h' => oldS w (hrS w hw) (Or.inl h')), fun h => Or.inl h⟩
          · rw [← hB w hw]
            exact ⟨fun h => h.resolve_right (fun h' => oldS w (hrS w hw) (Or.inr (Or.inr h'))),
              fun h => Or.inl h⟩
          · exact Or.inl (hC w hw h1 h2)
    · exact hst k
  · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rcases (S9E_add_sv i A' C' B' k v).mp h1 with h1 | ⟨hk, h1'⟩ <;>
      rcases (S9E_add_sv i A' C' B' k' v).mp h2 with h2 | ⟨hk', h2'⟩
    · exact Set.disjoint_left.mp (hdS k k' hkk) h1 h2
    · exact nS v h2' k h1
    · exact nS v h1' k' h2
    · exact hkk (hk.trans hk'.symm)
  · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rcases (S9E_add_sv i A' C' B' k v).mp h1 with h1 | ⟨-, h1'⟩
    · exact Set.disjoint_left.mp (hdST k j) h1 h2
    · exact nT v h1' j h2
  · simp only [S9E_add] at hr
    split_ifs at hr with hk
    · subst k
      refine S9E_rung_odd hG hS i _ _ _ hAm' hBm' (fun v hv => ?_) (fun v hv j hj => ?_) ?_ r hr
      · rcases hv with hv | hv
        · exact Or.inl hv
        · exact Or.inr (hCm v hv)
      · rcases hv with (hv | hv) | (hv | hv) | (hv | hv)
        · exact Set.disjoint_left.mp (hdST i j) (Or.inl (Or.inl hv)) hj
        · exact nT v (Or.inl hv) j hj
        · exact Set.disjoint_left.mp (hdST i j) (Or.inl (Or.inr hv)) hj
        · exact nT v (Or.inr (Or.inl hv)) j hj
        · exact Set.disjoint_left.mp (hdST i j) (Or.inr hv) hj
        · exact nT v (Or.inr (Or.inr hv)) j hj
      · refine Set.disjoint_left.mpr fun v h1 h2 => ?_
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
        · exact Set.disjoint_left.mp (hst i).1 h1 h2
        · exact nS v (Or.inr (Or.inr h2)) i (Or.inl (Or.inl h1))
        · exact nS v (Or.inl h1) i (Or.inr h2)
        · exact Set.disjoint_left.mp hAB h1 h2
    · exact hoddS k r hr
  · intro u' hu' v hv
    rcases (S9E_add_sv i A' C' B' k u').mp hu' with h1 | ⟨hk, hu'f⟩ <;>
      rcases (S9E_add_sv i A' C' B' k' v).mp hv with h2 | ⟨hk', hvf⟩
    · exact hac k k' hkk u' h1 v h2
    · exact fun h => hoth v hvf k (by rw [← hk']; exact hkk) u' h1 h.symm
    · exact hoth u' hu'f k' (by rw [← hk]; exact Ne.symm hkk) v h2
    · exact absurd (hk.trans hk'.symm) hkk
  · rcases hpc k j with h | h
    · exact Or.inl (parP k j h)
    · exact Or.inr (parC k j h)
  · obtain ⟨j, j', hjj, ht⟩ := htw1 k k' hkk
    exact ⟨j, j', hjj, twist k k' j j' ht⟩
  · obtain ⟨k, k', hkk, ht⟩ := htw2 j j' hjj
    exact ⟨k, k', hkk, twist k k' j j' ht⟩
end S9E
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
section S9Ec
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9C_genO4b {F : Set V} {A B C D : List V} (hK : IsKnot G A B C D) (hO : SPGT.S9D.KnotOutcome4b G A B C D F) :
    ∃ g ∈ F, ∃ v ∈ A, ∃ v' ∈ B, G.Adj g v ∧ G.Adj g v' := by
  obtain ⟨x, hx, g, hg, hsame, -⟩ := hO
  obtain ⟨i1, i2, i3, -, -, -, -, -, -, -, -, -, -, k1, -, k3, -⟩ := hK
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  obtain ⟨a, ha⟩ := S9C_head_some i1.1
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨a', ha'⟩ := S9C_head_some i2.1
  obtain ⟨b', hb'⟩ := S9C_last_some i2.1
  have aA : a ∈ A := List.mem_of_mem_head? ha
  have aB : a' ∈ B := List.mem_of_mem_head? ha'
  have h1 : G.Adj a x := ((k1 a b x y ha hb hx hy).1 a aA).1.mpr rfl
  have h2 : G.Adj a' x := ((k3 a' b' x y ha' hb' hx hy).1 a' aB).1.mpr rfl
  exact ⟨g, hg, a, aA, a', aB, (hsame a (Or.inl aA)).mpr h1.symm, (hsame a' (Or.inr (Or.inl aB))).mpr h2.symm⟩
theorem S9E_O2full {F : Set V}
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {A B C D : List V} (hK : IsKnot G A B C D) (hO : KnotOutcome2 G A B C D F)
    (hAs : ∀ v ∈ A, v ∈ L.allStripVerts) (hCa : ∀ v ∈ C, v ∈ L.allAntistripVerts) :
    ∃ (R : List V) (a₁ r₁ r₂ : V), A.head? = some a₁ ∧ IsInducedPath G R ∧ (∀ v ∈ R, v ∈ F) ∧
      R.head? = some r₁ ∧ R.getLast? = some r₂ ∧
      (∀ w, (w ∈ B ∨ w ∈ C ∨ w ∈ D) → (G.Adj r₁ w ↔ G.Adj a₁ w)) ∧
      (∀ v ∈ R, v ≠ r₁ → ∀ w, (w ∈ B ∨ w ∈ C ∨ w ∈ D) → ¬ G.Adj v w) ∧
      (∃ u ∈ A, u ≠ a₁ ∧ G.Adj r₂ u) ∧
      (∀ v ∈ R, v ≠ r₂ → ∀ u ∈ A, u ≠ a₁ → ¬ G.Adj v u) ∧ (∀ f ∈ F, f ∈ R) := by
  obtain ⟨R, a, r1, r2, ha, hR, hRF, hr1, hr2, hsame, hnoW, hu, hno⟩ := hO
  refine ⟨R, a, r1, r2, ha, hR, hRF, hr1, hr2, hsame, hnoW, hu, hno, ?_⟩
  obtain ⟨u₀, hu₀A, hu₀a, hr2u₀⟩ := hu
  obtain ⟨i1, -, i3, -, -, -, -, -, -, -, -, -, -, k1, -, -, -⟩ := hK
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
  have hnl : ¬ IsLocalForStriation G L (attachments G L.verts {v | v ∈ R}) := by
    intro hloc
    exact hu₀x (hloc.2.2.2 u₀ ⟨⟨Or.inl (hAs u₀ hu₀A), r2, r2R, hr2u₀.symm⟩, hAs u₀ hu₀A⟩ x
      ⟨⟨Or.inr (hCa x hxC), r1, r1R, hr1x.symm⟩, hCa x hxC⟩)
  intro f hf
  by_contra hfR
  refine hnl (hmin _ (Set.ssubset_iff_subset_ne.mpr ⟨fun v hv => hRF v hv, fun e => hfR ?_⟩)
    (S9C_conn_ip hR))
  have : f ∈ {v | v ∈ R} := by rw [e]; exact hf
  exact this
theorem S9E_O2kill {F : Set V}
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {A B C D : List V} (hK : IsKnot G A B C D) (hO : KnotOutcome2 G A B C D F)
    (hAs : ∀ v ∈ A, v ∈ L.allStripVerts) (hCa : ∀ v ∈ C, v ∈ L.allAntistripVerts) {uB : V}
    (huBm : uB ∈ B ∨ uB ∈ C ∨ uB ∈ D) (hna : ∀ a, A.head? = some a → ¬ G.Adj a uB)
    (huB : ∃ f ∈ F, G.Adj uB f) : False := by
  obtain ⟨R, a, r1, r2, ha, -, -, hr1, -, hsame, hnoW, -, -, hcov⟩ := S9E_O2full hmin hK hO hAs hCa
  obtain ⟨f, hf, hadj⟩ := huB
  by_cases h1 : f = r1
  · subst h1; exact hna a ha ((hsame uB huBm).mp hadj.symm)
  · exact hnoW f (hcov f hf) h1 uB huBm hadj.symm
theorem S9E_O3cover {F : Set V} {A B C D : List V} (hK : IsKnot G A B C D)
    (hO : KnotOutcome3 G A B C D F) : ∀ w ∈ C, ∃ f ∈ F, G.Adj w f := by
  obtain ⟨R, a, b, r1, r2, ha, hb, -, -, hRF, hr1, hr2, hs1, hs2, -, -⟩ := hO
  obtain ⟨-, -, i3, -, -, -, -, -, -, l3, -, -, -, k1, -, -, -⟩ := hK
  obtain ⟨x, hx⟩ := S9C_head_some i3.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  have pat := (k1 a b x y ha hb hx hy).2
  have hxy : x ≠ y := S9C_ends_ne i3 l3 hx hy
  have r1R : r1 ∈ R := List.mem_of_mem_head? hr1
  have r2R : r2 ∈ R := List.mem_of_getLast? hr2
  intro w hw
  by_cases h1 : G.Adj a w
  · exact ⟨r1, hRF r1 r1R, ((hs1 w (Or.inr (Or.inl hw))).mpr h1).symm⟩
  · by_cases h2 : G.Adj b w
    · exact ⟨r2, hRF r2 r2R, ((hs2 w (Or.inr (Or.inl hw))).mpr h2).symm⟩
    · exact absurd (((pat w hw).2.mp h2).symm.trans ((pat w hw).1.mp h1)) hxy
theorem S9E_coreK [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    {F : Set V} (hFconn : IsConnectedSet G F)
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hFK : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hP1 : ∀ v ∈ P₁, v ∈ L.allStripVerts) (hP2 : ∀ v ∈ P₂, v ∈ L.allStripVerts)
    (hQ1 : ∀ v ∈ Q₁, v ∈ L.allAntistripVerts) (hQ2 : ∀ v ∈ Q₂, v ∈ L.allAntistripVerts)
    (hnoP2 : ∀ f ∈ F, ∀ v ∈ P₂, ¬ G.Adj f v)
    (hQ1X : ∃ v ∈ Q₁, ∀ f ∈ F, ¬ G.Adj v f) (hQ2X : ∃ v ∈ Q₂, ∀ f ∈ F, ¬ G.Adj v f)
    {x s : V} (hx : Q₁.head? = some x) (hxF : ∃ f ∈ F, G.Adj x f)
    (hs : s ∈ P₁) (hsa : P₁.head? ≠ some s) (hsF : ∃ f ∈ F, G.Adj s f) :
    ∃ (R : List V) (a₁ r₁ r₂ : V), P₁.head? = some a₁ ∧ IsInducedPath G R ∧ (∀ v ∈ R, v ∈ F) ∧
      R.head? = some r₁ ∧ R.getLast? = some r₂ ∧
      (∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj r₁ w ↔ G.Adj a₁ w)) ∧
      (∀ v ∈ R, v ≠ r₁ → ∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → ¬ G.Adj v w) ∧
      (∃ u ∈ P₁, u ≠ a₁ ∧ G.Adj r₂ u) ∧
      (∀ v ∈ R, v ≠ r₂ → ∀ u ∈ P₁, u ≠ a₁ → ¬ G.Adj v u) ∧ (∀ f ∈ F, f ∈ R) := by
  obtain ⟨i1, -, i3, -, -, -, -, l1, -, -, -, e1, -, k1, -, -, -⟩ := id hK
  obtain ⟨a, ha⟩ := S9C_head_some i1.1
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  have pat := (k1 a b x y ha hb hx hy).1
  have hab : a ≠ b := S9C_ends_ne i1 l1 ha hb
  have hsa' : s ≠ a := fun e => hsa (by rw [e]; exact ha)
  have hsx : ¬ G.Adj s x := fun h => hsa' ((pat s hs).1.mp h)
  have xQ1 : x ∈ Q₁ := List.mem_of_mem_head? hx
  have hnlK : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) F) := by
    intro hloc
    obtain ⟨f, hf, hfs⟩ := hsF
    obtain ⟨f', hf', hfx⟩ := hxF
    exact hsx (hloc.2.2.2.2 s ⟨Or.inl hs, f, hf, hfs⟩ x ⟨Or.inr (Or.inr (Or.inl xQ1)), f', hf', hfx⟩
      (Or.inl hs) (Or.inl xQ1))
  have hrev := S9C_knot_rev hK
  have hsw := S9C_knot_swap hK
  have hsw' : IsKnot G P₂ P₁.reverse Q₂.reverse Q₁ := by
    have := S9C_knot_rev hsw; simpa using this
  have rP1 : ∀ v ∈ P₁.reverse, v ∈ L.allStripVerts := fun v hv => hP1 v (List.mem_reverse.mp hv)
  have rP2 : ∀ v ∈ P₂.reverse, v ∈ L.allStripVerts := fun v hv => hP2 v (List.mem_reverse.mp hv)
  have rQ1 : ∀ v ∈ Q₁.reverse, v ∈ L.allAntistripVerts := fun v hv => hQ1 v (List.mem_reverse.mp hv)
  have rQ2 : ∀ v ∈ Q₂.reverse, v ∈ L.allAntistripVerts := fun v hv => hQ2 v (List.mem_reverse.mp hv)
  rcases SPGT.S9D.knot_attachments_b G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFK
    hnlK with ⟨g, hg, hres⟩ | h2 | h3 | h4
  · exfalso
    obtain ⟨-, -, -, hn2, -⟩ := hres
    simp only [not_forall] at hn2
    obtain ⟨v, hv, hvn⟩ := hn2
    refine hnoP2 g hg v hv ?_
    by_contra h; exact hvn ⟨Or.inr (Or.inl hv), fun hh => h hh.2⟩
  · rcases h2 with h | h | h | h
    · exact S9E_O2full hmin hK h hP1 hQ1
    · exfalso
      refine S9E_O2kill hmin hrev h rP1 rQ1 (uB := x) (Or.inr (Or.inl (List.mem_reverse.mpr xQ1)))
        ?_ hxF
      intro a' ha'
      rw [List.head?_reverse] at ha'
      have e : b = a' := Option.some.inj (hb.symm.trans ha')
      rw [← e]
      exact fun h => hab.symm ((pat b (List.mem_of_getLast? hb)).1.mp h)
    · exfalso
      refine S9E_O2kill hmin hsw h rP2 hQ2 (uB := s) (Or.inl hs) ?_ hsF
      intro a' ha' h
      exact e1 s hs a' (List.mem_reverse.mp (List.mem_of_mem_head? ha')) h.symm
    · exfalso
      refine S9E_O2kill hmin hsw' h hP2 rQ2 (uB := s) (Or.inl (List.mem_reverse.mpr hs)) ?_ hsF
      intro a' ha' h
      exact e1 s hs a' (List.mem_of_mem_head? ha') h.symm
  · exfalso
    obtain ⟨v, hv, hvF⟩ := hQ1X
    obtain ⟨v', hv', hv'F⟩ := hQ2X
    rcases h3 with h | h | h | h
    · obtain ⟨f, hf, hfa⟩ := S9E_O3cover hK h v hv; exact hvF f hf hfa
    · obtain ⟨f, hf, hfa⟩ := S9E_O3cover hrev h v (List.mem_reverse.mpr hv); exact hvF f hf hfa
    · obtain ⟨f, hf, hfa⟩ := S9E_O3cover hsw h v' hv'; exact hv'F f hf hfa
    · obtain ⟨f, hf, hfa⟩ := S9E_O3cover hsw' h v' (List.mem_reverse.mpr hv'); exact hv'F f hf hfa
  · exfalso
    rcases h4 with h | h | h | h
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4b hK h
      exact hnoP2 g hg v' hv' a2
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4b hrev h
      exact hnoP2 g hg v' (List.mem_reverse.mp hv') a2
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4b hsw h
      exact hnoP2 g hg v (List.mem_reverse.mp hv) a1
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4b hsw' h
      exact hnoP2 g hg v hv a1
theorem S9E_orient {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂) {s t : V} (hs : s ∈ P₁)
    (ht : t ∈ Q₁) (hst : ¬ G.Adj s t) (hlen : P₁.length = 2 ∨ Q₁.length = 2) :
    ∃ P₁' P₂' Q₁' Q₂', IsKnot G P₁' P₂' Q₁' Q₂' ∧ (P₁' = P₁ ∨ P₁' = P₁.reverse) ∧
      (∀ v, v ∈ P₁' ↔ v ∈ P₁) ∧ (∀ v, v ∈ P₂' ↔ v ∈ P₂) ∧
      (∀ v, v ∈ Q₁' ↔ v ∈ Q₁) ∧ (∀ v, v ∈ Q₂' ↔ v ∈ Q₂) ∧ Q₁'.head? = some t ∧
      P₁'.head? ≠ some s := by
  obtain ⟨i1, -, i3, -, -, -, -, -, -, -, -, -, -, k1, -, -, -⟩ := id hK
  obtain ⟨a, ha⟩ := S9C_head_some i1.1
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨x, hx⟩ := S9C_head_some i3.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  obtain ⟨p1, p2⟩ := k1 a b x y ha hb hx hy
  by_cases htx : t = x
  · refine ⟨P₁, P₂, Q₁, Q₂, hK, Or.inl rfl, fun _ => Iff.rfl, fun _ => Iff.rfl, fun _ => Iff.rfl,
      fun _ => Iff.rfl, by rw [htx]; exact hx, ?_⟩
    intro h
    rw [htx] at hst
    exact hst ((p1 s hs).1.mpr (Option.some.inj (h.symm.trans ha)))
  by_cases hty : t = y
  · refine ⟨P₁.reverse, P₂.reverse, Q₁.reverse, Q₂.reverse, S9C_knot_rev hK, Or.inr rfl,
      fun _ => List.mem_reverse, fun _ => List.mem_reverse, fun _ => List.mem_reverse,
      fun _ => List.mem_reverse, by rw [List.head?_reverse, hty]; exact hy, ?_⟩
    rw [List.head?_reverse]
    intro h
    rw [hty] at hst
    exact hst ((p1 s hs).2.mpr (Option.some.inj (h.symm.trans hb)))
  exfalso
  have hat : G.Adj a t := by by_contra h; exact hty ((p2 t ht).1.mp h)
  have hbt : G.Adj b t := by by_contra h; exact htx ((p2 t ht).2.mp h)
  rcases hlen with h | h
  · rcases S9C_len2_mem h ha hb s hs with e | e
    · exact hst (by rw [e]; exact hat)
    · exact hst (by rw [e]; exact hbt)
  · rcases S9C_len2_mem h hx hy t ht with e | e
    · exact htx e
    · exact hty e
theorem S9E_glue {A C B C' : Set V} {p R : List V} (hp : IsRung G A C B p)
    {a g r₂ : V} (ha : p.head? = some a) (hR : IsInducedPath G R) (hg : R.head? = some g)
    (hr₂ : R.getLast? = some r₂) (hRp : ∀ v ∈ R, v ∉ p) (hRA : ∀ v ∈ R, v ∉ A)
    (hRB : ∀ v ∈ R, v ∉ B) (hRC : ∀ v ∈ R, v ≠ g → v ∈ C')
    (hu : ∃ u ∈ p, u ≠ a ∧ G.Adj r₂ u) (hno : ∀ v ∈ R, v ≠ r₂ → ∀ u ∈ p, u ≠ a → ¬ G.Adj v u) :
    ∃ r, IsRung G (A ∪ {g}) (C ∪ C') B r ∧ ∀ v ∈ R, v ∈ r := by
  obtain ⟨a', b, ha', hb, haA, hbB, hA, hB, hC⟩ := S9C_rung_ends hp
  have e : a = a' := Option.some.inj (ha.symm.trans ha')
  subst e
  obtain ⟨u, hu, hua, hr2u⟩ := hu
  obtain ⟨k, w, hk, hw, hgt⟩ := SPGT.S13E.exists_last (L := p) (fun z => G.Adj r₂ z) ⟨u, hu, hr2u⟩
  have hnd := hp.1.2.1
  have hklt : k < p.length := (List.getElem?_eq_some_iff.mp hk).1
  obtain ⟨iu, hiu, hiu'⟩ := List.getElem_of_mem hu
  have hiu0 : iu ≠ 0 := by
    rintro rfl
    have := (S9C_head_iff_idx hnd 0 hiu).mpr rfl
    rw [ha, hiu'] at this
    exact hua (Option.some.inj this).symm
  have hku : iu ≤ k := by
    by_contra hlt
    exact hgt iu (by omega) u (by rw [List.getElem?_eq_getElem hiu, hiu']) hr2u
  have hdne : ∀ v ∈ p.drop k, v ≠ a := by
    intro v hv hva
    obtain ⟨j, hj, hjv⟩ := SPGT.S13E.mem_drop_idx hv
    have hjl : j < p.length := (List.getElem?_eq_some_iff.mp hjv).1
    have hpj : p[j] = v := (List.getElem?_eq_some_iff.mp hjv).2
    have : p.head? = some p[j] := by rw [hpj, hva]; exact ha
    have := (S9C_head_iff_idx hnd j hjl).mp this
    omega
  have hdp : ∀ v ∈ p.drop k, v ∈ p := fun v hv => List.mem_of_mem_drop hv
  have hdh : (p.drop k).head? = some w := SPGT.S13E.drop_head hk
  have hdl : (p.drop k).getLast? = some b := SPGT.S13E.drop_last hklt hb
  have hip : IsInducedPath G (R ++ p.drop k) := by
    refine SPGT.S13E.lp_append hR (SPGT.S13E.lp_drop hp.1 hklt)
      (fun v hv hv' => hRp v hv (hdp v hv')) ?_
    intro x hx y hy
    by_cases hxr : x = r₂
    · subst hxr
      constructor
      · intro h
        refine ⟨hr₂, ?_⟩
        obtain ⟨j, hj, hjy⟩ := SPGT.S13E.mem_drop_idx hy
        rcases Nat.lt_or_ge k j with hkj | hkj
        · exact absurd h (hgt j hkj y hjy)
        · have : j = k := by omega
          subst this
          rw [hdh, ← Option.some.inj (hk.symm.trans hjy)]
      · rintro ⟨-, hh⟩
        rw [Option.some.inj (hdh.symm.trans hh)] at hw
        exact hw
    · constructor
      · intro h; exact absurd h (hno x hx hxr y (hdp y hy) (hdne y hy))
      · rintro ⟨h1, -⟩; exact absurd (Option.some.inj (hr₂.symm.trans h1)).symm hxr
  have hRne : R ≠ [] := hR.1
  refine ⟨R ++ p.drop k, ⟨hip, g, b, ?_, ?_, ?_, ?_, ?_⟩, fun v hv => List.mem_append_left _ hv⟩
  · rw [List.head?_append, hg]; rfl
  · rw [List.getLast?_append, hdl]; rfl
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · simp only [Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun h' => h'.resolve_left (hRA v h), fun h' => Or.inr h'⟩
    · simp only [Set.mem_union, Set.mem_singleton_iff]
      constructor
      · rintro (h' | h')
        · exact absurd ((hA v (hdp v h)).mp h') (hdne v h)
        · have gR : g ∈ R := List.mem_of_mem_head? hg
          exact absurd (h' ▸ hdp v h) (hRp g gR)
      · intro h'
        have gR : g ∈ R := List.mem_of_mem_head? hg
        exact absurd (h' ▸ hdp v h) (hRp g gR)
  · intro v hv
    rcases List.mem_append.mp hv with h | h
    · exact ⟨fun h' => absurd h' (hRB v h), fun h' => absurd (h' ▸ List.mem_of_getLast? hb) (hRp v h)⟩
    · exact hB v (hdp v h)
  · intro v hv h1 h2
    rcases List.mem_append.mp hv with h | h
    · exact Or.inr (hRC v h h1)
    · exact Or.inl (hC v (hdp v h) (hdne v h) h2)
end S9Ec
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
section S9Ef
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9E_core [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hS : IsStriation G L) {F : Set V} (hFdisj : Disjoint F L.verts) (hFconn : IsConnectedSet G F)
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    (h2 : ∀ i i' : Fin L.m, (attachments G L.verts F ∩ L.stripVerts i).Nonempty →
      (attachments G L.verts F ∩ L.stripVerts i').Nonempty → i = i')
    (h3 : ∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q →
      ∃ v ∈ q, v ∉ attachments G L.verts F)
    {i : Fin L.m} {p : List V} (hp : IsRung G (L.A i) (L.C i) (L.B i) p) {s : V} (hs : s ∈ p)
    (hsF : ∃ f ∈ F, G.Adj s f) {j₁ : Fin L.n} {t : V} (ht : t ∈ L.antistripVerts j₁)
    (htF : ∃ f ∈ F, G.Adj t f) (hst : ¬ G.Adj s t) {j₂ : Fin L.n} (hjj : j₁ ≠ j₂) {q₂ : List V}
    (hq₂ : IsRung Gᶜ (L.X j₂) (L.Z j₂) (L.Y j₂) q₂) :
    ∃ g ∈ F, ∃ a ∈ p, (p.head? = some a ∨ p.getLast? = some a) ∧ G.Adj a t ∧ G.Adj g t ∧
      (∀ u ∈ p, G.Adj u t → u = a) ∧ (∀ f ∈ F, f ≠ g → ¬ G.Adj f t) ∧
      (∀ w ∈ q₂, G.Adj g w ↔ G.Adj a w) ∧ (∀ f ∈ F, f ≠ g → ∀ w ∈ q₂, ¬ G.Adj f w) ∧
      (∃ t₂ ∈ q₂, G.Adj a t₂ ∧ ¬ G.Adj s t₂) ∧
      (∃ (R : List V) (r₂ : V), IsInducedPath G R ∧ R.head? = some g ∧ R.getLast? = some r₂ ∧
        (∀ f, f ∈ F ↔ f ∈ R) ∧ (∃ u ∈ p, u ≠ a ∧ G.Adj r₂ u) ∧
        (∀ v ∈ R, v ≠ r₂ → ∀ u ∈ p, u ≠ a → ¬ G.Adj v u)) := by
  obtain ⟨q₁, hq₁, htq⟩ := S9C_arung_through hS j₁ t ht
  obtain ⟨i', hi'i, htw⟩ := S9C_exists_twist_i hS hjj i
  obtain ⟨p', hp'⟩ := S9C_exists_rung hS i'
  obtain ⟨P₂, Q₁, Q₂, h2', h3', h4', hK0⟩ := S9C_knot hS (Ne.symm hi'i) hjj htw hp hp' hq₁ hq₂
  have m2 : ∀ v, v ∈ P₂ ↔ v ∈ p' := fun v => by rcases h2' with rfl | rfl <;> simp
  have m3 : ∀ v, v ∈ Q₁ ↔ v ∈ q₁ := fun v => by rcases h3' with rfl | rfl <;> simp
  have m4 : ∀ v, v ∈ Q₂ ↔ v ∈ q₂ := fun v => by rcases h4' with rfl | rfl <;> simp
  have hlen : p.length = 2 ∨ Q₁.length = 2 := by
    have := S9C_len_dich hG hS hp hq₁
    have : Q₁.length = q₁.length := by rcases h3' with rfl | rfl <;> simp
    omega
  obtain ⟨P1, P2, Q1, Q2, hK, hP1o, n1, n2, n3, n4, hxh, hsh⟩ :=
    S9E_orient hK0 hs ((m3 t).mpr htq) hst hlen
  have hsv : s ∈ L.stripVerts i := S9C_rung_strip hS hp hs
  have hpS : ∀ v ∈ P1, v ∈ L.allStripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨i, S9C_rung_strip hS hp ((n1 v).mp hv)⟩
  have hP2S : ∀ v ∈ P2, v ∈ L.allStripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨i', S9C_rung_strip hS hp' ((m2 v).mp ((n2 v).mp hv))⟩
  have hQ1A : ∀ v ∈ Q1, v ∈ L.allAntistripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨j₁, S9C_rung_astrip hS hq₁ ((m3 v).mp ((n3 v).mp hv))⟩
  have hQ2A : ∀ v ∈ Q2, v ∈ L.allAntistripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨j₂, S9C_rung_astrip hS hq₂ ((m4 v).mp ((n4 v).mp hv))⟩
  have hKL : ∀ v ∈ knotVerts P1 P2 Q1 Q2, v ∈ L.verts := by
    rintro v (h | h | h | h)
    · exact Or.inl (hpS v h)
    · exact Or.inl (hP2S v h)
    · exact Or.inr (hQ1A v h)
    · exact Or.inr (hQ2A v h)
  have hFK : Disjoint F (knotVerts P1 P2 Q1 Q2) :=
    Set.disjoint_left.mpr fun v hv hvK => Set.disjoint_left.mp hFdisj hv (hKL v hvK)
  have hnoP2 : ∀ f ∈ F, ∀ v ∈ P2, ¬ G.Adj f v := by
    intro f hf v hv hfv
    have hv' : v ∈ L.stripVerts i' := S9C_rung_strip hS hp' ((m2 v).mp ((n2 v).mp hv))
    exact hi'i (h2 i' i ⟨v, ⟨S9C_sv i' hv', f, hf, hfv.symm⟩, hv'⟩ ⟨s, ⟨S9C_sv i hsv, hsF⟩, hsv⟩)
  have hQX : ∀ (jj : Fin L.n) (qq Q : List V), IsRung Gᶜ (L.X jj) (L.Z jj) (L.Y jj) qq →
      (∀ v, v ∈ Q ↔ v ∈ qq) → ∃ v ∈ Q, ∀ f ∈ F, ¬ G.Adj v f := by
    intro jj qq Q hqq hQ
    obtain ⟨v, hv, hvn⟩ := h3 jj qq hqq
    exact ⟨v, (hQ v).mpr hv, fun f hf h => hvn ⟨S9C_av jj (S9C_rung_astrip hS hqq hv), f, hf, h⟩⟩
  obtain ⟨R, a, r1, r2, ha, hR, hRF, hr1, hr2, hsame, hnoW, hu, hno, hcov⟩ :=
    S9E_coreK hG hEnl hOv hFconn hmin hK hFK hpS hP2S hQ1A hQ2A hnoP2
      (hQX j₁ q₁ Q1 hq₁ (fun v => (n3 v).trans (m3 v))) (hQX j₂ q₂ Q2 hq₂ (fun v => (n4 v).trans (m4 v)))
      hxh htF ((n1 s).mpr hs) hsh hsF
  obtain ⟨i1, -, i3, i4, -, -, -, -, -, -, -, -, -, k1, k2, -, -⟩ := id hK
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  obtain ⟨x₂, hx₂⟩ := S9C_head_some i4.1
  obtain ⟨y₂, hy₂⟩ := S9C_last_some i4.1
  have pat1 := (k1 a b t y ha hb hxh hy).1
  have pat2 := (k2 a b x₂ y₂ ha hb hx₂ hy₂).1
  have aP : a ∈ P1 := List.mem_of_mem_head? ha
  have hsa : s ≠ a := fun e => hsh (by rw [e]; exact ha)
  have hat : G.Adj a t := (pat1 a aP).1.mpr rfl
  have r1R : r1 ∈ R := List.mem_of_mem_head? hr1
  have tQ1 : t ∈ Q1 := List.mem_of_mem_head? hxh
  have hend : p.head? = some a ∨ p.getLast? = some a := by
    rcases hP1o with rfl | rfl
    · exact Or.inl ha
    · rw [List.head?_reverse] at ha; exact Or.inr ha
  refine ⟨r1, hRF r1 r1R, a, (n1 a).mp aP, hend, hat, (hsame t (Or.inr (Or.inl tQ1))).mpr hat,
    fun u hu h => (pat1 u ((n1 u).mpr hu)).1.mp h,
    fun f hf hf1 => hnoW f (hcov f hf) hf1 t (Or.inr (Or.inl tQ1)),
    fun w hw => hsame w (Or.inr (Or.inr ((n4 w).mpr ((m4 w).mpr hw)))),
    fun f hf hf1 w hw => hnoW f (hcov f hf) hf1 w (Or.inr (Or.inr ((n4 w).mpr ((m4 w).mpr hw)))),
    ⟨x₂, (m4 x₂).mp ((n4 x₂).mp (List.mem_of_mem_head? hx₂)), (pat2 a aP).1.mpr rfl,
      fun h => hsa ((pat2 s ((n1 s).mpr hs)).1.mp h)⟩,
    R, r2, hR, hr1, hr2, fun f => ⟨hcov f, hRF f⟩, ?_, ?_⟩
  · obtain ⟨u, hu1, hu2, hu3⟩ := hu
    exact ⟨u, (n1 u).mp hu1, hu2, hu3⟩
  · intro v hv hv2 u hu' hua
    exact hno v hv hv2 u ((n1 u).mpr hu') hua
theorem S9E_contra {i : Fin L.m} {A' C' B' : Set V} (hL : IsMaximalStriation G L)
    (hS' : IsStriation G (S9E_add L i A' C' B')) {g : V} (hg : g ∈ A' ∪ C' ∪ B')
    (hgv : g ∉ L.verts) : False := by
  apply hL.2 _ hS'
  rw [S9E_add_verts]
  exact HasSubset.Subset.ssubset_of_not_subset Set.subset_union_left (fun h => hgv (h (Or.inr hg)))
theorem S9E_final {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (F : Set V) (hFdisj : Disjoint F L.verts) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hnl : ¬ IsLocalForStriation G L (attachments G L.verts F))
    (hmin : ∀ F' : Set V, F' ⊂ F → StrongPerfectGraph.Main.IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    (h2 : (∀ i i' : Fin L.m, (attachments G L.verts F ∩ L.stripVerts i).Nonempty →
      (attachments G L.verts F ∩ L.stripVerts i').Nonempty → i = i'))
    (h3 : (∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q →
      ∃ v ∈ q, v ∉ attachments G L.verts F)) : False := by
  have hS := hL.1
  obtain ⟨s, hsX, t, htX, hst⟩ : ∃ s ∈ attachments G L.verts F ∩ L.allStripVerts,
      ∃ t ∈ attachments G L.verts F ∩ L.allAntistripVerts, ¬ G.Adj s t := by
    by_contra hcon
    push_neg at hcon
    exact hnl ⟨fun v hv => hv.1, h2, h3, hcon⟩
  obtain ⟨i, hsi⟩ := Set.mem_iUnion.mp hsX.2
  obtain ⟨j, htj⟩ := Set.mem_iUnion.mp htX.2
  have hsF := hsX.1.2
  have htF := htX.1.2
  have hFv : ∀ v ∈ F, v ∉ L.verts := fun v hv => Set.disjoint_left.mp hFdisj hv
  obtain ⟨p, hp, hsp⟩ := S9C_rung_through hS i s hsi
  obtain ⟨j', hj'⟩ := S9C_other_j hS j
  obtain ⟨q', hq'⟩ := S9C_exists_arung hS j'
  have C1 := fun (j₂ : Fin L.n) (hjj : j ≠ j₂) (q₂ : List V)
      (hq₂ : IsRung Gᶜ (L.X j₂) (L.Z j₂) (L.Y j₂) q₂) =>
    S9E_core hG hEnl hOv hS hFdisj hFconn hmin h2 h3 hp hsp hsF htj htF hst hjj hq₂
  obtain ⟨g, hgF, a, hap, hend, hat, hgt, hauniq, hguniq, -, -, ⟨t₂, ht₂q, hat₂, hst₂⟩, R, r₂, hR,
    hRg, hRr₂, hFR, hu, hno⟩ := C1 j' (Ne.symm hj') q' hq'
  have mim1 : ∀ j₂, j₂ ≠ j → ∀ w ∈ L.antistripVerts j₂,
      (G.Adj g w ↔ G.Adj a w) ∧ ∀ f ∈ F, f ≠ g → ¬ G.Adj f w := by
    intro j₂ hj₂ w hw
    obtain ⟨q₂, hq₂, hwq⟩ := S9C_arung_through hS j₂ w hw
    obtain ⟨g', hg'F, a', ha'p, -, ha't, hg't, -, -, hmim, hanti, -⟩ := C1 j₂ (Ne.symm hj₂) q₂ hq₂
    have e1 : a' = a := hauniq a' ha'p ha't
    have e2 : g' = g := by by_contra hne; exact hguniq g' hg'F hne hg't
    rw [e1, e2] at hmim
    rw [e2] at hanti
    exact ⟨hmim w hwq, fun f hf hfg => hanti f hf hfg w hwq⟩
  have ht₂T : t₂ ∈ L.antistripVerts j' := S9C_rung_astrip hS hq' ht₂q
  have hgt₂ : G.Adj g t₂ := ((mim1 j' hj' t₂ ht₂T).1).mpr hat₂
  have mim2 : ∀ w ∈ L.antistripVerts j,
      (G.Adj g w ↔ G.Adj a w) ∧ ∀ f ∈ F, f ≠ g → ¬ G.Adj f w := by
    intro w hw
    obtain ⟨q₂, hq₂, hwq⟩ := S9C_arung_through hS j w hw
    obtain ⟨g', hg'F, a', -, -, -, hg't, hauniq', hg'uniq, hmim, hanti, -⟩ :=
      S9E_core hG hEnl hOv hS hFdisj hFconn hmin h2 h3 hp hsp hsF ht₂T ⟨g, hgF, hgt₂.symm⟩ hst₂ hj' hq₂
    have e1 : a = a' := hauniq' a hap hat₂
    have e2 : g = g' := by by_contra hne; exact hg'uniq g hgF hne hgt₂
    rw [← e1, ← e2] at hmim
    rw [← e2] at hanti
    exact ⟨hmim w hwq, fun f hf hfg => hanti f hf hfg w hwq⟩
  have mim : ∀ jj, ∀ w ∈ L.antistripVerts jj,
      (G.Adj g w ↔ G.Adj a w) ∧ ∀ f ∈ F, f ≠ g → ¬ G.Adj f w := by
    intro jj w hw
    by_cases hjj : jj = j
    · subst hjj; exact mim2 w hw
    · exact mim1 jj hjj w hw
  have hoth : ∀ v ∈ F, ∀ i', i' ≠ i → ∀ w ∈ L.stripVerts i', ¬ G.Adj v w := by
    intro v hv i' hi' w hw h
    exact hi' (h2 i' i ⟨w, ⟨S9C_sv i' hw, v, hv, h.symm⟩, hw⟩ ⟨s, hsX.1, hsi⟩)
  have hgv := hFv g hgF
  have hRF : ∀ v ∈ R, v ∈ F := fun v hv => (hFR v).mpr hv
  have hRv : ∀ v ∈ R, v ∉ L.verts := fun v hv => hFv v (hRF v hv)
  have hRC : ∀ v ∈ R, v ≠ g → v ∈ F \ {g} := fun v hv hvg => ⟨hRF v hv, hvg⟩
  have hpv : ∀ v ∈ p, v ∈ L.verts := fun v hv => S9C_sv i (S9C_rung_strip hS hp hv)
  rcases hend with hend | hend
  · 
    obtain ⟨a0, b0, ha0, -, ha0A, -⟩ := S9C_rung_ends hp
    have haA : a ∈ L.A i := by rw [Option.some.inj (hend.symm.trans ha0)]; exact ha0A
    obtain ⟨r, hr, hRr⟩ := S9E_glue hp hend hR hRg hRr₂ (fun v hv h => hRv v hv (hpv v h))
      (fun v hv h => hRv v hv (S9C_sv i (Or.inl (Or.inl h))))
      (fun v hv h => hRv v hv (S9C_sv i (Or.inr h))) hRC hu hno
    have hext := S9E_ext hG hS i {g} (F \ {g}) ∅
      (by rintro v (h | h | h)
          · rw [Set.mem_singleton_iff.mp h]; exact hgv
          · exact hFv v h.1
          · exact absurd h (Set.notMem_empty v))
      (Set.disjoint_left.mpr fun v h1 h2 => h2.2 h1) (Set.disjoint_empty _) (Set.empty_disjoint _)
      (by rintro v (h | h | h) i' hi' w hw
          · rw [Set.mem_singleton_iff.mp h]; exact hoth g hgF i' hi' w hw
          · exact hoth v h.1 i' hi' w hw
          · exact absurd h (Set.notMem_empty v))
      (fun v hv => ⟨a, haA, fun jj w hw => by rw [Set.mem_singleton_iff.mp hv]; exact (mim jj w hw).1⟩)
      (fun v hv => absurd hv (Set.notMem_empty v))
      (fun v hv jj w hw => (mim jj w hw).2 v hv.1 hv.2)
      (by rintro v (h | h | h)
          · refine ⟨r, by rw [Set.union_empty]; exact hr, ?_⟩
            rw [Set.mem_singleton_iff.mp h]; exact hRr g ((hFR g).mp hgF)
          · exact ⟨r, by rw [Set.union_empty]; exact hr, hRr v ((hFR v).mp h.1)⟩
          · exact absurd h (Set.notMem_empty v))
    exact S9E_contra hL hext (Or.inl (Or.inl rfl)) hgv
  · 
    obtain ⟨a0, b0, -, hb0, -, hb0B, -⟩ := S9C_rung_ends hp
    have haB : a ∈ L.B i := by rw [Option.some.inj (hend.symm.trans hb0)]; exact hb0B
    have hpr := S9C_rung_rev hp
    obtain ⟨r, hr, hRr⟩ := S9E_glue hpr (by rw [List.head?_reverse]; exact hend) hR hRg hRr₂
      (fun v hv h => hRv v hv (hpv v (List.mem_reverse.mp h)))
      (fun v hv h => hRv v hv (S9C_sv i (Or.inr h)))
      (fun v hv h => hRv v hv (S9C_sv i (Or.inl (Or.inl h)))) hRC
      (by obtain ⟨u, hu1, hu2, hu3⟩ := hu; exact ⟨u, List.mem_reverse.mpr hu1, hu2, hu3⟩)
      (fun v hv hv2 u hu' hua => hno v hv hv2 u (List.mem_reverse.mp hu') hua)
    have hr' := S9C_rung_rev hr
    have hext := S9E_ext hG hS i ∅ (F \ {g}) {g}
      (by rintro v (h | h | h)
          · exact absurd h (Set.notMem_empty v)
          · exact hFv v h.1
          · rw [Set.mem_singleton_iff.mp h]; exact hgv)
      (Set.empty_disjoint _) (Set.empty_disjoint _) (Set.disjoint_left.mpr fun v h1 h2 => h2.2 h1)
      (by rintro v (h | h | h) i' hi' w hw
          · exact absurd h (Set.notMem_empty v)
          · exact hoth v h.1 i' hi' w hw
          · rw [Set.mem_singleton_iff.mp h]; exact hoth g hgF i' hi' w hw)
      (fun v hv => absurd hv (Set.notMem_empty v))
      (fun v hv => ⟨a, haB, fun jj w hw => by rw [Set.mem_singleton_iff.mp hv]; exact (mim jj w hw).1⟩)
      (fun v hv jj w hw => (mim jj w hw).2 v hv.1 hv.2)
      (by rintro v (h | h | h)
          · exact absurd h (Set.notMem_empty v)
          · exact ⟨r.reverse, by rw [Set.union_empty]; exact hr', List.mem_reverse.mpr (hRr v ((hFR v).mp h.1))⟩
          · refine ⟨r.reverse, by rw [Set.union_empty]; exact hr', ?_⟩
            rw [Set.mem_singleton_iff.mp h]; exact List.mem_reverse.mpr (hRr g ((hFR g).mp hgF)))
    exact S9E_contra hL hext (Or.inr rfl) hgv
end S9Ef
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
section S9E3
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9E_hole (hB : ∀ c : List V, IsHole G c → Even c.length) {P R : List V} {a b r1 r2 y : V}
    (hP : IsInducedPath G P) (ha : P.head? = some a) (hb : P.getLast? = some b)
    (hPe : Even P.length) (hR : IsInducedPath G R) (hRe : Even R.length) (hr1 : R.head? = some r1)
    (hr2 : R.getLast? = some r2) (hyP : ∀ u ∈ P, G.Adj u y ↔ u = b)
    (hyR : ∀ v ∈ R, G.Adj v y ↔ v = r2) (hRP : ∀ v ∈ R, ∀ u ∈ P, G.Adj v u ↔ (v = r1 ∧ u = a))
    (hdisj : ∀ v ∈ R, v ∉ P) (hyP' : y ∉ P) (hyR' : y ∉ R) : False := by
  have hq : IsInducedPath G (R ++ [y]) := SPGT.S13E.lp_snoc hR hyR' (fun x hx =>
    (hyR x hx).trans ⟨fun e => by rw [e]; exact hr2, fun h => (Option.some.inj (hr2.symm.trans h)).symm⟩)
  have hPne : P ≠ [] := hP.1
  have hRne : R ≠ [] := hR.1
  have hev := SPGT.S13E.hole_even3 hB (S9C_ipr hP) hq (p0 := b) (pk := a) (q0 := r1) (ql := y)
    (by rw [List.head?_reverse]; exact hb) (by rw [List.getLast?_reverse]; exact ha)
    (by rw [List.head?_append, hr1]; rfl) (by simp)
    (by
      intro x hx hx'
      rw [List.mem_reverse] at hx
      rcases List.mem_append.mp hx' with h | h
      · exact hdisj x h hx
      · simp at h; subst h; exact hyP' hx)
    (by
      intro x hx z hz
      rw [List.mem_reverse] at hx
      rcases List.mem_append.mp hz with h | h
      · rw [G.adj_comm, hRP z h x hx]
        constructor
        · rintro ⟨e1, e2⟩; exact Or.inl ⟨e2, e1⟩
        · rintro (⟨e1, e2⟩ | ⟨-, e2⟩)
          · exact ⟨e2, e1⟩
          · exact absurd (e2 ▸ h) hyR'
      · simp at h; subst h
        rw [hyP x hx]
        constructor
        · intro e; exact Or.inr ⟨e, rfl⟩
        · rintro (⟨-, e⟩ | ⟨e, -⟩)
          · exact absurd (e ▸ List.mem_of_mem_head? hr1) hyR'
          · exact e)
    (by
      have h1 : 0 < P.length := List.length_pos_iff.mpr hPne
      have h2 : 0 < R.length := List.length_pos_iff.mpr hRne
      obtain ⟨k1, hk1⟩ := hPe
      obtain ⟨k2, hk2⟩ := hRe
      simp only [List.length_reverse, List.length_append, List.length_singleton]
      omega)
  simp only [List.length_reverse, List.length_append, List.length_singleton] at hev
  obtain ⟨k1, hk1⟩ := hPe
  obtain ⟨k2, hk2⟩ := hRe
  obtain ⟨k3, hk3⟩ := hev
  omega
theorem S9E_O3rev {F : Set V} {P₁ P₂ Q₁ Q₂ : List V}
    (h : KnotOutcome3 G P₁.reverse P₂.reverse Q₁.reverse Q₂.reverse F) :
    KnotOutcome3 G P₁ P₂ Q₁ Q₂ F := by
  obtain ⟨R, a, b, r1, r2, ha, hb, hR, hodd, hRF, hr1, hr2, hs1, hs2, hint, hedge⟩ := h
  rw [List.head?_reverse] at ha
  rw [List.getLast?_reverse] at hb
  refine ⟨R.reverse, b, a, r2, r1, hb, ha, S9C_ipr hR, by simpa using hodd,
    fun v hv => hRF v (List.mem_reverse.mp hv), by rw [List.head?_reverse]; exact hr2,
    by rw [List.getLast?_reverse]; exact hr1, fun w hw => hs2 w (by simpa using hw),
    fun w hw => hs1 w (by simpa using hw),
    fun v hv h1 h2 w hw => hint v (List.mem_reverse.mp hv) h2 h1 w (by simpa using hw),
    fun v hv u hu h => (hedge v (List.mem_reverse.mp hv) u (List.mem_reverse.mpr hu) h).symm⟩
theorem S9E_coreK3 [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    {F : Set V} (hFconn : IsConnectedSet G F)
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hFK : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hP1 : ∀ v ∈ P₁, v ∈ L.allStripVerts) (hP2 : ∀ v ∈ P₂, v ∈ L.allStripVerts)
    (hQ1 : ∀ v ∈ Q₁, v ∈ L.allAntistripVerts) (hQ2 : ∀ v ∈ Q₂, v ∈ L.allAntistripVerts)
    (hnoP2 : ∀ f ∈ F, ∀ v ∈ P₂, ¬ G.Adj f v)
    (hQ1X : ∀ v ∈ Q₁, ∃ f ∈ F, G.Adj v f)
    (hQ1r : ∃ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q ∧
      ∀ v ∈ q, v ∈ Q₁ ∧ v ∈ L.verts)
    (hQ2r : ∃ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q ∧
      ∀ v ∈ q, v ∈ Q₂ ∧ v ∈ L.verts)
    {s : V} (hs : s ∈ P₁) (hsF : ∃ f ∈ F, G.Adj s f) (hPe : Even P₁.length) :
    ∃ (R : List V) (a b r1 r2 : V), P₁.head? = some a ∧ P₁.getLast? = some b ∧
      IsInducedPath G R ∧ Odd (R.length - 1) ∧ (∀ f, f ∈ F ↔ f ∈ R) ∧ R.head? = some r1 ∧
      R.getLast? = some r2 ∧ G.Adj r1 a ∧ G.Adj r2 b ∧
      (∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj r1 w ↔ G.Adj a w)) ∧
      (∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj r2 w ↔ G.Adj b w)) ∧
      (∀ v ∈ R, v ≠ r1 → v ≠ r2 → ∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → ¬ G.Adj v w) ∧
      (∀ v ∈ R, ∀ u ∈ P₁, G.Adj v u → (v = r1 ∧ u = a) ∨ (v = r2 ∧ u = b)) := by
  obtain ⟨i1, i2, i3, -, d1, -, -, l1, l2, l3, -, e1, -, k1, -, k3, -⟩ := id hK
  obtain ⟨a, ha⟩ := S9C_head_some i1.1
  obtain ⟨b, hb⟩ := S9C_last_some i1.1
  obtain ⟨x, hx⟩ := S9C_head_some i3.1
  obtain ⟨y, hy⟩ := S9C_last_some i3.1
  obtain ⟨a2, ha2⟩ := S9C_head_some i2.1
  obtain ⟨b2, hb2⟩ := S9C_last_some i2.1
  have pat := (k1 a b x y ha hb hx hy).1
  have pat3 := (k3 a2 b2 x y ha2 hb2 hx hy).1
  have hab : a ≠ b := S9C_ends_ne i1 l1 ha hb
  have hab2 : a2 ≠ b2 := S9C_ends_ne i2 l2 ha2 hb2
  have xQ : x ∈ Q₁ := List.mem_of_mem_head? hx
  have yQ : y ∈ Q₁ := List.mem_of_getLast? hy
  have aP : a ∈ P₁ := List.mem_of_mem_head? ha
  have bP : b ∈ P₁ := List.mem_of_getLast? hb
  have hnlK : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) F) := by
    intro hloc
    exact hloc.2.2.1 (fun v hv => ⟨Or.inr (Or.inr (Or.inl hv)), hQ1X v hv⟩)
  have hrev := S9C_knot_rev hK
  have hsw := S9C_knot_swap hK
  have hsw' : IsKnot G P₂ P₁.reverse Q₂.reverse Q₁ := by
    have := S9C_knot_rev hsw; simpa using this
  have rP1 : ∀ v ∈ P₁.reverse, v ∈ L.allStripVerts := fun v hv => hP1 v (List.mem_reverse.mp hv)
  have rP2 : ∀ v ∈ P₂.reverse, v ∈ L.allStripVerts := fun v hv => hP2 v (List.mem_reverse.mp hv)
  have rQ1 : ∀ v ∈ Q₁.reverse, v ∈ L.allAntistripVerts := fun v hv => hQ1 v (List.mem_reverse.mp hv)
  have rQ2 : ∀ v ∈ Q₂.reverse, v ∈ L.allAntistripVerts := fun v hv => hQ2 v (List.mem_reverse.mp hv)
  have main : KnotOutcome3 G P₁ P₂ Q₁ Q₂ F →
      ∃ (R : List V) (a b r1 r2 : V), P₁.head? = some a ∧ P₁.getLast? = some b ∧
      IsInducedPath G R ∧ Odd (R.length - 1) ∧ (∀ f, f ∈ F ↔ f ∈ R) ∧ R.head? = some r1 ∧
      R.getLast? = some r2 ∧ G.Adj r1 a ∧ G.Adj r2 b ∧
      (∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj r1 w ↔ G.Adj a w)) ∧
      (∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → (G.Adj r2 w ↔ G.Adj b w)) ∧
      (∀ v ∈ R, v ≠ r1 → v ≠ r2 → ∀ w, (w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂) → ¬ G.Adj v w) ∧
      (∀ v ∈ R, ∀ u ∈ P₁, G.Adj v u → (v = r1 ∧ u = a) ∨ (v = r2 ∧ u = b)) := by
    intro h
    obtain ⟨R, a', b', r1, r2, ha', hb', hR, hodd, hRF, hr1, hr2, hs1, hs2, hint, hedge⟩ := h
    have ea : a' = a := Option.some.inj (ha'.symm.trans ha)
    have eb : b' = b := Option.some.inj (hb'.symm.trans hb)
    subst ea; subst eb
    have r1R : r1 ∈ R := List.mem_of_mem_head? hr1
    have r2R : r2 ∈ R := List.mem_of_getLast? hr2
    have hxy : x ≠ y := S9C_ends_ne i3 l3 hx hy
    have cover : ∀ w ∈ Q₁, G.Adj r1 w ∨ G.Adj r2 w := by
      intro w hw
      have pq := (k1 a' b' x y ha hb hx hy).2 w hw
      by_cases h1 : G.Adj a' w
      · exact Or.inl ((hs1 w (Or.inr (Or.inl hw))).mpr h1)
      · by_cases h2 : G.Adj b' w
        · exact Or.inr ((hs2 w (Or.inr (Or.inl hw))).mpr h2)
        · exact absurd ((pq.2.mp h2).symm.trans (pq.1.mp h1)) hxy
    have hcov : ∀ f ∈ F, f ∈ R := by
      intro f hf
      by_contra hfR
      have hnl : ¬ IsLocalForStriation G L (attachments G L.verts {v | v ∈ R}) := by
        intro hloc
        obtain ⟨j, q, hq, hqC⟩ := hQ1r
        obtain ⟨v, hv, hvn⟩ := hloc.2.2.1 j q hq
        apply hvn
        refine ⟨(hqC v hv).2, ?_⟩
        rcases cover v (hqC v hv).1 with h | h
        · exact ⟨r1, r1R, h.symm⟩
        · exact ⟨r2, r2R, h.symm⟩
      refine hnl (hmin _ (Set.ssubset_iff_subset_ne.mpr ⟨fun v hv => hRF v hv, fun e => hfR ?_⟩)
        (S9C_conn_ip hR))
      have : f ∈ {v | v ∈ R} := by rw [e]; exact hf
      exact this
    have hRlen : 2 ≤ R.length := by
      obtain ⟨k, hk⟩ := hodd
      have := List.length_pos_iff.mpr hR.1
      omega
    have hRe : Even R.length := by
      obtain ⟨k, hk⟩ := hodd
      exact ⟨k + 1, by omega⟩
    have hr12 : r1 ≠ r2 := S9C_ends_ne hR hRlen hr1 hr2
    have hRP' : ∀ v ∈ R, v ∉ P₁ := fun v hv hvP => Set.disjoint_left.mp hFK (hRF v hv) (Or.inl hvP)
    have hyR' : y ∉ R := fun hh => Set.disjoint_left.mp hFK (hRF y hh) (Or.inr (Or.inr (Or.inl yQ)))
    have hxR' : x ∉ R := fun hh => Set.disjoint_left.mp hFK (hRF x hh) (Or.inr (Or.inr (Or.inl xQ)))
    have hyP' : y ∉ P₁ := fun hh => (d1 y hh).2.1 yQ
    have hxP' : x ∉ P₁ := fun hh => (d1 x hh).2.1 xQ
    have hyRadj : ∀ v ∈ R, G.Adj v y ↔ v = r2 := by
      intro v hv
      by_cases h1 : v = r1
      · rw [h1]
        constructor
        · intro hh; exact absurd ((pat a' aP).2.mp ((hs1 y (Or.inr (Or.inl yQ))).mp hh)) hab
        · intro hh; exact absurd hh hr12
      · by_cases h2 : v = r2
        · rw [h2]
          exact ⟨fun _ => rfl, fun _ => (hs2 y (Or.inr (Or.inl yQ))).mpr ((pat b' bP).2.mpr rfl)⟩
        · exact ⟨fun hh => absurd hh (hint v hv h1 h2 y (Or.inr (Or.inl yQ))), fun hh => absurd hh h2⟩
    have hxRadj : ∀ v ∈ R, G.Adj v x ↔ v = r1 := by
      intro v hv
      by_cases h2 : v = r2
      · rw [h2]
        constructor
        · intro hh; exact absurd ((pat b' bP).1.mp ((hs2 x (Or.inr (Or.inl xQ))).mp hh)) hab.symm
        · intro hh; exact absurd hh.symm hr12
      · by_cases h1 : v = r1
        · rw [h1]
          exact ⟨fun _ => rfl, fun _ => (hs1 x (Or.inr (Or.inl xQ))).mpr ((pat a' aP).1.mpr rfl)⟩
        · exact ⟨fun hh => absurd hh (hint v hv h1 h2 x (Or.inr (Or.inl xQ))), fun hh => absurd hh h1⟩
    have hedges : G.Adj r1 a' ∧ G.Adj r2 b' := by
      obtain ⟨f, hf, hsf⟩ := hsF
      have hone : G.Adj r1 a' ∨ G.Adj r2 b' := by
        rcases hedge f (hcov f hf) s hs hsf.symm with ⟨e1, e2⟩ | ⟨e1, e2⟩
        · left; rw [← e1, ← e2]; exact hsf.symm
        · right; rw [← e1, ← e2]; exact hsf.symm
      by_contra hn
      rcases hone with h1 | h2
      · have h2 : ¬ G.Adj r2 b' := fun h2 => hn ⟨h1, h2⟩
        refine S9E_hole hG.1 i1 ha hb hPe hR hRe hr1 hr2 (fun u hu => (pat u hu).2) hyRadj
          (fun v hv u hu => ⟨fun hh => ?_, fun hh => by rw [hh.1, hh.2]; exact h1⟩) hRP' hyP' hyR'
        rcases hedge v hv u hu hh with h | ⟨e1, e2⟩
        · exact h
        · rw [e1, e2] at hh; exact absurd hh h2
      · have h1 : ¬ G.Adj r1 a' := fun h1 => hn ⟨h1, h2⟩
        refine S9E_hole hG.1 (S9C_ipr i1) (by rw [List.head?_reverse]; exact hb)
          (by rw [List.getLast?_reverse]; exact ha) (by simpa using hPe) (S9C_ipr hR)
          (by simpa using hRe) (by rw [List.head?_reverse]; exact hr2)
          (by rw [List.getLast?_reverse]; exact hr1)
          (fun u hu => (pat u (List.mem_reverse.mp hu)).1)
          (fun v hv => hxRadj v (List.mem_reverse.mp hv))
          (fun v hv u hu => ⟨fun hh => ?_, fun hh => by rw [hh.1, hh.2]; exact h2⟩)
          (fun v hv hh => hRP' v (List.mem_reverse.mp hv) (List.mem_reverse.mp hh))
          (fun hh => hxP' (List.mem_reverse.mp hh)) (fun hh => hxR' (List.mem_reverse.mp hh))
        rcases hedge v (List.mem_reverse.mp hv) u (List.mem_reverse.mp hu) hh with ⟨e1, e2⟩ | h
        · rw [e1, e2] at hh; exact absurd hh h1
        · exact h
    exact ⟨R, a', b', r1, r2, ha, hb, hR, hodd, fun f => ⟨hcov f, hRF f⟩, hr1, hr2, hedges.1,
      hedges.2, hs1, hs2, hint, hedge⟩
  rcases SPGT.S9D.knot_attachments_b G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFK
    hnlK with ⟨g, hg, hres⟩ | h2 | h3 | h4
  · exfalso
    obtain ⟨-, -, -, hn2, -⟩ := hres
    simp only [not_forall] at hn2
    obtain ⟨v, hv, hvn⟩ := hn2
    refine hnoP2 g hg v hv ?_
    by_contra h; exact hvn ⟨Or.inr (Or.inl hv), fun hh => h hh.2⟩
  · exfalso
    rcases h2 with h | h | h | h
    · refine S9E_O2kill hmin hK h hP1 hQ1 (uB := y) (Or.inr (Or.inl yQ)) ?_ (hQ1X y yQ)
      intro a' ha' hh
      have e : a = a' := Option.some.inj (ha.symm.trans ha')
      rw [← e] at hh; exact hab ((pat a aP).2.mp hh)
    · refine S9E_O2kill hmin hrev h rP1 rQ1 (uB := x) (Or.inr (Or.inl (List.mem_reverse.mpr xQ)))
        ?_ (hQ1X x xQ)
      intro a' ha' hh
      rw [List.head?_reverse] at ha'
      have e : b = a' := Option.some.inj (hb.symm.trans ha')
      rw [← e] at hh; exact hab.symm ((pat b bP).1.mp hh)
    · refine S9E_O2kill hmin hsw h rP2 hQ2 (uB := x) (Or.inr (Or.inr (List.mem_reverse.mpr xQ)))
        ?_ (hQ1X x xQ)
      intro a' ha' hh
      rw [List.head?_reverse] at ha'
      have e : b2 = a' := Option.some.inj (hb2.symm.trans ha')
      rw [← e] at hh; exact hab2.symm ((pat3 b2 (List.mem_of_getLast? hb2)).1.mp hh)
    · refine S9E_O2kill hmin hsw' h hP2 rQ2 (uB := y) (Or.inr (Or.inr yQ)) ?_ (hQ1X y yQ)
      intro a' ha' hh
      have e : a2 = a' := Option.some.inj (ha2.symm.trans ha')
      rw [← e] at hh; exact hab2 ((pat3 a2 (List.mem_of_mem_head? ha2)).2.mp hh)
  · rcases h3 with h | h | h | h
    · exact main h
    · exact main (S9E_O3rev h)
    · exfalso
      obtain ⟨j, q, hq, hqC⟩ := hQ2r
      exact S9C_genO3 hmin hsw h ⟨j, q, hq, hqC⟩ hs hsF
    · exfalso
      obtain ⟨j, q, hq, hqC⟩ := hQ2r
      exact S9C_genO3 hmin hsw' h ⟨j, q, hq, fun v hv => ⟨List.mem_reverse.mpr (hqC v hv).1,
        (hqC v hv).2⟩⟩ (List.mem_reverse.mpr hs) hsF
  · exfalso
    rcases h4 with h | h | h | h
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4b hK h
      exact hnoP2 g hg v' hv' a2
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4b hrev h
      exact hnoP2 g hg v' (List.mem_reverse.mp hv') a2
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4b hsw h
      exact hnoP2 g hg v (List.mem_reverse.mp hv) a1
    · obtain ⟨g, hg, v, hv, v', hv', a1, a2⟩ := S9C_genO4b hsw' h
      exact hnoP2 g hg v hv a1
theorem S9E_core3 [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hS : IsStriation G L) {F : Set V} (hFdisj : Disjoint F L.verts) (hFconn : IsConnectedSet G F)
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    (h2 : ∀ i i' : Fin L.m, (attachments G L.verts F ∩ L.stripVerts i).Nonempty →
      (attachments G L.verts F ∩ L.stripVerts i').Nonempty → i = i')
    {i : Fin L.m} {p : List V} (hp : IsRung G (L.A i) (L.C i) (L.B i) p) {s : V} (hs : s ∈ p)
    (hsF : ∃ f ∈ F, G.Adj s f) {j : Fin L.n} {q : List V} (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q)
    (hqX : ∀ v ∈ q, ∃ f ∈ F, G.Adj v f) {j₂ : Fin L.n} (hjj : j ≠ j₂) {q₂ : List V}
    (hq₂ : IsRung Gᶜ (L.X j₂) (L.Z j₂) (L.Y j₂) q₂) :
    ∃ g ∈ F, ∃ h ∈ F, ∃ a b : V, p.head? = some a ∧ p.getLast? = some b ∧ g ≠ h ∧
      G.Adj g a ∧ G.Adj h b ∧ (∀ f ∈ F, G.Adj f a → f = g) ∧ (∀ f ∈ F, G.Adj f b → f = h) ∧
      (∀ w ∈ q₂, G.Adj g w ↔ G.Adj a w) ∧ (∀ w ∈ q₂, G.Adj h w ↔ G.Adj b w) ∧
      (∀ f ∈ F, f ≠ g → f ≠ h → ∀ w ∈ q₂, ¬ G.Adj f w) ∧ (∀ w ∈ q₂, ∃ f ∈ F, G.Adj w f) ∧
      (∃ R : List V, IsInducedPath G R ∧ R.head? = some g ∧ R.getLast? = some h ∧
        ∀ f, f ∈ F ↔ f ∈ R) := by
  obtain ⟨i', hi'i, htw⟩ := S9C_exists_twist_i hS hjj i
  obtain ⟨p', hp'⟩ := S9C_exists_rung hS i'
  obtain ⟨P₂, Q₁, Q₂, h2', h3', h4', hK⟩ := S9C_knot hS (Ne.symm hi'i) hjj htw hp hp' hq hq₂
  have m2 : ∀ v, v ∈ P₂ ↔ v ∈ p' := fun v => by rcases h2' with rfl | rfl <;> simp
  have m3 : ∀ v, v ∈ Q₁ ↔ v ∈ q := fun v => by rcases h3' with rfl | rfl <;> simp
  have m4 : ∀ v, v ∈ Q₂ ↔ v ∈ q₂ := fun v => by rcases h4' with rfl | rfl <;> simp
  have hsv : s ∈ L.stripVerts i := S9C_rung_strip hS hp hs
  have hpS : ∀ v ∈ p, v ∈ L.allStripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨i, S9C_rung_strip hS hp hv⟩
  have hP2S : ∀ v ∈ P₂, v ∈ L.allStripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨i', S9C_rung_strip hS hp' ((m2 v).mp hv)⟩
  have hQ1A : ∀ v ∈ Q₁, v ∈ L.allAntistripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨j, S9C_rung_astrip hS hq ((m3 v).mp hv)⟩
  have hQ2A : ∀ v ∈ Q₂, v ∈ L.allAntistripVerts := fun v hv =>
    Set.mem_iUnion.mpr ⟨j₂, S9C_rung_astrip hS hq₂ ((m4 v).mp hv)⟩
  have hKL : ∀ v ∈ knotVerts p P₂ Q₁ Q₂, v ∈ L.verts := by
    rintro v (h | h | h | h)
    · exact Or.inl (hpS v h)
    · exact Or.inl (hP2S v h)
    · exact Or.inr (hQ1A v h)
    · exact Or.inr (hQ2A v h)
  have hFK : Disjoint F (knotVerts p P₂ Q₁ Q₂) :=
    Set.disjoint_left.mpr fun v hv hvK => Set.disjoint_left.mp hFdisj hv (hKL v hvK)
  have hnoP2 : ∀ f ∈ F, ∀ v ∈ P₂, ¬ G.Adj f v := by
    intro f hf v hv hfv
    have hv' : v ∈ L.stripVerts i' := S9C_rung_strip hS hp' ((m2 v).mp hv)
    exact hi'i (h2 i' i ⟨v, ⟨S9C_sv i' hv', f, hf, hfv.symm⟩, hv'⟩ ⟨s, ⟨S9C_sv i hsv, hsF⟩, hsv⟩)
  have hplen := S9C_rung_len (S9C_strip hS i).1 hp
  have hPe : Even p.length := by
    obtain ⟨k, hk⟩ := hS.2.2.2.2.2.1 i p hp
    exact ⟨k + 1, by omega⟩
  obtain ⟨R, a, b, r1, r2, ha, hb, hR, hodd, hFR, hr1, hr2, hr1a, hr2b, hs1, hs2, hint, hedge⟩ :=
    S9E_coreK3 hG hEnl hOv hFconn hmin hK hFK hpS hP2S hQ1A hQ2A hnoP2
      (fun v hv => hqX v ((m3 v).mp hv))
      ⟨j, q, hq, fun v hv => ⟨(m3 v).mpr hv, S9C_av j (S9C_rung_astrip hS hq hv)⟩⟩
      ⟨j₂, q₂, hq₂, fun v hv => ⟨(m4 v).mpr hv, S9C_av j₂ (S9C_rung_astrip hS hq₂ hv)⟩⟩ hs hsF hPe
  have hab : a ≠ b := S9C_ends_ne hp.1 hplen ha hb
  have hRlen : 2 ≤ R.length := by
    obtain ⟨k, hk⟩ := hodd
    have := List.length_pos_iff.mpr hR.1
    omega
  have hr12 : r1 ≠ r2 := S9C_ends_ne hR hRlen hr1 hr2
  have r1R : r1 ∈ R := List.mem_of_mem_head? hr1
  have r2R : r2 ∈ R := List.mem_of_getLast? hr2
  have aP : a ∈ p := List.mem_of_mem_head? ha
  have bP : b ∈ p := List.mem_of_getLast? hb
  have wq : ∀ w ∈ q₂, w ∈ P₂ ∨ w ∈ Q₁ ∨ w ∈ Q₂ := fun w hw => Or.inr (Or.inr ((m4 w).mpr hw))
  refine ⟨r1, (hFR r1).mpr r1R, r2, (hFR r2).mpr r2R, a, b, ha, hb, hr12, hr1a, hr2b, ?_, ?_,
    fun w hw => hs1 w (wq w hw), fun w hw => hs2 w (wq w hw),
    fun f hf h1 h2 w hw => hint f ((hFR f).mp hf) h1 h2 w (wq w hw), ?_, R, hR, hr1, hr2, hFR⟩
  · intro f hf h
    rcases hedge f ((hFR f).mp hf) a aP h with ⟨e, -⟩ | ⟨-, e⟩
    · exact e
    · exact absurd e hab
  · intro f hf h
    rcases hedge f ((hFR f).mp hf) b bP h with ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd e.symm hab
    · exact e
  · intro w hw
    obtain ⟨-, -, -, i4, -, -, -, -, -, -, l4, -, -, -, k2, -, -⟩ := id hK
    obtain ⟨x2, hx2⟩ := S9C_head_some i4.1
    obtain ⟨y2, hy2⟩ := S9C_last_some i4.1
    have pq := (k2 a b x2 y2 ha hb hx2 hy2).2 w ((m4 w).mpr hw)
    by_cases h1 : G.Adj a w
    · exact ⟨r1, (hFR r1).mpr r1R, ((hs1 w (wq w hw)).mpr h1).symm⟩
    · by_cases h2 : G.Adj b w
      · exact ⟨r2, (hFR r2).mpr r2R, ((hs2 w (wq w hw)).mpr h2).symm⟩
      · exact absurd ((pq.2.mp h2).symm.trans (pq.1.mp h1)) (S9C_ends_ne i4 l4 hx2 hy2)
theorem S9E_claim3 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : StrongPerfectGraph.Main.IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (L : Striation V) (hL : IsMaximalStriation G L)
    (F : Set V) (hFdisj : Disjoint F L.verts) (hFconn : StrongPerfectGraph.Main.IsConnectedSet G F)
    (hmin : ∀ F' : Set V, F' ⊂ F → StrongPerfectGraph.Main.IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    (h1 : (∃ v ∈ attachments G L.verts F, v ∈ L.allStripVerts))
    (h2 : (∀ i i' : Fin L.m, (attachments G L.verts F ∩ L.stripVerts i).Nonempty →
      (attachments G L.verts F ∩ L.stripVerts i').Nonempty → i = i')) :
    (∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q →
      ∃ v ∈ q, v ∉ attachments G L.verts F) := by
  intro j q hq
  by_contra hcon
  push_neg at hcon
  have hS := hL.1
  have hqX : ∀ v ∈ q, ∃ f ∈ F, G.Adj v f := fun v hv => (hcon v hv).2
  obtain ⟨s, hsX, hsS⟩ := h1
  obtain ⟨i, hsi⟩ := Set.mem_iUnion.mp hsS
  have hsF := hsX.2
  have hFv : ∀ v ∈ F, v ∉ L.verts := fun v hv => Set.disjoint_left.mp hFdisj hv
  obtain ⟨p, hp, hsp⟩ := S9C_rung_through hS i s hsi
  obtain ⟨j', hj'⟩ := S9C_other_j hS j
  obtain ⟨q', hq'⟩ := S9C_exists_arung hS j'
  have C1 := fun (j₂ : Fin L.n) (hjj : j ≠ j₂) (q₂ : List V)
      (hq₂ : IsRung Gᶜ (L.X j₂) (L.Z j₂) (L.Y j₂) q₂) =>
    S9E_core3 hG hEnl hOv hS hFdisj hFconn hmin h2 hp hsp hsF hq hqX hjj hq₂
  obtain ⟨g, hgF, h, hhF, a, b, ha, hb, hgh, -, -, hgu, hhu, -, -, -, hq'X, R, hR, hRg, hRh, hFR⟩ :=
    C1 j' (Ne.symm hj') q' hq'
  have mim1 : ∀ j₂, j₂ ≠ j → ∀ w ∈ L.antistripVerts j₂, (G.Adj g w ↔ G.Adj a w) ∧
      (G.Adj h w ↔ G.Adj b w) ∧ ∀ f ∈ F, f ≠ g → f ≠ h → ¬ G.Adj f w := by
    intro j₂ hj₂ w hw
    obtain ⟨q₂, hq₂, hwq⟩ := S9C_arung_through hS j₂ w hw
    obtain ⟨g', hg'F, h', hh'F, a', b', ha', hb', -, hg'a, hh'b, -, -, hm1, hm2, hanti, -⟩ :=
      C1 j₂ (Ne.symm hj₂) q₂ hq₂
    have ea : a' = a := Option.some.inj (ha'.symm.trans ha)
    have eb : b' = b := Option.some.inj (hb'.symm.trans hb)
    rw [ea] at hg'a hm1
    rw [eb] at hh'b hm2
    have e1 : g' = g := hgu g' hg'F hg'a
    have e2 : h' = h := hhu h' hh'F hh'b
    rw [e1] at hm1 hanti
    rw [e2] at hm2 hanti
    exact ⟨hm1 w hwq, hm2 w hwq, fun f hf hfg hfh => hanti f hf hfg hfh w hwq⟩
  have mim2 : ∀ w ∈ L.antistripVerts j, (G.Adj g w ↔ G.Adj a w) ∧
      (G.Adj h w ↔ G.Adj b w) ∧ ∀ f ∈ F, f ≠ g → f ≠ h → ¬ G.Adj f w := by
    intro w hw
    obtain ⟨q₂, hq₂, hwq⟩ := S9C_arung_through hS j w hw
    obtain ⟨g', hg'F, h', hh'F, a', b', ha', hb', -, hg'a, hh'b, -, -, hm1, hm2, hanti, -⟩ :=
      S9E_core3 hG hEnl hOv hS hFdisj hFconn hmin h2 hp hsp hsF hq' hq'X hj' hq₂
    have ea : a' = a := Option.some.inj (ha'.symm.trans ha)
    have eb : b' = b := Option.some.inj (hb'.symm.trans hb)
    rw [ea] at hg'a hm1
    rw [eb] at hh'b hm2
    have e1 : g' = g := hgu g' hg'F hg'a
    have e2 : h' = h := hhu h' hh'F hh'b
    rw [e1] at hm1 hanti
    rw [e2] at hm2 hanti
    exact ⟨hm1 w hwq, hm2 w hwq, fun f hf hfg hfh => hanti f hf hfg hfh w hwq⟩
  have mim : ∀ jj, ∀ w ∈ L.antistripVerts jj, (G.Adj g w ↔ G.Adj a w) ∧
      (G.Adj h w ↔ G.Adj b w) ∧ ∀ f ∈ F, f ≠ g → f ≠ h → ¬ G.Adj f w := by
    intro jj w hw
    by_cases hjj : jj = j
    · subst hjj; exact mim2 w hw
    · exact mim1 jj hjj w hw
  have hoth : ∀ v ∈ F, ∀ i', i' ≠ i → ∀ w ∈ L.stripVerts i', ¬ G.Adj v w := by
    intro v hv i' hi' w hw hvw
    exact hi' (h2 i' i ⟨w, ⟨S9C_sv i' hw, v, hv, hvw.symm⟩, hw⟩ ⟨s, hsX, hsi⟩)
  obtain ⟨a0, b0, ha0, hb0, ha0A, hb0B, -⟩ := S9C_rung_ends hp
  have haA : a ∈ L.A i := by rw [Option.some.inj (ha.symm.trans ha0)]; exact ha0A
  have hbB : b ∈ L.B i := by rw [Option.some.inj (hb.symm.trans hb0)]; exact hb0B
  have hgv := hFv g hgF
  have hRr : IsRung G (L.A i ∪ {g}) (L.C i ∪ (F \ {g, h})) (L.B i ∪ {h}) R := by
    refine ⟨hR, g, h, hRg, hRh, fun v hv => ?_, fun v hv => ?_, fun v hv hv1 hv2 => ?_⟩
    · have hvv := hFv v ((hFR v).mpr hv)
      simp only [Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun hh => hh.resolve_left (fun hA => hvv (S9C_sv i (Or.inl (Or.inl hA)))), Or.inr⟩
    · have hvv := hFv v ((hFR v).mpr hv)
      simp only [Set.mem_union, Set.mem_singleton_iff]
      exact ⟨fun hh => hh.resolve_left (fun hB => hvv (S9C_sv i (Or.inr hB))), Or.inr⟩
    · refine Or.inr ⟨(hFR v).mpr hv, fun hh => ?_⟩
      rcases hh with hh | hh
      · exact hv1 hh
      · exact hv2 hh
  have hext := S9E_ext hG hS i {g} (F \ {g, h}) {h}
    (by rintro v (hv | hv | hv)
        · rw [Set.mem_singleton_iff.mp hv]; exact hgv
        · exact hFv v hv.1
        · rw [Set.mem_singleton_iff.mp hv]; exact hFv h hhF)
    (Set.disjoint_left.mpr fun v h1 h2 => h2.2 (Or.inl h1))
    (Set.disjoint_singleton.mpr hgh)
    (Set.disjoint_left.mpr fun v h1 h2 => h2.2 (Or.inr h1))
    (by rintro v (hv | hv | hv) i' hi' w hw
        · rw [Set.mem_singleton_iff.mp hv]; exact hoth g hgF i' hi' w hw
        · exact hoth v hv.1 i' hi' w hw
        · rw [Set.mem_singleton_iff.mp hv]; exact hoth h hhF i' hi' w hw)
    (fun v hv => ⟨a, haA, fun jj w hw => by rw [Set.mem_singleton_iff.mp hv]; exact (mim jj w hw).1⟩)
    (fun v hv => ⟨b, hbB, fun jj w hw => by
      rw [Set.mem_singleton_iff.mp hv]; exact (mim jj w hw).2.1⟩)
    (fun v hv jj w hw => (mim jj w hw).2.2 v hv.1 (fun e => hv.2 (Or.inl e))
      (fun e => hv.2 (Or.inr e)))
    (by rintro v (hv | hv | hv)
        · refine ⟨R, hRr, ?_⟩; rw [Set.mem_singleton_iff.mp hv]; exact List.mem_of_mem_head? hRg
        · exact ⟨R, hRr, (hFR v).mp hv.1⟩
        · refine ⟨R, hRr, ?_⟩; rw [Set.mem_singleton_iff.mp hv]; exact List.mem_of_getLast? hRh)
  exact S9E_contra hL hext (Or.inl (Or.inl rfl)) hgv
end S9E3
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
def S9E_EP {V : Type*} (G : SimpleGraph V) (r1 r2 : V) (Q : List V) : Prop :=
  ∀ x y, Q.head? = some x → Q.getLast? = some y →
    ((G.Adj r1 x ∧ ¬ G.Adj r2 x ∧ G.Adj r2 y ∧ ¬ G.Adj r1 y) ∨
      (G.Adj r2 x ∧ ¬ G.Adj r1 x ∧ G.Adj r1 y ∧ ¬ G.Adj r2 y)) ∧
    ∀ w ∈ Q, w ≠ x → w ≠ y → G.Adj r1 w ∧ G.Adj r2 w
section S9E1a
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9E_EP_swap {r1 r2 : V} {Q : List V} (h : S9E_EP G r1 r2 Q) : S9E_EP G r2 r1 Q := by
  intro x y hx hy
  obtain ⟨h1, h2⟩ := h x y hx hy
  refine ⟨?_, fun w hw a b => (h2 w hw a b).symm⟩
  rcases h1 with h | h
  · exact Or.inr h
  · exact Or.inl h
theorem S9E_EP_rev {r1 r2 : V} {Q : List V} (h : S9E_EP G r1 r2 Q.reverse) : S9E_EP G r1 r2 Q := by
  intro x y hx hy
  obtain ⟨h1, h2⟩ := h y x (by rw [List.head?_reverse]; exact hy) (by rw [List.getLast?_reverse]; exact hx)
  refine ⟨?_, fun w hw a b => h2 w (List.mem_reverse.mpr hw) b a⟩
  rcases h1 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact Or.inr ⟨c, d, a, b⟩
  · exact Or.inl ⟨c, d, a, b⟩
theorem S9E_EPof {P Q : List V} {a b r1 r2 : V} (hpat : KnotPattern G P Q) (ha : P.head? = some a)
    (hb : P.getLast? = some b) (hab : a ≠ b) (h1 : ∀ w ∈ Q, G.Adj r1 w ↔ G.Adj a w)
    (h2 : ∀ w ∈ Q, G.Adj r2 w ↔ G.Adj b w) : S9E_EP G r1 r2 Q := by
  intro x y hx hy
  obtain ⟨p1, p2⟩ := hpat a b x y ha hb hx hy
  have aP : a ∈ P := List.mem_of_mem_head? ha
  have bP : b ∈ P := List.mem_of_getLast? hb
  have xQ : x ∈ Q := List.mem_of_mem_head? hx
  have yQ : y ∈ Q := List.mem_of_getLast? hy
  refine ⟨Or.inl ⟨(h1 x xQ).mpr ((p1 a aP).1.mpr rfl), fun h => hab.symm ((p1 b bP).1.mp ((h2 x xQ).mp h)),
    (h2 y yQ).mpr ((p1 b bP).2.mpr rfl), fun h => hab ((p1 a aP).2.mp ((h1 y yQ).mp h))⟩,
    fun w hw hwx hwy => ⟨(h1 w hw).mpr ?_, (h2 w hw).mpr ?_⟩⟩
  · by_contra h; exact hwy ((p2 w hw).1.mp h)
  · by_contra h; exact hwx ((p2 w hw).2.mp h)
theorem S9E_EP_adj {r1 r2 : V} {Q : List V} (h : S9E_EP G r1 r2 Q) (hQ : Q ≠ []) :
    (∃ w ∈ Q, G.Adj r1 w) ∧ (∃ w ∈ Q, G.Adj r2 w) := by
  obtain ⟨x, hx⟩ := S9C_head_some hQ
  obtain ⟨y, hy⟩ := S9C_last_some hQ
  have xQ : x ∈ Q := List.mem_of_mem_head? hx
  have yQ : y ∈ Q := List.mem_of_getLast? hy
  rcases (h x y hx hy).1 with ⟨a, -, c, -⟩ | ⟨a, -, c, -⟩
  · exact ⟨⟨x, xQ, a⟩, ⟨y, yQ, c⟩⟩
  · exact ⟨⟨y, yQ, c⟩, ⟨x, xQ, a⟩⟩
theorem S9E_EP_cover {r1 r2 : V} {Q : List V} (h : S9E_EP G r1 r2 Q) :
    ∀ w ∈ Q, G.Adj r1 w ∨ G.Adj r2 w := by
  intro w hw
  obtain ⟨x, hx⟩ := S9C_head_some (List.ne_nil_of_mem hw)
  obtain ⟨y, hy⟩ := S9C_last_some (List.ne_nil_of_mem hw)
  obtain ⟨h1, h2⟩ := h x y hx hy
  by_cases hwx : w = x
  · rw [hwx]; rcases h1 with ⟨a, -⟩ | ⟨a, -⟩
    · exact Or.inl a
    · exact Or.inr a
  by_cases hwy : w = y
  · rw [hwy]; rcases h1 with ⟨-, -, c, -⟩ | ⟨-, -, c, -⟩
    · exact Or.inr c
    · exact Or.inl c
  exact Or.inl (h2 w hw hwx hwy).1
theorem S9E_O3R {F : Set V}
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {A B C D : List V} (hK : IsKnot G A B C D) (hO : KnotOutcome3 G A B C D F)
    (hcr : ∃ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q ∧
      ∀ v ∈ q, (v ∈ C ∨ v ∈ D) ∧ v ∈ L.verts) :
    ∃ (R : List V) (a b r1 r2 : V), A.head? = some a ∧ A.getLast? = some b ∧ IsInducedPath G R ∧
      Odd (R.length - 1) ∧ (∀ f, f ∈ F ↔ f ∈ R) ∧ R.head? = some r1 ∧ R.getLast? = some r2 ∧
      (∀ w, (w ∈ B ∨ w ∈ C ∨ w ∈ D) → (G.Adj r1 w ↔ G.Adj a w)) ∧
      (∀ w, (w ∈ B ∨ w ∈ C ∨ w ∈ D) → (G.Adj r2 w ↔ G.Adj b w)) ∧
      (∀ v ∈ R, v ≠ r1 → v ≠ r2 → ∀ w, (w ∈ B ∨ w ∈ C ∨ w ∈ D) → ¬ G.Adj v w) := by
  obtain ⟨R, a, b, r1, r2, ha, hb, hR, hodd, hRF, hr1, hr2, hs1, hs2, hint, -⟩ := hO
  refine ⟨R, a, b, r1, r2, ha, hb, hR, hodd, fun f => ⟨fun hf => ?_, hRF f⟩, hr1, hr2, hs1, hs2, hint⟩
  obtain ⟨i1, -, i3, i4, -, -, -, l1, -, -, -, -, -, k1, k2, -, -⟩ := hK
  have hab : a ≠ b := S9C_ends_ne i1 l1 ha hb
  have r1R : r1 ∈ R := List.mem_of_mem_head? hr1
  have r2R : r2 ∈ R := List.mem_of_getLast? hr2
  have cover : ∀ w, (w ∈ C ∨ w ∈ D) → G.Adj r1 w ∨ G.Adj r2 w := by
    intro w hw
    rcases hw with hw | hw
    · have hEP := S9E_EPof k1 ha hb hab (fun w hw => hs1 w (Or.inr (Or.inl hw)))
        (fun w hw => hs2 w (Or.inr (Or.inl hw)))
      exact S9E_EP_cover hEP w hw
    · have hEP := S9E_EPof k2 ha hb hab (fun w hw => hs1 w (Or.inr (Or.inr hw)))
        (fun w hw => hs2 w (Or.inr (Or.inr hw)))
      exact S9E_EP_cover hEP w hw
  by_contra hfR
  have hnl : ¬ IsLocalForStriation G L (attachments G L.verts {v | v ∈ R}) := by
    intro hloc
    obtain ⟨j, q, hq, hqC⟩ := hcr
    obtain ⟨v, hv, hvn⟩ := hloc.2.2.1 j q hq
    apply hvn
    refine ⟨(hqC v hv).2, ?_⟩
    rcases cover v (hqC v hv).1 with h | h
    · exact ⟨r1, r1R, h.symm⟩
    · exact ⟨r2, r2R, h.symm⟩
  refine hnl (hmin _ (Set.ssubset_iff_subset_ne.mpr ⟨fun v hv => hRF v hv, fun e => hfR ?_⟩)
    (S9C_conn_ip hR))
  have : f ∈ {v | v ∈ R} := by rw [e]; exact hf
  exact this
theorem S9E_coreK1 [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    {F : Set V} (hFconn : IsConnectedSet G F)
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    {P₁ P₂ Q₁ Q₂ : List V} (hK : IsKnot G P₁ P₂ Q₁ Q₂)
    (hFK : Disjoint F (knotVerts P₁ P₂ Q₁ Q₂))
    (hnoP : ∀ f ∈ F, ∀ v, (v ∈ P₁ ∨ v ∈ P₂) → ¬ G.Adj f v)
    (hQ1X : ∀ v ∈ Q₁, ∃ f ∈ F, G.Adj v f)
    (hQ1r : ∃ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q ∧
      ∀ v ∈ q, v ∈ Q₁ ∧ v ∈ L.verts) :
    ∃ (R : List V) (r1 r2 : V), IsInducedPath G R ∧ Odd (R.length - 1) ∧ (∀ f, f ∈ F ↔ f ∈ R) ∧
      R.head? = some r1 ∧ R.getLast? = some r2 ∧
      (∀ v ∈ R, v ≠ r1 → v ≠ r2 → ∀ w, (w ∈ Q₁ ∨ w ∈ Q₂) → ¬ G.Adj v w) ∧
      S9E_EP G r1 r2 Q₁ ∧ S9E_EP G r1 r2 Q₂ := by
  obtain ⟨i1, i2, -, -, -, -, -, l1, l2, -, -, -, -, -, -, k3, k4⟩ := id hK
  have hnlK : ¬ IsLocalForKnot G P₁ P₂ Q₁ Q₂ (attachments G (knotVerts P₁ P₂ Q₁ Q₂) F) := by
    intro hloc
    exact hloc.2.2.1 (fun v hv => ⟨Or.inr (Or.inr (Or.inl hv)), hQ1X v hv⟩)
  have hrev := S9C_knot_rev hK
  have hsw := S9C_knot_swap hK
  have hsw' : IsKnot G P₂ P₁.reverse Q₂.reverse Q₁ := by
    have := S9C_knot_rev hsw; simpa using this
  have direct : KnotOutcome3 G P₁ P₂ Q₁ Q₂ F → ∃ (R : List V) (r1 r2 : V), IsInducedPath G R ∧
      Odd (R.length - 1) ∧ (∀ f, f ∈ F ↔ f ∈ R) ∧ R.head? = some r1 ∧ R.getLast? = some r2 ∧
      (∀ v ∈ R, v ≠ r1 → v ≠ r2 → ∀ w, (w ∈ Q₁ ∨ w ∈ Q₂) → ¬ G.Adj v w) ∧
      S9E_EP G r1 r2 Q₁ ∧ S9E_EP G r1 r2 Q₂ := by
    intro h
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, k1, k2, -, -⟩ := id hK
    obtain ⟨j0, q, hq, hqC⟩ := hQ1r
    obtain ⟨R, a, b, r1, r2, ha, hb, hR, hodd, hFR, hr1, hr2, hs1, hs2, hint⟩ :=
      S9E_O3R hmin hK h ⟨j0, q, hq, fun v hv => ⟨Or.inl (hqC v hv).1, (hqC v hv).2⟩⟩
    have hab : a ≠ b := S9C_ends_ne i1 l1 ha hb
    exact ⟨R, r1, r2, hR, hodd, hFR, hr1, hr2,
      fun v hv h1 h2 w hw => hint v hv h1 h2 w (Or.inr hw),
      S9E_EPof k1 ha hb hab (fun w hw => hs1 w (Or.inr (Or.inl hw))) (fun w hw => hs2 w (Or.inr (Or.inl hw))),
      S9E_EPof k2 ha hb hab (fun w hw => hs1 w (Or.inr (Or.inr hw))) (fun w hw => hs2 w (Or.inr (Or.inr hw)))⟩
  have swapd : KnotOutcome3 G P₂.reverse P₁ Q₂ Q₁.reverse F → ∃ (R : List V) (r1 r2 : V),
      IsInducedPath G R ∧
      Odd (R.length - 1) ∧ (∀ f, f ∈ F ↔ f ∈ R) ∧ R.head? = some r1 ∧ R.getLast? = some r2 ∧
      (∀ v ∈ R, v ≠ r1 → v ≠ r2 → ∀ w, (w ∈ Q₁ ∨ w ∈ Q₂) → ¬ G.Adj v w) ∧
      S9E_EP G r1 r2 Q₁ ∧ S9E_EP G r1 r2 Q₂ := by
    intro h
    obtain ⟨q', hq⟩ := hQ1r
    obtain ⟨q, hq, hqC⟩ := hq
    obtain ⟨R, a, b, r1, r2, ha, hb, hR, hodd, hFR, hr1, hr2, hs1, hs2, hint⟩ :=
      S9E_O3R hmin hsw h ⟨q', q, hq, fun v hv => ⟨Or.inr (List.mem_reverse.mpr (hqC v hv).1),
        (hqC v hv).2⟩⟩
    rw [List.head?_reverse] at ha
    rw [List.getLast?_reverse] at hb
    have hba : b ≠ a := S9C_ends_ne i2 l2 hb ha
    have e1 := S9E_EPof k3 hb ha hba (fun w hw => hs2 w (Or.inr (Or.inr (List.mem_reverse.mpr hw))))
      (fun w hw => hs1 w (Or.inr (Or.inr (List.mem_reverse.mpr hw))))
    have e2 := S9E_EPof k4 hb ha hba
      (fun w hw => hs2 w (Or.inr (Or.inl (List.mem_reverse.mp hw))))
      (fun w hw => hs1 w (Or.inr (Or.inl (List.mem_reverse.mp hw))))
    exact ⟨R, r1, r2, hR, hodd, hFR, hr1, hr2,
      fun v hv h1 h2 w hw => hint v hv h1 h2 w (by
        rcases hw with hw | hw
        · exact Or.inr (Or.inr (List.mem_reverse.mpr hw))
        · exact Or.inr (Or.inl hw)),
      S9E_EP_swap e1, S9E_EP_swap (S9E_EP_rev e2)⟩
  rcases SPGT.S9D.knot_attachments_b G hG P₁ P₂ Q₁ Q₂ hK hEnl hOv F hFconn hFK
    hnlK with ⟨g, hg, hres⟩ | h2 | h3 | h4
  · exfalso
    obtain ⟨-, -, -, hn2, -⟩ := hres
    simp only [not_forall] at hn2
    obtain ⟨v, hv, hvn⟩ := hn2
    refine hnoP g hg v (Or.inr hv) ?_
    by_contra h; exact hvn ⟨Or.inr (Or.inl hv), fun hh => h hh.2⟩
  · exfalso
    rcases h2 with h | h | h | h
    · obtain ⟨R, -, -, r2, -, -, hRF, -, hr2, -, -, ⟨u, hu, -, hr2u⟩, -⟩ := h
      exact hnoP r2 (hRF r2 (List.mem_of_getLast? hr2)) u (Or.inl hu) hr2u
    · obtain ⟨R, -, -, r2, -, -, hRF, -, hr2, -, -, ⟨u, hu, -, hr2u⟩, -⟩ := h
      exact hnoP r2 (hRF r2 (List.mem_of_getLast? hr2)) u (Or.inl (List.mem_reverse.mp hu)) hr2u
    · obtain ⟨R, -, -, r2, -, -, hRF, -, hr2, -, -, ⟨u, hu, -, hr2u⟩, -⟩ := h
      exact hnoP r2 (hRF r2 (List.mem_of_getLast? hr2)) u (Or.inr (List.mem_reverse.mp hu)) hr2u
    · obtain ⟨R, -, -, r2, -, -, hRF, -, hr2, -, -, ⟨u, hu, -, hr2u⟩, -⟩ := h
      exact hnoP r2 (hRF r2 (List.mem_of_getLast? hr2)) u (Or.inr hu) hr2u
  · rcases h3 with h | h | h | h
    · exact direct h
    · exact direct (S9E_O3rev h)
    · exact swapd h
    · refine swapd (S9E_O3rev (P₁ := P₂.reverse) (Q₂ := Q₁.reverse) ?_)
      rw [List.reverse_reverse, List.reverse_reverse]; exact h
  · exfalso
    rcases h4 with h | h | h | h
    · obtain ⟨g, hg, v, hv, -, -, a1, -⟩ := S9C_genO4b hK h
      exact hnoP g hg v (Or.inl hv) a1
    · obtain ⟨g, hg, v, hv, -, -, a1, -⟩ := S9C_genO4b hrev h
      exact hnoP g hg v (Or.inl (List.mem_reverse.mp hv)) a1
    · obtain ⟨g, hg, v, hv, -, -, a1, -⟩ := S9C_genO4b hsw h
      exact hnoP g hg v (Or.inr (List.mem_reverse.mp hv)) a1
    · obtain ⟨g, hg, v, hv, -, -, a1, -⟩ := S9C_genO4b hsw' h
      exact hnoP g hg v (Or.inr hv) a1
end S9E1a
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
section S9E1b
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9E_core1 [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hS : IsStriation G L) {F : Set V} (hFdisj : Disjoint F L.verts) (hFconn : IsConnectedSet G F)
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    (hFS : ∀ f ∈ F, ∀ w ∈ L.allStripVerts, ¬ G.Adj f w)
    {j : Fin L.n} {q : List V} (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q)
    (hqX : ∀ v ∈ q, ∃ f ∈ F, G.Adj v f) {j₂ : Fin L.n} (hjj : j ≠ j₂) {q₂ : List V}
    (hq₂ : IsRung Gᶜ (L.X j₂) (L.Z j₂) (L.Y j₂) q₂) :
    ∃ (R : List V) (r1 r2 : V), IsInducedPath G R ∧ Odd (R.length - 1) ∧ (∀ f, f ∈ F ↔ f ∈ R) ∧
      R.head? = some r1 ∧ R.getLast? = some r2 ∧
      (∀ v ∈ R, v ≠ r1 → v ≠ r2 → ∀ w, (w ∈ q ∨ w ∈ q₂) → ¬ G.Adj v w) ∧
      S9E_EP G r1 r2 q ∧ S9E_EP G r1 r2 q₂ := by
  obtain ⟨i, -⟩ := S9C_other_i hS ⟨0, by have := hS.2.2.2.2.2.2.2.1; omega⟩
  obtain ⟨i', hi'i, htw⟩ := S9C_exists_twist_i hS hjj i
  obtain ⟨p, hp⟩ := S9C_exists_rung hS i
  obtain ⟨p', hp'⟩ := S9C_exists_rung hS i'
  obtain ⟨P₂, Q₁, Q₂, h2', h3', h4', hK⟩ := S9C_knot hS (Ne.symm hi'i) hjj htw hp hp' hq hq₂
  have m2 : ∀ v, v ∈ P₂ ↔ v ∈ p' := fun v => by rcases h2' with rfl | rfl <;> simp
  have m3 : ∀ v, v ∈ Q₁ ↔ v ∈ q := fun v => by rcases h3' with rfl | rfl <;> simp
  have m4 : ∀ v, v ∈ Q₂ ↔ v ∈ q₂ := fun v => by rcases h4' with rfl | rfl <;> simp
  have hKL : ∀ v ∈ knotVerts p P₂ Q₁ Q₂, v ∈ L.verts := by
    rintro v (h | h | h | h)
    · exact S9C_sv i (S9C_rung_strip hS hp h)
    · exact S9C_sv i' (S9C_rung_strip hS hp' ((m2 v).mp h))
    · exact S9C_av j (S9C_rung_astrip hS hq ((m3 v).mp h))
    · exact S9C_av j₂ (S9C_rung_astrip hS hq₂ ((m4 v).mp h))
  have hFK : Disjoint F (knotVerts p P₂ Q₁ Q₂) :=
    Set.disjoint_left.mpr fun v hv hvK => Set.disjoint_left.mp hFdisj hv (hKL v hvK)
  have hnoP : ∀ f ∈ F, ∀ v, (v ∈ p ∨ v ∈ P₂) → ¬ G.Adj f v := by
    rintro f hf v (hv | hv)
    · exact hFS f hf v (Set.mem_iUnion.mpr ⟨i, S9C_rung_strip hS hp hv⟩)
    · exact hFS f hf v (Set.mem_iUnion.mpr ⟨i', S9C_rung_strip hS hp' ((m2 v).mp hv)⟩)
  obtain ⟨R, r1, r2, hR, hodd, hFR, hr1, hr2, hint, e1, e2⟩ :=
    S9E_coreK1 hG hEnl hOv hFconn hmin hK hFK hnoP (fun v hv => hqX v ((m3 v).mp hv))
      ⟨j, q, hq, fun v hv => ⟨(m3 v).mpr hv, S9C_av j (S9C_rung_astrip hS hq hv)⟩⟩
  refine ⟨R, r1, r2, hR, hodd, hFR, hr1, hr2, fun v hv h1 h2 w hw => hint v hv h1 h2 w (by
    rcases hw with hw | hw
    · exact Or.inl ((m3 w).mpr hw)
    · exact Or.inr ((m4 w).mpr hw)), ?_, ?_⟩
  · rcases h3' with rfl | rfl
    · exact e1
    · exact S9E_EP_rev e1
  · rcases h4' with rfl | rfl
    · exact e2
    · exact S9E_EP_rev e2
theorem S9E_align {F : Set V} {R0 R' qb : List V} {f1 fk r1 r2 : V}
    (hF0 : ∀ f, f ∈ F ↔ f ∈ R0) (hF' : ∀ f, f ∈ F ↔ f ∈ R')
    (h1 : R'.head? = some r1) (h2 : R'.getLast? = some r2) (h12 : r1 ≠ r2)
    (hint0 : ∀ v ∈ R0, v ≠ f1 → v ≠ fk → ∀ w ∈ qb, ¬ G.Adj v w) (hEP : S9E_EP G r1 r2 qb)
    (hqb : qb ≠ []) : (r1 = f1 ∧ r2 = fk) ∨ (r1 = fk ∧ r2 = f1) := by
  obtain ⟨⟨w1, hw1, a1⟩, ⟨w2, hw2, a2⟩⟩ := S9E_EP_adj hEP hqb
  have r1R0 : r1 ∈ R0 := (hF0 r1).mp ((hF' r1).mpr (List.mem_of_mem_head? h1))
  have r2R0 : r2 ∈ R0 := (hF0 r2).mp ((hF' r2).mpr (List.mem_of_getLast? h2))
  have c1 : r1 = f1 ∨ r1 = fk := by
    by_contra hc; push_neg at hc; exact hint0 r1 r1R0 hc.1 hc.2 w1 hw1 a1
  have c2 : r2 = f1 ∨ r2 = fk := by
    by_contra hc; push_neg at hc; exact hint0 r2 r2R0 hc.1 hc.2 w2 hw2 a2
  rcases c1 with e1 | e1 <;> rcases c2 with e2 | e2
  · exact absurd (e1.trans e2.symm) h12
  · exact Or.inl ⟨e1, e2⟩
  · exact Or.inr ⟨e1, e2⟩
  · exact absurd (e1.trans e2.symm) h12
theorem S9E_c1facts [Fintype V] [DecidableEq V] (hG : IsBerge G)
    (hEnl : ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.EnlargementAppears (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hOv : ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) G ∧
      ¬ StrongPerfectGraph.LineGraph.HasOvershadowedAppearance (⊤ : SimpleGraph (Fin 4)) Gᶜ)
    (hS : IsStriation G L) {F : Set V} (hFdisj : Disjoint F L.verts) (hFconn : IsConnectedSet G F)
    (hmin : ∀ F' : Set V, F' ⊂ F → IsConnectedSet G F' →
      IsLocalForStriation G L (attachments G L.verts F'))
    (hFS : ∀ f ∈ F, ∀ w ∈ L.allStripVerts, ¬ G.Adj f w)
    {j₁ : Fin L.n} {q₁ : List V} (hq₁ : IsRung Gᶜ (L.X j₁) (L.Z j₁) (L.Y j₁) q₁)
    (hq₁X : ∀ v ∈ q₁, ∃ f ∈ F, G.Adj v f) :
    ∃ (R : List V) (f1 fk : V), IsInducedPath G R ∧ Odd (R.length - 1) ∧ (∀ f, f ∈ F ↔ f ∈ R) ∧
      R.head? = some f1 ∧ R.getLast? = some fk ∧
      (∀ v ∈ R, v ≠ f1 → v ≠ fk → ∀ w ∈ L.allAntistripVerts, ¬ G.Adj v w) ∧
      (∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → S9E_EP G f1 fk q) := by
  obtain ⟨j', hj'⟩ := S9C_other_j hS j₁
  obtain ⟨q', hq'⟩ := S9C_exists_arung hS j'
  obtain ⟨R, f1, fk, hR, hodd, hFR, hf1, hfk, hint0, e1, e2⟩ :=
    S9E_core1 hG hEnl hOv hS hFdisj hFconn hmin hFS hq₁ hq₁X (Ne.symm hj') hq'
  have hRl : 2 ≤ R.length := by
    obtain ⟨k, hk⟩ := hodd
    have := List.length_pos_iff.mpr hR.1
    omega
  have h1k : f1 ≠ fk := S9C_ends_ne hR hRl hf1 hfk
  have f1F : f1 ∈ F := (hFR f1).mpr (List.mem_of_mem_head? hf1)
  have fkF : fk ∈ F := (hFR fk).mpr (List.mem_of_getLast? hfk)
  have hq'X : ∀ v ∈ q', ∃ f ∈ F, G.Adj v f := by
    intro v hv
    rcases S9E_EP_cover e2 v hv with h | h
    · exact ⟨f1, f1F, h.symm⟩
    · exact ⟨fk, fkF, h.symm⟩
  have transfer : ∀ (qb q : List V) (R' : List V) (r1 r2 : V), qb ≠ [] →
      (∀ v ∈ R, v ≠ f1 → v ≠ fk → ∀ w ∈ qb, ¬ G.Adj v w) →
      (∀ f, f ∈ F ↔ f ∈ R') → R'.head? = some r1 → R'.getLast? = some r2 → r1 ≠ r2 →
      (∀ v ∈ R', v ≠ r1 → v ≠ r2 → ∀ w, (w ∈ qb ∨ w ∈ q) → ¬ G.Adj v w) →
      S9E_EP G r1 r2 qb → S9E_EP G r1 r2 q →
      S9E_EP G f1 fk q ∧ ∀ v ∈ R, v ≠ f1 → v ≠ fk → ∀ w ∈ q, ¬ G.Adj v w := by
    intro qb q R' r1 r2 hqb hint0' hF' h1 h2 h12 hint' hEb hEq
    rcases S9E_align hFR hF' h1 h2 h12 hint0' hEb hqb with ⟨a, b⟩ | ⟨a, b⟩
    · subst a; subst b
      refine ⟨hEq, fun v hv hv1 hv2 w hw => hint' v ((hF' v).mp ((hFR v).mpr hv)) hv1 hv2 w (Or.inr hw)⟩
    · subst a; subst b
      refine ⟨S9E_EP_swap hEq, fun v hv hv1 hv2 w hw =>
        hint' v ((hF' v).mp ((hFR v).mpr hv)) hv2 hv1 w (Or.inr hw)⟩
  have gen : ∀ (j : Fin L.n) (q : List V), IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q →
      S9E_EP G f1 fk q ∧ ∀ v ∈ R, v ≠ f1 → v ≠ fk → ∀ w ∈ q, ¬ G.Adj v w := by
    intro j q hq
    by_cases hj : j = j₁
    · subst hj
      obtain ⟨R', r1, r2, hR', hodd', hF', h1, h2, hint', eb, eq⟩ :=
        S9E_core1 hG hEnl hOv hS hFdisj hFconn hmin hFS hq' hq'X hj' hq
      have hl : 2 ≤ R'.length := by
        obtain ⟨k, hk⟩ := hodd'
        have := List.length_pos_iff.mpr hR'.1
        omega
      exact transfer q' q R' r1 r2 hq'.1.1
        (fun v hv hv1 hv2 w hw => hint0 v hv hv1 hv2 w (Or.inr hw)) hF' h1 h2
        (S9C_ends_ne hR' hl h1 h2) hint' eb eq
    · obtain ⟨R', r1, r2, hR', hodd', hF', h1, h2, hint', eb, eq⟩ :=
        S9E_core1 hG hEnl hOv hS hFdisj hFconn hmin hFS hq₁ hq₁X (Ne.symm hj) hq
      have hl : 2 ≤ R'.length := by
        obtain ⟨k, hk⟩ := hodd'
        have := List.length_pos_iff.mpr hR'.1
        omega
      exact transfer q₁ q R' r1 r2 hq₁.1.1
        (fun v hv hv1 hv2 w hw => hint0 v hv hv1 hv2 w (Or.inl hw)) hF' h1 h2
        (S9C_ends_ne hR' hl h1 h2) hint' eb eq
  refine ⟨R, f1, fk, hR, hodd, hFR, hf1, hfk, fun v hv hv1 hv2 w hw => ?_, fun j q hq => (gen j q hq).1⟩
  obtain ⟨j, hwj⟩ := Set.mem_iUnion.mp hw
  obtain ⟨q, hq, hwq⟩ := S9C_arung_through hS j w hwj
  exact (gen j q hq).2 v hv hv1 hv2 w hwq
end S9E1b
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
def S9E_off {V : Type*} (G : SimpleGraph V) (L : Striation V) (f1 : V) (c : Fin L.n × Bool) :
    Set V :=
  {v | ∃ q : List V, IsRung Gᶜ (L.X c.1) (L.Z c.1) (L.Y c.1) q ∧ v ∈ q ∧
    ∃ x, q.head? = some x ∧ (G.Adj f1 x ↔ c.2 = true)}
noncomputable def S9E_J {V : Type*} (G : SimpleGraph V) (L : Striation V) (f1 : V) :
    Finset (Fin L.n × Bool) := by
  classical exact Finset.univ.filter (fun c => (S9E_off G L f1 c).Nonempty)
noncomputable def S9E_ix {V : Type*} (G : SimpleGraph V) (L : Striation V) (f1 : V)
    (k : Fin (S9E_J G L f1).card) : Fin L.n × Bool := ((S9E_J G L f1).equivFin.symm k).1
noncomputable def S9E_new {V : Type*} (G : SimpleGraph V) (L : Striation V) (R : List V)
    (f1 fk : V) : Striation V where
  m := L.m + 1
  n := (S9E_J G L f1).card
  A := Fin.cons (α := fun _ => Set V) {f1} L.A
  C := Fin.cons (α := fun _ => Set V) {v | v ∈ R ∧ v ≠ f1 ∧ v ≠ fk} L.C
  B := Fin.cons (α := fun _ => Set V) {fk} L.B
  X := fun k => L.X (S9E_ix G L f1 k).1 ∩ S9E_off G L f1 (S9E_ix G L f1 k)
  Z := fun k => L.Z (S9E_ix G L f1 k).1 ∩ S9E_off G L f1 (S9E_ix G L f1 k)
  Y := fun k => L.Y (S9E_ix G L f1 k).1 ∩ S9E_off G L f1 (S9E_ix G L f1 k)
section S9E1c
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9E_mem_J {f1 : V} {c : Fin L.n × Bool} :
    c ∈ S9E_J G L f1 ↔ (S9E_off G L f1 c).Nonempty := by
  classical
  unfold S9E_J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
theorem S9E_ix_mem {f1 : V} (k : Fin (S9E_J G L f1).card) : S9E_ix G L f1 k ∈ S9E_J G L f1 :=
  ((S9E_J G L f1).equivFin.symm k).2
theorem S9E_ix_surj {f1 : V} {c : Fin L.n × Bool} (hc : c ∈ S9E_J G L f1) :
    ∃ k, S9E_ix G L f1 k = c :=
  ⟨(S9E_J G L f1).equivFin ⟨c, hc⟩, by simp [S9E_ix]⟩
theorem S9E_ix_inj {f1 : V} {k k' : Fin (S9E_J G L f1).card}
    (h : S9E_ix G L f1 k = S9E_ix G L f1 k') : k = k' := by
  have : (S9E_J G L f1).equivFin.symm k = (S9E_J G L f1).equivFin.symm k' := Subtype.ext h
  exact (S9E_J G L f1).equivFin.symm.injective this
theorem S9E_side (hS : IsStriation G L) {f1 fk : V}
    (hEP : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → S9E_EP G f1 fk q)
    {c : Fin L.n × Bool} {v : V} (hv : v ∈ S9E_off G L f1 c) :
    (v ∈ L.X c.1 → (G.Adj f1 v ↔ c.2 = true) ∧ (G.Adj fk v ↔ ¬ c.2 = true)) ∧
    (v ∈ L.Y c.1 → (G.Adj f1 v ↔ ¬ c.2 = true) ∧ (G.Adj fk v ↔ c.2 = true)) ∧
    (v ∈ L.Z c.1 → G.Adj f1 v ∧ G.Adj fk v) := by
  obtain ⟨q, hq, hvq, x, hx, hxb⟩ := hv
  obtain ⟨x', y, hx', hy, hxX, hyY, hX, hY, -⟩ := S9C_rung_ends hq
  have e : x' = x := Option.some.inj (hx'.symm.trans hx)
  subst e
  obtain ⟨h1, h2⟩ := hEP c.1 q hq x' y hx hy
  obtain ⟨dXY, dXZ, dYZ, -⟩ := S9C_astrip hS c.1
  refine ⟨fun hvX => ?_, fun hvY => ?_, fun hvZ => ?_⟩
  · have := (hX v hvq).mp hvX
    subst this
    rcases h1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> tauto
  · have := (hY v hvq).mp hvY
    subst this
    rcases h1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> tauto
  · refine h2 v hvq (fun e => ?_) (fun e => ?_)
    · rw [e] at hvZ; exact Set.disjoint_left.mp dXZ hxX hvZ
    · rw [e] at hvZ; exact Set.disjoint_left.mp dYZ hyY hvZ
theorem S9E_off_sub (hS : IsStriation G L) {f1 : V} {c : Fin L.n × Bool} {v : V}
    (hv : v ∈ S9E_off G L f1 c) : v ∈ L.antistripVerts c.1 := by
  obtain ⟨q, hq, hvq, -⟩ := hv
  exact S9C_rung_astrip hS hq hvq
theorem S9E_off_wit {f1 : V} {j : Fin L.n} {b : Bool} {q : List V}
    (hq : IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q) {x : V} (hx : q.head? = some x)
    (hxb : G.Adj f1 x ↔ b = true) : ∀ v ∈ q, v ∈ S9E_off G L f1 (j, b) :=
  fun v hv => ⟨q, hq, hv, x, hx, hxb⟩
theorem S9E_off_cover (hS : IsStriation G L) {f1 : V} {j : Fin L.n} {v : V}
    (hv : v ∈ L.antistripVerts j) : ∃ b, v ∈ S9E_off G L f1 (j, b) := by
  obtain ⟨q, hq, hvq⟩ := S9C_arung_through hS j v hv
  obtain ⟨x, hx⟩ := S9C_head_some hq.1.1
  by_cases h : G.Adj f1 x
  · exact ⟨true, S9E_off_wit hq hx (by simp [h]) v hvq⟩
  · exact ⟨false, S9E_off_wit hq hx (by simp [h]) v hvq⟩
theorem S9E_off_rung {O X Z Y : Set V} {q : List V}
    (h : IsRung Gᶜ (X ∩ O) (Z ∩ O) (Y ∩ O) q) : IsRung Gᶜ X Z Y q ∧ ∀ v ∈ q, v ∈ O := by
  have hO : ∀ v ∈ q, v ∈ O := fun v hv => by
    rcases S9C_rung_mem h v hv with (h1 | h1) | h1
    · exact h1.2
    · exact h1.2
    · exact h1.2
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨⟨hp, a, b, ha, hb, fun v hv => ?_, fun v hv => ?_, fun v hv h1 h2 => (hC v hv h1 h2).1⟩, hO⟩
  · rw [← hA v hv]; exact ⟨fun h => ⟨h, hO v hv⟩, fun h => h.1⟩
  · rw [← hB v hv]; exact ⟨fun h => ⟨h, hO v hv⟩, fun h => h.1⟩
theorem S9E_off_rung' {O X Z Y : Set V} {q : List V} (h : IsRung Gᶜ X Z Y q)
    (hO : ∀ v ∈ q, v ∈ O) : IsRung Gᶜ (X ∩ O) (Z ∩ O) (Y ∩ O) q := by
  obtain ⟨hp, a, b, ha, hb, hA, hB, hC⟩ := h
  refine ⟨hp, a, b, ha, hb, fun v hv => ?_, fun v hv => ?_, fun v hv h1 h2 => ⟨hC v hv h1 h2, hO v hv⟩⟩
  · rw [← hA v hv]; exact ⟨fun h => h.1, fun h => ⟨h, hO v hv⟩⟩
  · rw [← hB v hv]; exact ⟨fun h => h.1, fun h => ⟨h, hO v hv⟩⟩
theorem S9E_off_strip (hS : IsStriation G L) {f1 : V} {c : Fin L.n × Bool}
    (hne : (S9E_off G L f1 c).Nonempty) :
    IsStrip Gᶜ (L.X c.1 ∩ S9E_off G L f1 c) (L.Z c.1 ∩ S9E_off G L f1 c)
      (L.Y c.1 ∩ S9E_off G L f1 c) := by
  obtain ⟨dXY, dXZ, dYZ, -⟩ := S9C_astrip hS c.1
  obtain ⟨v0, q0, hq0, -, x0, hx0, hx0b⟩ := hne
  have wit := S9E_off_wit (b := c.2) hq0 hx0 hx0b
  obtain ⟨x, y, hx, hy, hxX, hyY, -⟩ := S9C_rung_ends hq0
  refine ⟨dXY.mono Set.inter_subset_left Set.inter_subset_left,
    dXZ.mono Set.inter_subset_left Set.inter_subset_left,
    dYZ.mono Set.inter_subset_left Set.inter_subset_left,
    ⟨x, hxX, wit x (List.mem_of_mem_head? hx)⟩, ⟨y, hyY, wit y (List.mem_of_getLast? hy)⟩,
    fun v hv => ?_⟩
  have hvO : v ∈ S9E_off G L f1 c := by
    rcases hv with (h | h) | h
    · exact h.2
    · exact h.2
    · exact h.2
  obtain ⟨q, hq, hvq, x', hx', hb'⟩ := hvO
  exact ⟨q, S9E_off_rung' hq (S9E_off_wit (b := c.2) hq hx' hb'), hvq⟩
theorem S9E_reach_pre [Fintype V] {H : SimpleGraph V} {X Z Y S : Set V} {q : List V}
    (hq : IsRung H X Z Y q) {x v : V} (hx : q.head? = some x) (hv : v ∈ q)
    (hvl : q.getLast? ≠ some v) (hSx : x ∈ S) (hSZ : ∀ w ∈ Z, w ∈ S) :
    (SPGT.S13E.SG H S).Reachable x v := by
  obtain ⟨a, b, ha, hb, -, -, -, -, hC⟩ := S9C_rung_ends hq
  have e : a = x := Option.some.inj (ha.symm.trans hx)
  subst e
  have hnd := hq.1.2.1
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  have hpos : 0 < q.length := by omega
  have h0 : q[0] = a := by
    have := hx; rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hpos] at this
    exact Option.some.inj this
  have hlast : ∀ k (hk : k < q.length), q[k] = b → k = q.length - 1 := by
    intro k hk e
    have hb' := hb
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb'
    have := Option.some.inj hb'
    rw [← e] at this
    exact (hnd.getElem_inj_iff.mp this).symm
  have hil : i ≠ q.length - 1 := by
    intro e
    apply hvl
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
    simp only [e]
  have := SPGT.S13E.path_reach hq.1 (S := S) i hi (fun k hk => ?_)
  · rw [h0] at this; exact this
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · rw [h0]; exact hSx
    · apply hSZ
      refine hC _ (List.getElem_mem _) (fun e => ?_) (fun e => ?_)
      · have := (S9C_head_iff_idx hnd k (by omega)).mp (by rw [e]; exact hx)
        omega
      · have := hlast k (by omega) e
        omega
theorem S9E_reach_suf [Fintype V] {H : SimpleGraph V} {X Z Y S : Set V} {q : List V}
    (hq : IsRung H X Z Y q) {y v : V} (hy : q.getLast? = some y) (hv : v ∈ q)
    (hvh : q.head? ≠ some v) (hSy : y ∈ S) (hSZ : ∀ w ∈ Z, w ∈ S) :
    (SPGT.S13E.SG H S).Reachable v y := by
  have := S9E_reach_pre (S9C_rung_rev hq) (by rw [List.head?_reverse]; exact hy)
    (List.mem_reverse.mpr hv) (by rw [List.getLast?_reverse]; exact hvh) hSy hSZ
  exact this.symm
theorem S9E_extract [Fintype V] (hS : IsStriation G L) {j : Fin L.n} {x y : V}
    (hx : x ∈ L.X j) (hy : y ∈ L.Y j)
    (hr : (SPGT.S13E.SG Gᶜ {w | w = x ∨ w = y ∨ w ∈ L.Z j}).Reachable x y) :
    ∃ q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q ∧ q.head? = some x ∧ q.getLast? = some y := by
  obtain ⟨dXY, dXZ, dYZ, -⟩ := S9C_astrip hS j
  obtain ⟨P, hP, h1, h2, hPS⟩ := SPGT.S13E.sg_list (S := {w | w = x ∨ w = y ∨ w ∈ L.Z j}) (Or.inl rfl) (Or.inr (Or.inl rfl)) hr
  refine ⟨P, ⟨hP, x, y, h1, h2, fun v hv => ?_, fun v hv => ?_, fun v hv hv1 hv2 => ?_⟩, h1, h2⟩
  · rcases hPS v hv with e | e | e
    · subst e; exact ⟨fun _ => rfl, fun _ => hx⟩
    · subst e
      exact ⟨fun h => absurd hy (Set.disjoint_left.mp dXY h),
        fun h => absurd hy (Set.disjoint_left.mp dXY (h ▸ hx))⟩
    · exact ⟨fun h => absurd e (Set.disjoint_left.mp dXZ h),
        fun h => absurd e (Set.disjoint_left.mp dXZ (h ▸ hx))⟩
  · rcases hPS v hv with e | e | e
    · subst e
      exact ⟨fun h => absurd hx (Set.disjoint_right.mp dXY h),
        fun h => absurd hx (Set.disjoint_right.mp dXY (h ▸ hy))⟩
    · subst e; exact ⟨fun _ => rfl, fun _ => hy⟩
    · exact ⟨fun h => absurd e (Set.disjoint_left.mp dYZ h),
        fun h => absurd e (Set.disjoint_left.mp dYZ (h ▸ hy))⟩
  · rcases hPS v hv with e | e | e
    · exact absurd e hv1
    · exact absurd e hv2
    · exact e
theorem S9E_opp [Fintype V] (hS : IsStriation G L) {f1 fk : V}
    (hEP : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → S9E_EP G f1 fk q)
    {j : Fin L.n} {x y : V} (hx : x ∈ L.X j) (hy : y ∈ L.Y j)
    (hr : (SPGT.S13E.SG Gᶜ {w | w = x ∨ w = y ∨ w ∈ L.Z j}).Reachable x y) :
    (G.Adj f1 x ↔ ¬ G.Adj f1 y) := by
  obtain ⟨q, hq, h1, h2⟩ := S9E_extract hS hx hy hr
  rcases (hEP j q hq x y h1 h2).1 with ⟨a1, a2, a3, a4⟩ | ⟨a1, a2, a3, a4⟩ <;> tauto
theorem S9E_off_disj [Fintype V] (hS : IsStriation G L) {f1 fk : V}
    (hEP : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → S9E_EP G f1 fk q) (j : Fin L.n) :
    Disjoint (S9E_off G L f1 (j, true)) (S9E_off G L f1 (j, false)) := by
  refine Set.disjoint_left.mpr fun v h1 h2 => ?_
  have s1 := S9E_side hS hEP h1
  have s2 := S9E_side hS hEP h2
  rcases S9E_off_sub hS h1 with (hX | hZ) | hY
  · have := (s1.1 hX).1; have := (s2.1 hX).1; simp_all
  · obtain ⟨q, hq, hvq, x, hx, hxb⟩ := h1
    obtain ⟨q', hq', hvq', x', hx', hxb'⟩ := h2
    obtain ⟨x0, y, hx0, hy, hxX, hyY, -⟩ := S9C_rung_ends hq
    obtain ⟨x1, y', hx1, hy', hx'X, hy'Y, -⟩ := S9C_rung_ends hq'
    have e0 : x0 = x := Option.some.inj (hx0.symm.trans hx)
    subst e0
    obtain ⟨dXY, dXZ, dYZ, -⟩ := S9C_astrip hS j
    have hvl : q.getLast? ≠ some v := fun e => by
      rw [Option.some.inj (hy.symm.trans e)] at hyY; exact Set.disjoint_left.mp dYZ hyY hZ
    have hvh : q'.head? ≠ some v := fun e => by
      rw [Option.some.inj (hx1.symm.trans e)] at hx'X; exact Set.disjoint_left.mp dXZ hx'X hZ
    have r1 := S9E_reach_pre (S := {w | w = x0 ∨ w = y' ∨ w ∈ L.Z j}) hq hx hvq hvl (Or.inl rfl)
      (fun w hw => Or.inr (Or.inr hw))
    have r2 := S9E_reach_suf (S := {w | w = x0 ∨ w = y' ∨ w ∈ L.Z j}) hq' hy' hvq' hvh
      (Or.inr (Or.inl rfl)) (fun w hw => Or.inr (Or.inr hw))
    have hopp := S9E_opp hS hEP hxX hy'Y (r1.trans r2)
    have a := hxb.mpr rfl
    have b := (S9E_side hS hEP (S9E_off_wit (b := false) hq' hx' hxb' y'
      (List.mem_of_getLast? hy'))).2.1 hy'Y
    simp at b
    exact (hopp.mp a) b.1
  · have := (s1.2.1 hY).1; have := (s2.2.1 hY).1; simp_all
end S9E1c
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
def S9E_Rdat {V : Type*} (G : SimpleGraph V) (L : Striation V) (R : List V) (f1 fk : V) : Prop :=
  IsInducedPath G R ∧ Odd (R.length - 1) ∧ R.head? = some f1 ∧ R.getLast? = some fk ∧
  (∀ v ∈ R, v ∉ L.verts) ∧ (∀ v ∈ R, ∀ w ∈ L.allStripVerts, ¬ G.Adj v w) ∧
  (∀ v ∈ R, v ≠ f1 → v ≠ fk → ∀ w ∈ L.allAntistripVerts, ¬ G.Adj v w) ∧
  (∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → S9E_EP G f1 fk q)
section S9E1d
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9E_aav {j : Fin L.n} {v : V} (h : v ∈ L.antistripVerts j) : v ∈ L.allAntistripVerts :=
  Set.mem_iUnion.mpr ⟨j, h⟩
theorem S9E_asv {i : Fin L.m} {v : V} (h : v ∈ L.stripVerts i) : v ∈ L.allStripVerts :=
  Set.mem_iUnion.mpr ⟨i, h⟩
theorem S9E_Rd_len {R : List V} {f1 fk : V} (h : S9E_Rdat G L R f1 fk) : 2 ≤ R.length := by
  obtain ⟨hR, hodd, -⟩ := h
  obtain ⟨k, hk⟩ := hodd
  have := List.length_pos_iff.mpr hR.1
  omega
theorem S9E_Rd_ne {R : List V} {f1 fk : V} (h : S9E_Rdat G L R f1 fk) : f1 ≠ fk := by
  have hRl := S9E_Rd_len h
  obtain ⟨hR, -, hf1, hfk, -⟩ := h
  exact S9C_ends_ne hR hRl hf1 hfk
theorem S9E_Rd_head {R : List V} {f1 fk : V} (h : S9E_Rdat G L R f1 fk) {u : V}
    (huT : u ∈ L.allAntistripVerts) (h1 : G.Adj u f1) (h2 : ¬ G.Adj u fk) :
    ∀ x ∈ R, (G.Adj u x ↔ R.head? = some x) := by
  have hne := S9E_Rd_ne h
  obtain ⟨-, -, hf1, hfk, -, -, hRT, -⟩ := h
  intro x hx
  rw [hf1, Option.some.injEq]
  by_cases e1 : x = f1
  · rw [e1]; simp [h1]
  by_cases e2 : x = fk
  · rw [e2]; simp [h2, hne]
  exact ⟨fun hh => absurd hh.symm (hRT x hx e1 e2 u huT), fun e => absurd e.symm e1⟩
theorem S9E_Rd_last {R : List V} {f1 fk : V} (h : S9E_Rdat G L R f1 fk) {u : V}
    (huT : u ∈ L.allAntistripVerts) (h1 : G.Adj u fk) (h2 : ¬ G.Adj u f1) :
    ∀ x ∈ R, (G.Adj u x ↔ R.getLast? = some x) := by
  have hne := S9E_Rd_ne h
  obtain ⟨-, -, hf1, hfk, -, -, hRT, -⟩ := h
  intro x hx
  rw [hfk, Option.some.injEq]
  by_cases e1 : x = fk
  · rw [e1]; simp [h1]
  by_cases e2 : x = f1
  · rw [e2]; simp [h2, Ne.symm hne]
  exact ⟨fun hh => absurd hh.symm (hRT x hx e2 e1 u huT), fun e => absurd e.symm e1⟩
theorem S9E_EP_types {f1 fk : V} {Q : List V} (h : S9E_EP G f1 fk Q) (hQ : Q ≠ []) :
    (∃ x ∈ Q, G.Adj f1 x ∧ ¬ G.Adj fk x) ∧ (∃ y ∈ Q, G.Adj fk y ∧ ¬ G.Adj f1 y) := by
  obtain ⟨x, hx⟩ := S9C_head_some hQ
  obtain ⟨y, hy⟩ := S9C_last_some hQ
  have xQ : x ∈ Q := List.mem_of_mem_head? hx
  have yQ : y ∈ Q := List.mem_of_getLast? hy
  rcases (h x y hx hy).1 with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩
  · exact ⟨⟨x, xQ, a, b⟩, ⟨y, yQ, c, d⟩⟩
  · exact ⟨⟨y, yQ, c, d⟩, ⟨x, xQ, a, b⟩⟩
theorem S9E_rung0_odd [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L)
    {R : List V} {f1 fk : V} (h : S9E_Rdat G L R f1 fk) {p : List V}
    (hp : IsRung G {f1} {v | v ∈ R ∧ v ≠ f1 ∧ v ≠ fk} {fk} p) : Odd (p.length - 1) := by
  have hne := S9E_Rd_ne h
  obtain ⟨hR, hodd, hf1, hfk, hRv, hRS, hRT, hEP⟩ := h
  obtain ⟨a, b, ha, hb, haA, hbB, -, -, hC⟩ := S9C_rung_ends hp
  have ea : a = f1 := haA
  have eb : b = fk := hbB
  rw [ea] at ha hC
  rw [eb] at hb hC
  have hlen := S9C_rung_len (Set.disjoint_singleton.mpr hne) hp
  have hpR : ∀ v ∈ p, v ∈ R := by
    intro v hv
    rcases S9C_rung_mem hp v hv with (h1 | h1) | h1
    · rw [Set.mem_singleton_iff.mp h1]; exact List.mem_of_mem_head? hf1
    · exact h1.1
    · rw [Set.mem_singleton_iff.mp h1]; exact List.mem_of_getLast? hfk
  have h2 := hS.2.2.2.2.2.2.2.2.1
  have hj : (⟨1, by omega⟩ : Fin L.n) ≠ ⟨0, by omega⟩ := by simp [Fin.ext_iff]
  obtain ⟨q0, hq0⟩ := S9C_exists_arung hS ⟨0, by omega⟩
  obtain ⟨q1, hq1⟩ := S9C_exists_arung hS ⟨1, by omega⟩
  obtain ⟨w, hwq, hw1, hw2⟩ := (S9E_EP_types (hEP _ q0 hq0) hq0.1.1).1
  obtain ⟨u, huq, hu1, hu2⟩ := (S9E_EP_types (hEP _ q1 hq1) hq1.1.1).2
  have hwT := S9C_rung_astrip hS hq0 hwq
  have huT := S9C_rung_astrip hS hq1 huq
  have huw : G.Adj u w := hS.2.2.2.2.2.2.2.2.2.2.1 _ _ hj u huT w hwT
  have huw' : u ≠ w := G.ne_of_adj huw
  have hev := SPGT.S13E.hole_even3 (p0 := f1) (pk := fk) (q0 := u) (ql := w) hG.1 hp.1
    (SPGT.S13E.ip2 huw) ha hb rfl rfl (fun x hx hxq => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hxq
      rcases hxq with e | e
      · exact hRv x (hpR x hx) (e ▸ S9C_av _ huT)
      · exact hRv x (hpR x hx) (e ▸ S9C_av _ hwT))
    (fun x hx y hy => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
      by_cases e1 : x = f1
      · rw [e1]
        rcases hy with rfl | rfl
        · simp [hu2, hne, huw']
        · simp [hw1]
      by_cases e2 : x = fk
      · rw [e2]
        rcases hy with rfl | rfl
        · simp [hu1]
        · simp [hw2, Ne.symm hne, Ne.symm huw']
      have hxi := hC x hx e1 e2
      rcases hy with rfl | rfl
      · simp only [e1, e2, false_and, or_false, iff_false]
        exact fun hh => hRT x (hpR x hx) e1 e2 _ (S9E_aav huT) hh
      · simp only [e1, e2, false_and, or_false, iff_false]
        exact fun hh => hRT x (hpR x hx) e1 e2 _ (S9E_aav hwT) hh)
    (by simp; omega)
  have h2l : [u, w].length = 2 := rfl
  rw [h2l] at hev
  obtain ⟨t, ht⟩ := hev
  exact ⟨t - 2, by omega⟩
theorem S9E_lreach [Fintype V] (hS : IsStriation G L) {f1 : V} {c : Fin L.n × Bool} {v : V}
    (hv : v ∈ S9E_off G L f1 c) (hvXZ : v ∈ L.X c.1 ∨ v ∈ L.Z c.1) :
    ∃ x ∈ L.X c.1, (G.Adj f1 x ↔ c.2 = true) ∧ (v = x ∨ v ∈ L.Z c.1) ∧
      ∀ S : Set V, x ∈ S → (∀ z ∈ L.Z c.1, z ∈ S) → (SPGT.S13E.SG Gᶜ S).Reachable x v := by
  obtain ⟨q, hq, hvq, x, hx, hxb⟩ := hv
  obtain ⟨x', y, hx', hy, hxX, hyY, hX, -, -⟩ := S9C_rung_ends hq
  have e : x' = x := Option.some.inj (hx'.symm.trans hx)
  rw [e] at hxX hX
  obtain ⟨dXY, dXZ, dYZ, -⟩ := S9C_astrip hS c.1
  have hvl : q.getLast? ≠ some v := fun h' => by
    have e2 : v = y := Option.some.inj (h'.symm.trans hy)
    rw [e2] at hvXZ
    rcases hvXZ with h1 | h1
    · exact Set.disjoint_left.mp dXY h1 hyY
    · exact Set.disjoint_left.mp dYZ hyY h1
  refine ⟨x, hxX, hxb, ?_, fun S hSx hSZ => S9E_reach_pre hq hx hvq hvl hSx hSZ⟩
  rcases hvXZ with h1 | h1
  · exact Or.inl ((hX v hvq).mp h1)
  · exact Or.inr h1
theorem S9E_rreach [Fintype V] (hS : IsStriation G L) {f1 fk : V}
    (hEP : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → S9E_EP G f1 fk q)
    {c : Fin L.n × Bool} {v : V}
    (hv : v ∈ S9E_off G L f1 c) (hvZY : v ∈ L.Z c.1 ∨ v ∈ L.Y c.1) :
    ∃ y ∈ L.Y c.1, (G.Adj f1 y ↔ ¬ c.2 = true) ∧ (v = y ∨ v ∈ L.Z c.1) ∧
      ∀ S : Set V, y ∈ S → (∀ z ∈ L.Z c.1, z ∈ S) → (SPGT.S13E.SG Gᶜ S).Reachable v y := by
  obtain ⟨q, hq, hvq, x, hx, hxb⟩ := hv
  obtain ⟨x', y, hx', hy, hxX, hyY, -, hY, -⟩ := S9C_rung_ends hq
  have e : x' = x := Option.some.inj (hx'.symm.trans hx)
  rw [e] at hxX
  obtain ⟨dXY, dXZ, dYZ, -⟩ := S9C_astrip hS c.1
  have hvh : q.head? ≠ some v := fun h' => by
    have e2 : v = x := Option.some.inj (h'.symm.trans hx)
    rw [e2] at hvZY
    rcases hvZY with h1 | h1
    · exact Set.disjoint_left.mp dXZ hxX h1
    · exact Set.disjoint_left.mp dXY hxX h1
  have hyO : y ∈ S9E_off G L f1 c := ⟨q, hq, List.mem_of_getLast? hy, x, hx, hxb⟩
  have hy1 := ((S9E_side hS hEP hyO).2.1 hyY).1
  refine ⟨y, hyY, hy1, ?_, fun S hSy hSZ => S9E_reach_suf hq hy hvq hvh hSy hSZ⟩
  rcases hvZY with h1 | h1
  · exact Or.inr h1
  · exact Or.inl ((hY v hvq).mp h1)
theorem S9E_hole_contra [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L)
    {R : List V} {f1 fk : V} (h : S9E_Rdat G L R f1 fk) {u w d : V} {i0 : Fin L.m} {j : Fin L.n}
    (huT : u ∈ L.antistripVerts j) (hwT : w ∈ L.antistripVerts j) (hdS : d ∈ L.stripVerts i0)
    (huw : u ≠ w) (a1 : G.Adj f1 u) (a2 : ¬ G.Adj fk u) (b1 : ¬ G.Adj f1 w) (b2 : G.Adj fk w)
    (hdu : G.Adj d u) (hdw : G.Adj d w) (hnuw : ¬ G.Adj u w) : False := by
  have h' := h
  obtain ⟨hR, hodd, hf1, hfk, hRv, hRS, hRT, hEP⟩ := h
  have hRl := S9E_Rd_len h'
  have hu1 := S9E_Rd_head h' (S9E_aav huT) a1.symm (fun hh => a2 hh.symm)
  have hw1 := S9E_Rd_last h' (S9E_aav hwT) b2.symm (fun hh => b1 hh.symm)
  have dis := hS.2.2.2.2.1 i0 j
  have hev := S9C_hole3 (H := G) hG.1 R hR u w d
    (fun hh => hRv u hh (S9C_av j huT)) (fun hh => hRv w hh (S9C_av j hwT))
    (fun hh => hRv d hh (S9C_sv i0 hdS)) huw
    (fun e => Set.disjoint_left.mp dis hdS (e ▸ huT))
    (fun e => Set.disjoint_left.mp dis hdS (e ▸ hwT))
    hu1 hw1 (fun x hx hh => hRS x hx d (S9E_asv hdS) hh.symm) hdu hdw hnuw
  obtain ⟨t, ht⟩ := hev
  obtain ⟨s, hs⟩ := hodd
  omega
theorem S9E_sib [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L)
    {R : List V} {f1 fk : V} (h : S9E_Rdat G L R f1 fk) {j : Fin L.n} {v w : V}
    (hv : v ∈ S9E_off G L f1 (j, true)) (hw : w ∈ S9E_off G L f1 (j, false)) : G.Adj v w := by
  have h' := h
  obtain ⟨hR, hodd, hf1, hfk, hRv, hRS, hRT, hEP⟩ := h
  by_contra hvw
  have hvw' : v ≠ w := fun e => Set.disjoint_left.mp (S9E_off_disj hS hEP j) hv (e ▸ hw)
  have hc : Gᶜ.Adj v w := (SimpleGraph.compl_adj G v w).mpr ⟨hvw', hvw⟩
  have sv := S9E_side hS hEP hv
  have sw := S9E_side hS hEP hw
  have hvT : v ∈ L.antistripVerts j := S9E_off_sub hS hv
  have hwT : w ∈ L.antistripVerts j := S9E_off_sub hS hw
  have caseA : (v ∈ L.X j ∨ v ∈ L.Z j) → (w ∈ L.Z j ∨ w ∈ L.Y j) → False := by
    intro h1 h2
    obtain ⟨x, hxX, hx1, hvx, rx⟩ := S9E_lreach hS hv h1
    obtain ⟨y, hyY, hy1, hwy, ry⟩ := S9E_rreach hS hEP hw h2
    have hvS : v ∈ {u | u = x ∨ u = y ∨ u ∈ L.Z j} := by
      rcases hvx with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
    have hwS : w ∈ {u | u = x ∨ u = y ∨ u ∈ L.Z j} := by
      rcases hwy with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    have r := (rx {u | u = x ∨ u = y ∨ u ∈ L.Z j} (Or.inl rfl)
      (fun z hz => Or.inr (Or.inr hz))).trans
      ((SimpleGraph.Adj.reachable (SPGT.S13E.SG_adj.mpr ⟨hc, hvS, hwS⟩)).trans
      (ry {u | u = x ∨ u = y ∨ u ∈ L.Z j} (Or.inr (Or.inl rfl))
        (fun z hz => Or.inr (Or.inr hz))))
    have := S9E_opp hS hEP hxX hyY r
    simp only [Bool.false_eq_true, not_false_eq_true, iff_true] at hx1 hy1
    exact (this.mp hx1) hy1
  have caseB : (w ∈ L.X j ∨ w ∈ L.Z j) → (v ∈ L.Z j ∨ v ∈ L.Y j) → False := by
    intro h1 h2
    obtain ⟨x, hxX, hx1, hwx, rx⟩ := S9E_lreach hS hw h1
    obtain ⟨y, hyY, hy1, hvy, ry⟩ := S9E_rreach hS hEP hv h2
    have hwS : w ∈ {u | u = x ∨ u = y ∨ u ∈ L.Z j} := by
      rcases hwx with e | e
      · exact Or.inl e
      · exact Or.inr (Or.inr e)
    have hvS : v ∈ {u | u = x ∨ u = y ∨ u ∈ L.Z j} := by
      rcases hvy with e | e
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr e)
    have r := (rx {u | u = x ∨ u = y ∨ u ∈ L.Z j} (Or.inl rfl)
      (fun z hz => Or.inr (Or.inr hz))).trans
      ((SimpleGraph.Adj.reachable (SPGT.S13E.SG_adj.mpr ⟨hc.symm, hwS, hvS⟩)).trans
      (ry {u | u = x ∨ u = y ∨ u ∈ L.Z j} (Or.inr (Or.inl rfl))
        (fun z hz => Or.inr (Or.inr hz))))
    have := S9E_opp hS hEP hxX hyY r
    simp only [Bool.false_eq_true, not_true_eq_false, iff_false] at hx1 hy1
    exact hy1 (not_not.mp ((not_congr this).mp hx1))
  have i0 : Fin L.m := ⟨0, by have := hS.2.2.2.2.2.2.2.1; omega⟩
  rcases hvT with (hvX | hvZ) | hvY
  · rcases hwT with (hwX | hwZ) | hwY
    · 
      have a1 : G.Adj f1 v := (sv.1 hvX).1.mpr rfl
      have a2 : ¬ G.Adj fk v := fun hh => ((sv.1 hvX).2.mp hh) rfl
      have b1 : ¬ G.Adj f1 w := fun hh => Bool.false_ne_true ((sw.1 hwX).1.mp hh)
      have b2 : G.Adj fk w := (sw.1 hwX).2.mpr Bool.false_ne_true
      rcases hS.2.2.2.2.2.2.2.2.2.2.2.1 i0 j with hp | hp
      · obtain ⟨d, hd⟩ := (hS.1 i0).2.2.2.1
        exact S9E_hole_contra hG hS h' (Or.inl (Or.inl hvX)) (Or.inl (Or.inl hwX))
          (Or.inl (Or.inl hd) : d ∈ L.stripVerts i0) hvw' a1 a2 b1 b2
          (hp.1 d hd v (Or.inl hvX)) (hp.1 d hd w (Or.inl hwX)) hvw
      · obtain ⟨d, hd⟩ := (hS.1 i0).2.2.2.2.1
        exact S9E_hole_contra hG hS h' (Or.inl (Or.inl hvX)) (Or.inl (Or.inl hwX))
          (Or.inr hd : d ∈ L.stripVerts i0) hvw' a1 a2 b1 b2
          (hp.2.1 d hd v (Or.inl hvX)) (hp.2.1 d hd w (Or.inl hwX)) hvw
    · exact caseA (Or.inl hvX) (Or.inl hwZ)
    · exact caseA (Or.inl hvX) (Or.inr hwY)
  · rcases hwT with (hwX | hwZ) | hwY
    · exact caseB (Or.inl hwX) (Or.inl hvZ)
    · exact caseA (Or.inr hvZ) (Or.inl hwZ)
    · exact caseA (Or.inr hvZ) (Or.inr hwY)
  · rcases hwT with (hwX | hwZ) | hwY
    · exact caseB (Or.inl hwX) (Or.inr hvY)
    · exact caseB (Or.inr hwZ) (Or.inr hvY)
    · 
      have a1 : ¬ G.Adj f1 v := fun hh => ((sv.2.1 hvY).1.mp hh) rfl
      have a2 : G.Adj fk v := (sv.2.1 hvY).2.mpr rfl
      have b1 : G.Adj f1 w := (sw.2.1 hwY).1.mpr Bool.false_ne_true
      have b2 : ¬ G.Adj fk w := fun hh => Bool.false_ne_true ((sw.2.1 hwY).2.mp hh)
      rcases hS.2.2.2.2.2.2.2.2.2.2.2.1 i0 j with hp | hp
      · obtain ⟨d, hd⟩ := (hS.1 i0).2.2.2.2.1
        exact S9E_hole_contra hG hS h' (Or.inr hwY) (Or.inr hvY)
          (Or.inr hd : d ∈ L.stripVerts i0) (Ne.symm hvw') b1 b2 a1 a2
          (hp.2.1 d hd w (Or.inl hwY)) (hp.2.1 d hd v (Or.inl hvY)) (fun hh => hvw hh.symm)
      · obtain ⟨d, hd⟩ := (hS.1 i0).2.2.2.1
        exact S9E_hole_contra hG hS h' (Or.inr hwY) (Or.inr hvY)
          (Or.inl (Or.inl hd) : d ∈ L.stripVerts i0) (Ne.symm hvw') b1 b2 a1 a2
          (hp.1 d hd w (Or.inl hwY)) (hp.1 d hd v (Or.inl hvY)) (fun hh => hvw hh.symm)
end S9E1d
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
section S9E1e
variable {V : Type*} {G : SimpleGraph V} {L : Striation V} {R : List V} {f1 fk : V}
theorem S9E_nA0 : (S9E_new G L R f1 fk).A (0 : Fin (L.m + 1)) = {f1} := rfl
theorem S9E_nC0 : (S9E_new G L R f1 fk).C (0 : Fin (L.m + 1)) = {v | v ∈ R ∧ v ≠ f1 ∧ v ≠ fk} := rfl
theorem S9E_nB0 : (S9E_new G L R f1 fk).B (0 : Fin (L.m + 1)) = {fk} := rfl
theorem S9E_nAs (i : Fin L.m) : (S9E_new G L R f1 fk).A i.succ = L.A i := rfl
theorem S9E_nCs (i : Fin L.m) : (S9E_new G L R f1 fk).C i.succ = L.C i := rfl
theorem S9E_nBs (i : Fin L.m) : (S9E_new G L R f1 fk).B i.succ = L.B i := rfl
theorem S9E_nX (k : Fin (S9E_J G L f1).card) : (S9E_new G L R f1 fk).X k =
    L.X (S9E_ix G L f1 k).1 ∩ S9E_off G L f1 (S9E_ix G L f1 k) := rfl
end S9E1e
section S9E1e2
variable {V : Type*} {G : SimpleGraph V} {L : Striation V} {R : List V} {f1 fk : V}
theorem S9E_par_mono {A C B X Z Y X' Z' Y' : Set V} (h : IsParallel G A C B X Z Y)
    (hX : X' ⊆ X) (hZ : Z' ⊆ Z) (hY : Y' ⊆ Y) : IsParallel G A C B X' Z' Y' :=
  ⟨fun a ha u hu => h.1 a ha u (hu.imp (fun t => hX t) (fun t => hZ t)),
    fun a ha u hu => h.2.1 a ha u (hu.imp (fun t => hY t) (fun t => hZ t)),
    fun u hu a ha => h.2.2.1 u (hX hu) a ha, fun u hu a ha => h.2.2.2 u (hY hu) a ha⟩
theorem S9E_par_excl {A C B X Z Y : Set V} (h1 : IsParallel G A C B X Z Y)
    (h2 : IsParallel G A C B Y Z X) (hA : A.Nonempty) (hX : X.Nonempty) : False := by
  obtain ⟨a, ha⟩ := hA
  obtain ⟨x, hx⟩ := hX
  exact h2.2.2.2 x hx a (Or.inl ha) (h1.1 a ha x (Or.inl hx)).symm
theorem S9E_par0_gen {C0 X1 Z1 Y1 : Set V}
    (hX : ∀ v ∈ X1, G.Adj f1 v ∧ ¬ G.Adj fk v) (hZ : ∀ v ∈ Z1, G.Adj f1 v ∧ G.Adj fk v)
    (hY : ∀ v ∈ Y1, ¬ G.Adj f1 v ∧ G.Adj fk v)
    (hC : ∀ u ∈ C0, ∀ v, v ∈ X1 ∨ v ∈ Y1 → ¬ G.Adj u v) :
    IsParallel G {f1} C0 {fk} X1 Z1 Y1 := by
  refine ⟨fun a ha u hu => ?_, fun a ha u hu => ?_, fun u hu a ha => ?_, fun u hu a ha => ?_⟩
  · rw [Set.mem_singleton_iff.mp ha]
    rcases hu with h | h
    · exact (hX u h).1
    · exact (hZ u h).1
  · rw [Set.mem_singleton_iff.mp ha]
    rcases hu with h | h
    · exact (hY u h).2
    · exact (hZ u h).2
  · rcases ha with h | h
    · rw [Set.mem_singleton_iff.mp h]; exact fun hh => (hX u hu).2 hh.symm
    · exact fun hh => hC a h u (Or.inl hu) hh.symm
  · rcases ha with h | h
    · rw [Set.mem_singleton_iff.mp h]; exact fun hh => (hY u hu).1 hh.symm
    · exact fun hh => hC a h u (Or.inr hu) hh.symm
theorem S9E_nAV (hS : IsStriation G L) (k : Fin (S9E_J G L f1).card) (v : V) :
    v ∈ (S9E_new G L R f1 fk).antistripVerts k ↔ v ∈ S9E_off G L f1 (S9E_ix G L f1 k) := by
  constructor
  · rintro ((h1 | h1) | h1)
    · exact h1.2
    · exact h1.2
    · exact h1.2
  · intro h1
    rcases S9E_off_sub hS h1 with (h2 | h2) | h2
    · exact Or.inl (Or.inl ⟨h2, h1⟩)
    · exact Or.inl (Or.inr ⟨h2, h1⟩)
    · exact Or.inr ⟨h2, h1⟩
theorem S9E_nSV0 (h : S9E_Rdat G L R f1 fk) {v : V}
    (hv : v ∈ (S9E_new G L R f1 fk).stripVerts (0 : Fin (L.m + 1))) : v ∈ R := by
  obtain ⟨-, -, hf1, hfk, -⟩ := h
  rcases hv with (h1 | h1) | h1
  · rw [Set.mem_singleton_iff.mp h1]; exact List.mem_of_mem_head? hf1
  · exact h1.1
  · rw [Set.mem_singleton_iff.mp h1]; exact List.mem_of_getLast? hfk
theorem S9E_off_ne (k : Fin (S9E_J G L f1).card) :
    (S9E_off G L f1 (S9E_ix G L f1 k)).Nonempty := S9E_mem_J.mp (S9E_ix_mem k)
theorem S9E_nstrip (hS : IsStriation G L) (k : Fin (S9E_J G L f1).card) :
    IsStrip Gᶜ ((S9E_new G L R f1 fk).X k) ((S9E_new G L R f1 fk).Z k)
      ((S9E_new G L R f1 fk).Y k) :=
  S9E_off_strip hS (S9E_off_ne k)
theorem S9E_nP0_true (hS : IsStriation G L) (h : S9E_Rdat G L R f1 fk)
    (k : Fin (S9E_J G L f1).card) (hb : (S9E_ix G L f1 k).2 = true) :
    (S9E_new G L R f1 fk).Par G (0 : Fin (L.m + 1)) k := by
  obtain ⟨-, -, -, -, -, -, hRT, hEP⟩ := h
  show IsParallel G {f1} {v | v ∈ R ∧ v ≠ f1 ∧ v ≠ fk} {fk} _ _ _
  refine S9E_par0_gen (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) (fun u hu v hv => ?_)
  · have s := (S9E_side hS hEP hv.2).1 hv.1
    exact ⟨s.1.mpr hb, fun hh => s.2.mp hh hb⟩
  · exact (S9E_side hS hEP hv.2).2.2 hv.1
  · have s := (S9E_side hS hEP hv.2).2.1 hv.1
    exact ⟨fun hh => s.1.mp hh hb, s.2.mpr hb⟩
  · have hvO : v ∈ S9E_off G L f1 (S9E_ix G L f1 k) := by rcases hv with h1 | h1 <;> exact h1.2
    exact hRT u hu.1 hu.2.1 hu.2.2 v (S9E_aav (S9E_off_sub hS hvO))
theorem S9E_nC0_false (hS : IsStriation G L) (h : S9E_Rdat G L R f1 fk)
    (k : Fin (S9E_J G L f1).card) (hb : ¬ (S9E_ix G L f1 k).2 = true) :
    (S9E_new G L R f1 fk).CoPar G (0 : Fin (L.m + 1)) k := by
  obtain ⟨-, -, -, -, -, -, hRT, hEP⟩ := h
  show IsParallel G {f1} {v | v ∈ R ∧ v ≠ f1 ∧ v ≠ fk} {fk} _ _ _
  refine S9E_par0_gen (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) (fun u hu v hv => ?_)
  · have s := (S9E_side hS hEP hv.2).2.1 hv.1
    exact ⟨s.1.mpr hb, fun hh => hb (s.2.mp hh)⟩
  · exact (S9E_side hS hEP hv.2).2.2 hv.1
  · have s := (S9E_side hS hEP hv.2).1 hv.1
    exact ⟨fun hh => hb (s.1.mp hh), s.2.mpr hb⟩
  · have hvO : v ∈ S9E_off G L f1 (S9E_ix G L f1 k) := by rcases hv with h1 | h1 <;> exact h1.2
    exact hRT u hu.1 hu.2.1 hu.2.2 v (S9E_aav (S9E_off_sub hS hvO))
theorem S9E_nexcl0 (hS : IsStriation G L) (k : Fin (S9E_J G L f1).card) :
    ¬ ((S9E_new G L R f1 fk).Par G (0 : Fin (L.m + 1)) k ∧
      (S9E_new G L R f1 fk).CoPar G (0 : Fin (L.m + 1)) k) := fun hh =>
  S9E_par_excl hh.1 hh.2 ⟨f1, rfl⟩ (S9E_nstrip (R := R) (fk := fk) hS k).2.2.2.1
theorem S9E_nexcls (hS : IsStriation G L) (i : Fin L.m) (k : Fin (S9E_J G L f1).card) :
    ¬ ((S9E_new G L R f1 fk).Par G i.succ k ∧ (S9E_new G L R f1 fk).CoPar G i.succ k) := fun hh =>
  S9E_par_excl hh.1 hh.2 (hS.1 i).2.2.2.1 (S9E_nstrip (R := R) (fk := fk) hS k).2.2.2.1
theorem S9E_nP0 (hS : IsStriation G L) (h : S9E_Rdat G L R f1 fk) (k : Fin (S9E_J G L f1).card) :
    (S9E_new G L R f1 fk).Par G (0 : Fin (L.m + 1)) k ↔ (S9E_ix G L f1 k).2 = true := by
  constructor
  · intro hp
    by_contra hb
    exact S9E_nexcl0 hS k ⟨hp, S9E_nC0_false hS h k hb⟩
  · exact S9E_nP0_true hS h k
theorem S9E_nco0 (hS : IsStriation G L) (h : S9E_Rdat G L R f1 fk) (k : Fin (S9E_J G L f1).card) :
    (S9E_new G L R f1 fk).CoPar G (0 : Fin (L.m + 1)) k ↔
      ¬ (S9E_new G L R f1 fk).Par G (0 : Fin (L.m + 1)) k := by
  constructor
  · exact fun hc hp => S9E_nexcl0 hS k ⟨hp, hc⟩
  · intro hn
    exact S9E_nC0_false hS h k (fun hb => hn ((S9E_nP0 hS h k).mpr hb))
theorem S9E_nPs (hS : IsStriation G L) (i : Fin L.m) (k : Fin (S9E_J G L f1).card) :
    (S9E_new G L R f1 fk).Par G i.succ k ↔ L.Par G i (S9E_ix G L f1 k).1 := by
  constructor
  · intro hp
    by_contra hn
    have hc := (S9C_co_iff hS i _).mpr hn
    exact S9E_nexcls hS i k ⟨hp, S9E_par_mono hc Set.inter_subset_left Set.inter_subset_left
      Set.inter_subset_left⟩
  · intro hp
    exact S9E_par_mono hp Set.inter_subset_left Set.inter_subset_left Set.inter_subset_left
theorem S9E_ncos (hS : IsStriation G L) (i : Fin L.m) (k : Fin (S9E_J G L f1).card) :
    (S9E_new G L R f1 fk).CoPar G i.succ k ↔ ¬ (S9E_new G L R f1 fk).Par G i.succ k := by
  constructor
  · exact fun hc hp => S9E_nexcls hS i k ⟨hp, hc⟩
  · intro hn
    have hc := (S9C_co_iff hS i _).mpr (fun hp => hn ((S9E_nPs hS i k).mpr hp))
    exact S9E_par_mono hc Set.inter_subset_left Set.inter_subset_left Set.inter_subset_left
theorem S9E_nco (hS : IsStriation G L) (h : S9E_Rdat G L R f1 fk) (i : Fin (L.m + 1))
    (k : Fin (S9E_J G L f1).card) :
    (S9E_new G L R f1 fk).CoPar G i k ↔ ¬ (S9E_new G L R f1 fk).Par G i k := by
  rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
  · exact S9E_nco0 hS h k
  · exact S9E_ncos hS a k
end S9E1e2
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
section S9E1f
variable {V : Type*} {G : SimpleGraph V} {L : Striation V} {R : List V} {f1 fk : V}
theorem S9E_dis_cc [Fintype V] (hS : IsStriation G L)
    (hEP : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → S9E_EP G f1 fk q)
    {c c' : Fin L.n × Bool} (hcc : c ≠ c') :
    Disjoint (S9E_off G L f1 c) (S9E_off G L f1 c') := by
  obtain ⟨j, b⟩ := c
  obtain ⟨j', b'⟩ := c'
  by_cases hj : j = j'
  · subst hj
    have hb : b ≠ b' := fun e => hcc (by rw [e])
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact (S9E_off_disj hS hEP j).symm
    · exact S9E_off_disj hS hEP j
    · exact absurd rfl hb
  · exact Set.disjoint_left.mpr fun v h1 h2 =>
      Set.disjoint_left.mp (hS.2.2.2.1 j j' hj) (S9E_off_sub hS h1) (S9E_off_sub hS h2)
theorem S9E_comp_cc [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L)
    (h : S9E_Rdat G L R f1 fk) {c c' : Fin L.n × Bool} (hcc : c ≠ c') :
    ∀ v ∈ S9E_off G L f1 c, ∀ w ∈ S9E_off G L f1 c', G.Adj v w := by
  obtain ⟨j, b⟩ := c
  obtain ⟨j', b'⟩ := c'
  intro v hv w hw
  by_cases hj : j = j'
  · subst hj
    have hb : b ≠ b' := fun e => hcc (by rw [e])
    cases b <;> cases b'
    · exact absurd rfl hb
    · exact (S9E_sib hG hS h hw hv).symm
    · exact S9E_sib hG hS h hv hw
    · exact absurd rfl hb
  · exact hS.2.2.2.2.2.2.2.2.2.2.1 j j' hj v (S9E_off_sub hS hv) w (S9E_off_sub hS hw)
theorem S9E_exists_k (hS : IsStriation G L) (j : Fin L.n) :
    ∃ k : Fin (S9E_J G L f1).card, (S9E_ix G L f1 k).1 = j := by
  obtain ⟨x, hx⟩ := (hS.2.1 j).2.2.2.1
  obtain ⟨b, hb⟩ := S9E_off_cover (f1 := f1) hS (Or.inl (Or.inl hx) : x ∈ L.antistripVerts j)
  obtain ⟨k, hk⟩ := S9E_ix_surj (S9E_mem_J.mpr ⟨x, hb⟩)
  exact ⟨k, by rw [hk]⟩
theorem S9E_strip0 (h : S9E_Rdat G L R f1 fk) :
    IsStrip G {f1} {v | v ∈ R ∧ v ≠ f1 ∧ v ≠ fk} {fk} := by
  have hne := S9E_Rd_ne h
  obtain ⟨hR, -, hf1, hfk, -⟩ := h
  have hr : IsRung G {f1} {v | v ∈ R ∧ v ≠ f1 ∧ v ≠ fk} {fk} R :=
    ⟨hR, f1, fk, hf1, hfk, fun v _ => Set.mem_singleton_iff, fun v _ => Set.mem_singleton_iff,
      fun v hv h1 h2 => ⟨hv, h1, h2⟩⟩
  refine ⟨Set.disjoint_singleton.mpr hne, Set.disjoint_singleton_left.mpr (fun hh => hh.2.1 rfl),
    Set.disjoint_singleton_left.mpr (fun hh => hh.2.2 rfl), ⟨f1, rfl⟩, ⟨fk, rfl⟩,
    fun v hv => ⟨R, hr, ?_⟩⟩
  rcases hv with (h1 | h1) | h1
  · rw [Set.mem_singleton_iff.mp h1]; exact List.mem_of_mem_head? hf1
  · rw [Set.mem_singleton_iff.mp h1]; exact List.mem_of_getLast? hfk
  · exact h1.1
theorem S9E_new_striation [Fintype V] [DecidableEq V] (hG : IsBerge G) (hS : IsStriation G L)
    (h : S9E_Rdat G L R f1 fk)
    (hAg : ∀ i : Fin L.m, ∃ c ∈ S9E_J G L f1, (c.2 = true ↔ L.Par G i c.1))
    (hDis : ∀ i : Fin L.m, ∃ c ∈ S9E_J G L f1, ¬ (c.2 = true ↔ L.Par G i c.1)) :
    IsStriation G (S9E_new G L R f1 fk) := by
  have h' := h
  obtain ⟨hR, hodd, hf1, hfk, hRv, hRS, hRT, hEP⟩ := h
  have hm := hS.2.2.2.2.2.2.2.1
  have hn := hS.2.2.2.2.2.2.2.2.1
  have tw : ∀ (i i' : Fin (L.m + 1)) (k k' : Fin (S9E_J G L f1).card),
      (S9E_new G L R f1 fk).IsTwist G i i' k k' ↔
        ¬ (((S9E_new G L R f1 fk).Par G i k ↔ (S9E_new G L R f1 fk).Par G i' k) ↔
          ((S9E_new G L R f1 fk).Par G i k' ↔ (S9E_new G L R f1 fk).Par G i' k')) :=
    fun i i' k k' => S9C_twist_iff' (S9E_new G L R f1 fk) i i' k k'
      (S9E_nco hS h' i k) (S9E_nco hS h' i' k) (S9E_nco hS h' i k') (S9E_nco hS h' i' k')
  have s1 : ∀ i : Fin (L.m + 1), IsStrip G ((S9E_new G L R f1 fk).A i)
      ((S9E_new G L R f1 fk).C i) ((S9E_new G L R f1 fk).B i) := by
    intro i
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
    · exact S9E_strip0 h'
    · exact hS.1 a
  have s3 : ∀ i i' : Fin (L.m + 1), i ≠ i' →
      Disjoint ((S9E_new G L R f1 fk).stripVerts i) ((S9E_new G L R f1 fk).stripVerts i') := by
    intro i i' hii
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨b, rfl⟩
    · exact absurd rfl hii
    · exact Set.disjoint_left.mpr fun v h1 h2 => hRv v (S9E_nSV0 h' h1) (S9C_sv b h2)
    · exact Set.disjoint_left.mpr fun v h1 h2 => hRv v (S9E_nSV0 h' h2) (S9C_sv a h1)
    · exact hS.2.2.1 a b (fun e => hii (by rw [e]))
  have s4 : ∀ k k' : Fin (S9E_J G L f1).card, k ≠ k' →
      Disjoint ((S9E_new G L R f1 fk).antistripVerts k)
        ((S9E_new G L R f1 fk).antistripVerts k') := by
    intro k k' hkk
    have hcc : S9E_ix G L f1 k ≠ S9E_ix G L f1 k' := fun e => hkk (S9E_ix_inj e)
    refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rw [S9E_nAV hS] at h1 h2
    exact Set.disjoint_left.mp (S9E_dis_cc hS hEP hcc) h1 h2
  have s5 : ∀ (i : Fin (L.m + 1)) (k : Fin (S9E_J G L f1).card),
      Disjoint ((S9E_new G L R f1 fk).stripVerts i) ((S9E_new G L R f1 fk).antistripVerts k) := by
    intro i k
    refine Set.disjoint_left.mpr fun v h1 h2 => ?_
    rw [S9E_nAV hS] at h2
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
    · exact hRv v (S9E_nSV0 h' h1) (S9C_av _ (S9E_off_sub hS h2))
    · exact Set.disjoint_left.mp (hS.2.2.2.2.1 a _) h1 (S9E_off_sub hS h2)
  have s6 : ∀ (i : Fin (L.m + 1)) (p : List V),
      IsRung G ((S9E_new G L R f1 fk).A i) ((S9E_new G L R f1 fk).C i)
        ((S9E_new G L R f1 fk).B i) p → Odd (p.length - 1) := by
    intro i p hp
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩
    · exact S9E_rung0_odd hG hS h' hp
    · exact hS.2.2.2.2.2.1 a p hp
  have s7 : ∀ (k : Fin (S9E_J G L f1).card) (q : List V),
      IsRung Gᶜ ((S9E_new G L R f1 fk).X k) ((S9E_new G L R f1 fk).Z k)
        ((S9E_new G L R f1 fk).Y k) q → Odd (q.length - 1) :=
    fun k q hq => hS.2.2.2.2.2.2.1 _ q (S9E_off_rung hq).1
  have s9 : 2 ≤ (S9E_J G L f1).card := by
    obtain ⟨k0, hk0⟩ := S9E_exists_k (f1 := f1) hS ⟨0, by omega⟩
    obtain ⟨k1, hk1⟩ := S9E_exists_k (f1 := f1) hS ⟨1, by omega⟩
    have : 1 < (S9E_J G L f1).card := Finset.one_lt_card.mpr
      ⟨S9E_ix G L f1 k0, S9E_ix_mem k0, S9E_ix G L f1 k1, S9E_ix_mem k1, fun e => by
        have := congrArg Prod.fst e
        rw [hk0, hk1] at this
        simp [Fin.ext_iff] at this⟩
    omega
  have s10 : ∀ i i' : Fin (L.m + 1), i ≠ i' →
      IsAnticompleteTo G ((S9E_new G L R f1 fk).stripVerts i)
        ((S9E_new G L R f1 fk).stripVerts i') := by
    intro i i' hii
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨b, rfl⟩
    · exact absurd rfl hii
    · exact fun u hu w hw => hRS u (S9E_nSV0 h' hu) w (S9E_asv hw)
    · exact fun u hu w hw hh => hRS w (S9E_nSV0 h' hw) u (S9E_asv hu) hh.symm
    · exact hS.2.2.2.2.2.2.2.2.2.1 a b (fun e => hii (by rw [e]))
  have s11 : ∀ k k' : Fin (S9E_J G L f1).card, k ≠ k' →
      IsCompleteTo G ((S9E_new G L R f1 fk).antistripVerts k)
        ((S9E_new G L R f1 fk).antistripVerts k') := by
    intro k k' hkk u hu w hw
    have hcc : S9E_ix G L f1 k ≠ S9E_ix G L f1 k' := fun e => hkk (S9E_ix_inj e)
    rw [S9E_nAV hS] at hu hw
    exact S9E_comp_cc hG hS h' hcc u hu w hw
  have s12 : ∀ (i : Fin (L.m + 1)) (k : Fin (S9E_J G L f1).card),
      (S9E_new G L R f1 fk).Par G i k ∨ (S9E_new G L R f1 fk).CoPar G i k := by
    intro i k
    rw [S9E_nco hS h' i k]
    exact em _
  have hi0 : ∃ i0 : Fin L.m, True := ⟨⟨0, by omega⟩, trivial⟩
  obtain ⟨i0, -⟩ := hi0
  have s13 : ∀ i i' : Fin (L.m + 1), i < i' → ∃ k k' : Fin (S9E_J G L f1).card,
      k ≠ k' ∧ (S9E_new G L R f1 fk).IsTwist G i i' k k' := by
    intro i i' hlt
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨a, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ i' with rfl | ⟨b, rfl⟩
    · exact absurd hlt (lt_irrefl _)
    · obtain ⟨c, hc, hci⟩ := hAg b
      obtain ⟨c', hc', hci'⟩ := hDis b
      obtain ⟨k, hk⟩ := S9E_ix_surj hc
      obtain ⟨k', hk'⟩ := S9E_ix_surj hc'
      refine ⟨k, k', fun e => ?_, ?_⟩
      · rw [e, hk'] at hk; rw [hk] at hci'; exact hci' hci
      · rw [tw, S9E_nP0 hS h', S9E_nP0 hS h', S9E_nPs hS, S9E_nPs hS, hk, hk']
        tauto
    · exact absurd hlt (Fin.not_lt_zero _)
    · have hab : a < b := Fin.succ_lt_succ_iff.mp hlt
      obtain ⟨j, j', hjj, ht⟩ := hS.2.2.2.2.2.2.2.2.2.2.2.2.1 a b hab
      obtain ⟨k, hk⟩ := S9E_exists_k (f1 := f1) hS j
      obtain ⟨k', hk'⟩ := S9E_exists_k (f1 := f1) hS j'
      refine ⟨k, k', fun e => hjj (by rw [← hk, ← hk', e]), ?_⟩
      rw [tw, S9E_nPs hS, S9E_nPs hS, S9E_nPs hS, S9E_nPs hS, hk, hk']
      exact (S9C_twist_iff hS a b j j').mp ht
  have s14 : ∀ k k' : Fin (S9E_J G L f1).card, k < k' → ∃ i i' : Fin (L.m + 1),
      i ≠ i' ∧ (S9E_new G L R f1 fk).IsTwist G i i' k k' := by
    intro k k' hlt
    have hcc : S9E_ix G L f1 k ≠ S9E_ix G L f1 k' := fun e => (ne_of_lt hlt) (S9E_ix_inj e)
    by_cases hj : (S9E_ix G L f1 k).1 = (S9E_ix G L f1 k').1
    · have hb : ¬ ((S9E_ix G L f1 k).2 = true ↔ (S9E_ix G L f1 k').2 = true) :=
        fun e => hcc (Prod.ext hj (Bool.eq_iff_iff.mpr e))
      refine ⟨0, i0.succ, (Fin.succ_ne_zero i0).symm, ?_⟩
      rw [tw, S9E_nP0 hS h', S9E_nP0 hS h', S9E_nPs hS, S9E_nPs hS, hj]
      tauto
    · obtain ⟨i', hi', ht⟩ := S9C_exists_twist_i hS hj i0
      refine ⟨i0.succ, i'.succ, fun e => hi' (Fin.succ_inj.mp e).symm, ?_⟩
      rw [tw, S9E_nPs hS, S9E_nPs hS, S9E_nPs hS, S9E_nPs hS]
      exact (S9C_twist_iff hS i0 i' _ _).mp ht
  exact ⟨s1, S9E_nstrip hS, s3, s4, s5, s6, s7, by show 2 ≤ L.m + 1; omega, s9, s10, s11, s12, s13, s14⟩
end S9E1f
open StrongPerfectGraph.Main StrongPerfectGraph.DoubleSplit
section S9E1g
variable {V : Type*} {G : SimpleGraph V} {L : Striation V}
theorem S9E_Aadj (hS : IsStriation G L) {i : Fin L.m} {j : Fin L.n} {a : V} (ha : a ∈ L.A i) :
    (∀ w ∈ L.X j, (G.Adj a w ↔ L.Par G i j)) ∧ (∀ w ∈ L.Z j, G.Adj a w) ∧
      (∀ w ∈ L.Y j, (G.Adj a w ↔ ¬ L.Par G i j)) := by
  refine ⟨fun w hw => ⟨fun hh => ?_, fun hp => hp.1 a ha w (Or.inl hw)⟩, fun w hw => ?_,
    fun w hw => ⟨fun hh hp => hp.2.2.2 w hw a (Or.inl ha) hh.symm, fun hn => ?_⟩⟩
  · by_contra hn
    exact ((S9C_co_iff hS i j).mpr hn).2.2.2 w hw a (Or.inl ha) hh.symm
  · rcases hS.2.2.2.2.2.2.2.2.2.2.2.1 i j with hp | hp
    · exact hp.1 a ha w (Or.inr hw)
    · exact hp.1 a ha w (Or.inr hw)
  · exact ((S9C_co_iff hS i j).mpr hn).1 a ha w (Or.inl hw)
theorem S9E_Badj (hS : IsStriation G L) {i : Fin L.m} {j : Fin L.n} {b : V} (hb : b ∈ L.B i) :
    (∀ w ∈ L.X j, (G.Adj b w ↔ ¬ L.Par G i j)) ∧ (∀ w ∈ L.Z j, G.Adj b w) ∧
      (∀ w ∈ L.Y j, (G.Adj b w ↔ L.Par G i j)) := by
  refine ⟨fun w hw => ⟨fun hh hp => hp.2.2.1 w hw b (Or.inl hb) hh.symm, fun hn => ?_⟩,
    fun w hw => ?_, fun w hw => ⟨fun hh => ?_, fun hp => hp.2.1 b hb w (Or.inl hw)⟩⟩
  · exact ((S9C_co_iff hS i j).mpr hn).2.1 b hb w (Or.inl hw)
  · rcases hS.2.2.2.2.2.2.2.2.2.2.2.1 i j with hp | hp
    · exact hp.2.1 b hb w (Or.inr hw)
    · exact hp.2.1 b hb w (Or.inr hw)
  · by_contra hn
    exact ((S9C_co_iff hS i j).mpr hn).2.2.1 w hw b (Or.inl hb) hh.symm
theorem S9E_extR [Fintype V] [DecidableEq V] (hG : IsBerge G) (hL : IsMaximalStriation G L)
    {P : List V} {s t : V} (hP : IsInducedPath G P) (hs : P.head? = some s)
    (ht : P.getLast? = some t) (hst : s ≠ t) (hPv : ∀ v ∈ P, v ∉ L.verts)
    (hPS : ∀ v ∈ P, ∀ w ∈ L.allStripVerts, ¬ G.Adj v w)
    (hPT : ∀ v ∈ P, v ≠ s → v ≠ t → ∀ w ∈ L.allAntistripVerts, ¬ G.Adj v w) (i : Fin L.m)
    (hsX : ∀ j, ∀ w ∈ L.X j, (G.Adj s w ↔ L.Par G i j)) (hsZ : ∀ j, ∀ w ∈ L.Z j, G.Adj s w)
    (hsY : ∀ j, ∀ w ∈ L.Y j, (G.Adj s w ↔ ¬ L.Par G i j))
    (htX : ∀ j, ∀ w ∈ L.X j, (G.Adj t w ↔ ¬ L.Par G i j)) (htZ : ∀ j, ∀ w ∈ L.Z j, G.Adj t w)
    (htY : ∀ j, ∀ w ∈ L.Y j, (G.Adj t w ↔ L.Par G i j)) : False := by
  have hS := hL.1
  have sP : s ∈ P := List.mem_of_mem_head? hs
  have tP : t ∈ P := List.mem_of_getLast? ht
  have memP : ∀ v, v ∈ ({s} : Set V) ∨ v ∈ {v | v ∈ P ∧ v ≠ s ∧ v ≠ t} ∨ v ∈ ({t} : Set V) →
      v ∈ P := by
    rintro v (h1 | h1 | h1)
    · rw [Set.mem_singleton_iff.mp h1]; exact sP
    · exact h1.1
    · rw [Set.mem_singleton_iff.mp h1]; exact tP
  obtain ⟨a, ha⟩ := (hS.1 i).2.2.2.1
  obtain ⟨b, hb⟩ := (hS.1 i).2.2.2.2.1
  have hS' := S9E_ext hG hS i {s} {v | v ∈ P ∧ v ≠ s ∧ v ≠ t} {t}
    (fun v hv => hPv v (memP v hv))
    (Set.disjoint_singleton_left.mpr (fun hh => hh.2.1 rfl)) (Set.disjoint_singleton.mpr hst)
    (Set.disjoint_singleton_left.mpr (fun hh => hh.2.2 rfl))
    (fun v hv i' _ w hw => hPS v (memP v hv) w (S9E_asv hw))
    (fun v hv => ⟨a, ha, fun j w hw => by
      rw [Set.mem_singleton_iff.mp hv]
      have A := S9E_Aadj (j := j) hS ha
      rcases hw with (h1 | h1) | h1
      · rw [hsX j w h1, A.1 w h1]
      · exact iff_of_true (hsZ j w h1) (A.2.1 w h1)
      · rw [hsY j w h1, A.2.2 w h1]⟩)
    (fun v hv => ⟨b, hb, fun j w hw => by
      rw [Set.mem_singleton_iff.mp hv]
      have B := S9E_Badj (j := j) hS hb
      rcases hw with (h1 | h1) | h1
      · rw [htX j w h1, B.1 w h1]
      · exact iff_of_true (htZ j w h1) (B.2.1 w h1)
      · rw [htY j w h1, B.2.2 w h1]⟩)
    (fun v hv j w hw => hPT v hv.1 hv.2.1 hv.2.2 w (S9E_aav hw))
    (fun v hv => ⟨P, ⟨hP, s, t, hs, ht, fun u hu => ⟨fun hh => hh.elim
        (fun h' => absurd (S9C_sv i (Or.inl (Or.inl h'))) (hPv u hu)) id,
        fun e => Or.inr e⟩,
      fun u hu => ⟨fun hh => hh.elim (fun h' => absurd (S9C_sv i (Or.inr h')) (hPv u hu)) id,
        fun e => Or.inr e⟩,
      fun u hu h1 h2 => Or.inr ⟨hu, h1, h2⟩⟩, memP v hv⟩)
  exact S9E_contra hL hS' (Or.inl (Or.inl rfl)) (hPv s sP)
theorem S9E_adjQ (hS : IsStriation G L) {f1 fk : V}
    (hEP : ∀ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q → S9E_EP G f1 fk q)
    (Q : Fin L.n → Prop) (hall : ∀ c ∈ S9E_J G L f1, (c.2 = true ↔ Q c.1)) (j : Fin L.n) :
    (∀ w ∈ L.X j, (G.Adj f1 w ↔ Q j) ∧ (G.Adj fk w ↔ ¬ Q j)) ∧
      (∀ w ∈ L.Z j, G.Adj f1 w ∧ G.Adj fk w) ∧
      (∀ w ∈ L.Y j, (G.Adj f1 w ↔ ¬ Q j) ∧ (G.Adj fk w ↔ Q j)) := by
  have key : ∀ w ∈ L.antistripVerts j, ∃ b : Bool, w ∈ S9E_off G L f1 (j, b) ∧ (b = true ↔ Q j) :=
    fun w hw => by
      obtain ⟨b, hb⟩ := S9E_off_cover (f1 := f1) hS hw
      exact ⟨b, hb, hall (j, b) (S9E_mem_J.mpr ⟨w, hb⟩)⟩
  refine ⟨fun w hw => ?_, fun w hw => ?_, fun w hw => ?_⟩
  · obtain ⟨b, hb, hq⟩ := key w (Or.inl (Or.inl hw))
    have s := (S9E_side hS hEP hb).1 hw
    exact ⟨s.1.trans hq, s.2.trans (not_congr hq)⟩
  · obtain ⟨b, hb, -⟩ := key w (Or.inl (Or.inr hw))
    exact (S9E_side hS hEP hb).2.2 hw
  · obtain ⟨b, hb, hq⟩ := key w (Or.inr hw)
    have s := (S9E_side hS hEP hb).2.1 hw
    exact ⟨s.1.trans (not_congr hq), s.2.trans hq⟩
theorem S9E_claim1 {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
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
    (∃ v ∈ attachments G L.verts F, v ∈ L.allStripVerts) := by
  by_contra hno
  have hS := hL.1
  have hno' : ∀ v ∈ attachments G L.verts F, v ∉ L.allStripVerts :=
    fun v hv hv' => hno ⟨v, hv, hv'⟩
  have hFv : ∀ f ∈ F, f ∉ L.verts := fun f hf => Set.disjoint_left.mp hFdisj hf
  have hFS : ∀ f ∈ F, ∀ w ∈ L.allStripVerts, ¬ G.Adj f w :=
    fun f hf w hw hh => hno' w ⟨Or.inl hw, f, hf, hh.symm⟩ hw
  obtain ⟨j₁, q₁, hq₁, hq₁A⟩ : ∃ j q, IsRung Gᶜ (L.X j) (L.Z j) (L.Y j) q ∧
      ∀ v ∈ q, v ∈ attachments G L.verts F := by
    by_contra hc
    push_neg at hc
    exact hnl ⟨fun v hv => hv.1, fun i i' h1 _ => by
      obtain ⟨v, hv1, hv2⟩ := h1
      exact absurd (S9E_asv hv2) (hno' v hv1), hc,
      fun u hu w _ => absurd (S9E_asv (Set.mem_iUnion.mp hu.2).choose_spec) (hno' u hu.1)⟩
  obtain ⟨R, f1, fk, hR, hodd, hFR, hf1, hfk, hRT, hEP⟩ :=
    S9E_c1facts hG hEnl hOv hS hFdisj hFconn hmin hFS hq₁ (fun v hv => (hq₁A v hv).2)
  have h : S9E_Rdat G L R f1 fk := ⟨hR, hodd, hf1, hfk, fun v hv => hFv v ((hFR v).mpr hv),
    fun v hv => hFS v ((hFR v).mpr hv), hRT, hEP⟩
  have hne := S9E_Rd_ne h
  have hRv : ∀ v ∈ R, v ∉ L.verts := fun v hv => hFv v ((hFR v).mpr hv)
  have hRS : ∀ v ∈ R, ∀ w ∈ L.allStripVerts, ¬ G.Adj v w := fun v hv => hFS v ((hFR v).mpr hv)
  have hDis : ∀ i : Fin L.m, ∃ c ∈ S9E_J G L f1, ¬ (c.2 = true ↔ L.Par G i c.1) := by
    intro i
    by_contra hc
    have hall : ∀ c ∈ S9E_J G L f1, (c.2 = true ↔ L.Par G i c.1) :=
      fun c hc' => not_not.mp (fun e => hc ⟨c, hc', e⟩)
    have Q := S9E_adjQ hS hEP (fun j => L.Par G i j) hall
    exact S9E_extR hG hL hR hf1 hfk hne hRv hRS hRT i
      (fun j w hw => ((Q j).1 w hw).1) (fun j w hw => ((Q j).2.1 w hw).1)
      (fun j w hw => ((Q j).2.2 w hw).1) (fun j w hw => ((Q j).1 w hw).2)
      (fun j w hw => ((Q j).2.1 w hw).2) (fun j w hw => ((Q j).2.2 w hw).2)
  have hAg : ∀ i : Fin L.m, ∃ c ∈ S9E_J G L f1, (c.2 = true ↔ L.Par G i c.1) := by
    intro i
    by_contra hc
    have hall : ∀ c ∈ S9E_J G L f1, (c.2 = true ↔ ¬ L.Par G i c.1) := fun c hc' => by
      have : ¬ (c.2 = true ↔ L.Par G i c.1) := fun e => hc ⟨c, hc', e⟩
      tauto
    have Q := S9E_adjQ hS hEP (fun j => ¬ L.Par G i j) hall
    exact S9E_extR hG hL (S9C_ipr hR) (by rw [List.head?_reverse]; exact hfk)
      (by rw [List.getLast?_reverse]; exact hf1) (Ne.symm hne)
      (fun v hv => hRv v (List.mem_reverse.mp hv)) (fun v hv => hRS v (List.mem_reverse.mp hv))
      (fun v hv h1 h2 => hRT v (List.mem_reverse.mp hv) h2 h1) i
      (fun j w hw => ((Q j).1 w hw).2.trans not_not) (fun j w hw => ((Q j).2.1 w hw).2)
      (fun j w hw => ((Q j).2.2 w hw).2) (fun j w hw => ((Q j).1 w hw).1)
      (fun j w hw => ((Q j).2.1 w hw).1) (fun j w hw => ((Q j).2.2 w hw).1.trans not_not)
  have hS' := S9E_new_striation hG hS h hAg hDis
  apply hL.2 _ hS'
  have hf1' : f1 ∈ (S9E_new G L R f1 fk).verts :=
    Or.inl (Set.mem_iUnion.mpr ⟨(0 : Fin (L.m + 1)), Or.inl (Or.inl rfl)⟩)
  refine HasSubset.Subset.ssubset_of_not_subset (fun v hv => ?_)
    (fun hh => hRv f1 (List.mem_of_mem_head? hf1) (hh hf1'))
  rcases hv with hv | hv
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hv
    exact Or.inl (Set.mem_iUnion.mpr ⟨i.succ, hi⟩)
  · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
    obtain ⟨b, hb⟩ := S9E_off_cover (f1 := f1) hS hj
    obtain ⟨k, hk⟩ := S9E_ix_surj (S9E_mem_J.mpr ⟨v, hb⟩)
    refine Or.inr (Set.mem_iUnion.mpr ⟨k, (S9E_nAV hS k v).mpr ?_⟩)
    rw [hk]; exact hb
end S9E1g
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
    (∃ v ∈ attachments G L.verts F, v ∈ L.allStripVerts) :=
  S9E_claim1 G hG hEnl hOv L hL F hFdisj hFconn hFloc hnl hmin
