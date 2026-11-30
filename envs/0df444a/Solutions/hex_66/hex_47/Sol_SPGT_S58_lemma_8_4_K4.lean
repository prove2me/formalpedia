-- Prove2me | solution 1 for SPGT.S58.lemma_8_4_K4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T13:06:31.673743+00:00
-- url     : https://prove2.me/submissions/22b728bd-2341-436e-8da9-e41f969ab997

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_83.hex_74.Def_SPGT_S58d
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_5d.hex_ce.Def_StrongPerfectGraph_Main_IsProperTwoJoin
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem
import Theorems.hex_69.hex_cf.Thm_SPGT_S58_lemma_5_7
import Theorems.hex_f3.hex_22.Thm_SPGT_S58_outcome1_enlargement
import Theorems.hex_33.hex_b8.Thm_SPGT_S58_crst_8_3
import Theorems.hex_97.hex_83.Thm_SPGT_S58_choice_is_appearance
import Theorems.hex_79.hex_c0.Thm_SPGT_S58_lemma_8_1
import Theorems.hex_a4.hex_fe.Thm_SPGT_Tools_lemma_2_4
open StrongPerfectGraph.Main StrongPerfectGraph.LineGraph SPGT
namespace S58nK
section general
variable {V : Type*}
theorem ip_single (G : SimpleGraph V) (w : V) : IsInducedPath G [w] := by
  refine ⟨by simp, by simp, ?_⟩
  intro i j
  fin_cases i; fin_cases j; simp
theorem head_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.head? = some l[i] ↔ i = 0 := by
  rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    exact ((hnd.getElem_inj_iff).mp (Option.some_inj.mp h)).symm
  · rintro rfl; rfl
theorem last_iff {l : List V} (hnd : l.Nodup) {i : ℕ} (hi : i < l.length) :
    l.getLast? = some l[i] ↔ i + 1 = l.length := by
  rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
  constructor
  · intro h
    have := (hnd.getElem_inj_iff).mp (Option.some_inj.mp h)
    omega
  · intro h
    congr 2
    omega
theorem ip_append {G : SimpleGraph V} {p q : List V} (hp : IsInducedPath G p)
    (hq : IsInducedPath G q) (hd : ∀ x ∈ p, x ∉ q)
    (hc : ∀ x ∈ p, ∀ y ∈ q, G.Adj x y ↔ (p.getLast? = some x ∧ q.head? = some y)) :
    IsInducedPath G (p ++ q) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  obtain ⟨hne', hnd', hB⟩ := hq
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  have hpos' : 0 < q.length := List.length_pos_iff.mpr hne'
  refine ⟨by simp [hne], ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hnd, hnd', ?_⟩
    intro x hx z hz
    rintro rfl
    exact hd x hx hz
  · have key : ∀ i (hi : i < p.length) k (hk : k < q.length),
        (G.Adj p[i] q[k] ↔ i + 1 = p.length ∧ k = 0) := by
      intro i hi k hk
      rw [hc _ (List.getElem_mem hi) _ (List.getElem_mem hk), last_iff hnd hi, head_iff hnd' hk]
    intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_append] at hi hj
    simp only [List.get_eq_getElem]
    rcases Nat.lt_or_ge i.1 p.length with hil | hil <;>
      rcases Nat.lt_or_ge j.1 p.length with hjl | hjl
    · rw [List.getElem_append_left hil, List.getElem_append_left hjl]
      exact hA ⟨i, hil⟩ ⟨j, hjl⟩
    · rw [List.getElem_append_left hil, List.getElem_append_right hjl, key _ hil _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_left hjl, G.adj_comm,
        key _ hjl _ (by omega)]
      omega
    · rw [List.getElem_append_right hil, List.getElem_append_right hjl]
      have := hB ⟨i - p.length, by omega⟩ ⟨j - p.length, by omega⟩
      simp only [List.get_eq_getElem] at this
      rw [this]
      omega
theorem ip_reverse {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) :
    IsInducedPath G p.reverse := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨by simpa using hne, List.nodup_reverse.mpr hnd, ?_⟩
  intro i j
  have hi := i.2
  have hj := j.2
  simp only [List.length_reverse] at hi hj
  simp only [List.get_eq_getElem, List.getElem_reverse]
  have := hA ⟨p.length - 1 - i, by omega⟩ ⟨p.length - 1 - j, by omega⟩
  simp only [List.get_eq_getElem] at this
  rw [this]
  omega
theorem ip_drop {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : t < p.length) : IsInducedPath G (p.drop t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  refine ⟨?_, hnd.sublist (List.drop_sublist _ _), ?_⟩
  · intro h
    have := congrArg List.length h
    simp at this
    omega
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_drop] at hi hj
    simp only [List.get_eq_getElem, List.getElem_drop]
    have := hA ⟨t + i, by omega⟩ ⟨t + j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    omega
theorem ip_take {G : SimpleGraph V} {p : List V} (hp : IsInducedPath G p) {t : ℕ}
    (ht : 0 < t) : IsInducedPath G (p.take t) := by
  obtain ⟨hne, hnd, hA⟩ := hp
  have hpos : 0 < p.length := List.length_pos_iff.mpr hne
  refine ⟨?_, hnd.sublist (List.take_sublist _ _), ?_⟩
  · rw [Ne, List.take_eq_nil_iff]
    rintro (h | h)
    · omega
    · exact hne h
  · intro i j
    have hi := i.2
    have hj := j.2
    simp only [List.length_take] at hi hj
    simp only [List.get_eq_getElem, List.getElem_take]
    exact hA ⟨i, by omega⟩ ⟨j, by omega⟩
theorem ip_cons {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj w x ↔ l.head? = some x) :
    IsInducedPath G (w :: l) := by
  have := ip_append (ip_single G w) h (by simpa using hw) (by
    intro x hx y hy
    simp at hx; subst hx
    simp [hadj y hy])
  simpa using this
theorem ip_append_single {G : SimpleGraph V} {l : List V} {w : V} (h : IsInducedPath G l)
    (hw : w ∉ l) (hadj : ∀ x ∈ l, G.Adj x w ↔ l.getLast? = some x) :
    IsInducedPath G (l ++ [w]) :=
  ip_append h (ip_single G w) (by intro x hx hx'; simp at hx'; subst hx'; exact hw hx) (by
    intro x hx y hy
    simp at hy; subst hy
    simp [hadj x hx])
theorem hole_of_path {V : Type*} (G : SimpleGraph V) (y : V) (Q : List V)
    (hQ : IsInducedPath G Q) (h3 : 3 ≤ Q.length) (hy : y ∉ Q)
    (hadj : ∀ k (hk : k < Q.length), (G.Adj y Q[k] ↔ k = 0 ∨ k = Q.length - 1)) :
    IsHole G (y :: Q) := by
  refine ⟨by simp; omega, List.nodup_cons.mpr ⟨hy, hQ.2.1⟩, ?_⟩
  intro i j
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  simp only [List.length_cons] at hi hj
  simp only [List.get_eq_getElem, List.length_cons]
  rcases i with _ | i <;> rcases j with _ | j
  · simp only [List.getElem_cons_zero, SimpleGraph.irrefl, false_iff]
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [hadj j (by omega), Nat.mod_eq_of_lt (by omega)]
    constructor
    · rintro (h | h)
      · left; omega
      · right; rw [show j + 1 + 1 = Q.length + 1 by omega, Nat.mod_self]
    · rintro (h | h)
      · left; omega
      · right
        by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
    rw [G.adj_comm, hadj i (by omega), Nat.mod_eq_of_lt (show 0 + 1 < Q.length + 1 by omega)]
    constructor
    · rintro (h | h)
      · right; omega
      · left; rw [show i + 1 + 1 = Q.length + 1 by omega, Nat.mod_self]
    · rintro (h | h)
      · by_contra hne
        rw [Nat.mod_eq_of_lt (by omega)] at h; omega
      · left; omega
  · simp only [List.getElem_cons_succ]
    have := hQ.2.2 ⟨i, by omega⟩ ⟨j, by omega⟩
    simp only [List.get_eq_getElem] at this
    rw [this]
    constructor
    · rintro (h | h)
      · left; rw [Nat.mod_eq_of_lt (by omega)]; omega
      · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
    · rintro (h | h)
      · left
        rcases Nat.lt_or_ge (i + 1 + 1) (Q.length + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h; omega
        · rw [show i + 1 + 1 = Q.length + 1 by omega, Nat.mod_self] at h; omega
      · right
        rcases Nat.lt_or_ge (j + 1 + 1) (Q.length + 1) with h' | h'
        · rw [Nat.mod_eq_of_lt h'] at h; omega
        · rw [show j + 1 + 1 = Q.length + 1 by omega, Nat.mod_self] at h; omega
theorem nodup_head_last {V : Type*} (l : List V) (hl : l.Nodup) (h : V)
    (h1 : l.head? = some h) (h2 : l.getLast? = some h) : l.length = 1 := by
  rcases l with _ | ⟨a, t⟩
  · simp at h1
  · rcases t with _ | ⟨b, t⟩
    · rfl
    · exfalso
      simp only [List.head?_cons, Option.some.injEq] at h1
      subst h1
      rw [List.getLast?_eq_getLast_of_ne_nil (by simp)] at h2
      simp only [Option.some.injEq] at h2
      have hm : (a :: b :: t).getLast (by simp) ∈ b :: t := by
        rw [List.getLast_cons (by simp)]; exact List.getLast_mem _
      rw [h2] at hm
      exact (List.nodup_cons.mp hl).1 hm
theorem same_edge {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V)
    (hR : IsAppearance J G R) (u v w x : W) (huv : J.Adj u v) (hwx : J.Adj w x) (z : V)
    (h1 : z ∈ R u v) (h2 : z ∈ R w x) : s(u, v) = s(w, x) := by
  by_contra h
  exact hR.2.1 u v w x huv hwx h z h1 h2
end general
section strip
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}
theorem st_sh (hS : IsStripSystem J G S N) {u v w : W} (huv : J.Adj u v) (huw : J.Adj u w)
    (hvw : v ≠ w) {x z : V} (hx : x ∈ S u v) (hz : z ∈ S u w) :
    G.Adj x z ↔ x ∈ N u ∧ z ∈ N u := hS.2.2.2.2.2.1 u v w huv huw hvw x hx z hz
theorem st_dj (hS : IsStripSystem J G S N) {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x)
    (hne : s(u, v) ≠ s(w, x)) {z : V} (h1 : z ∈ S u v) (h2 : z ∈ S w x) : False :=
  (Set.disjoint_left.mp (hS.2.1 u v w x huv hwx hne)) h1 h2
theorem st_symm (hS : IsStripSystem J G S N) {u v : W} (huv : J.Adj u v) : S u v = S v u :=
  hS.1 u v huv
variable {R : W → W → List V}
theorem ch_S (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) {z : V}
    (hz : z ∈ R u v) : z ∈ S u v := (hR u v huv).1.2.1 z hz
theorem ch_Nu (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) {z : V}
    (hz : z ∈ R u v) : z ∈ N u ↔ (R u v).head? = some z := (hR u v huv).1.2.2.1 z hz
theorem ch_Nv (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) {z : V}
    (hz : z ∈ R u v) : z ∈ N v ↔ (R u v).getLast? = some z := (hR u v huv).1.2.2.2 z hz
theorem ch_ip (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) :
    IsInducedPath G (R u v) := (hR u v huv).1.1
theorem ch_rev (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) :
    R v u = (R u v).reverse := (hR u v huv).2
theorem ch_last (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) :
    (R u v).getLast? = (R v u).head? := by rw [ch_rev hR huv, List.head?_reverse]
theorem ch_mem_rev (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) {z : V}
    (hz : z ∈ R v u) : z ∈ R u v := by
  rw [ch_rev hR huv] at hz; exact List.mem_reverse.mp hz
theorem ch_head_ex (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) :
    ∃ h, (R u v).head? = some h := by
  have hne := (ch_ip hR huv).1
  cases hl : R u v with
  | nil => exact absurd hl hne
  | cons c t => exact ⟨c, rfl⟩
theorem ch_single (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) {h : V}
    (h1 : (R u v).head? = some h) (h2 : (R v u).head? = some h) : (R u v).length = 1 := by
  rw [← ch_last hR huv] at h2
  exact nodup_head_last _ (ch_ip hR huv).2.1 h h1 h2
theorem ch_len_rev (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) :
    (R v u).length = (R u v).length := by rw [ch_rev hR huv, List.length_reverse]
theorem ch_head_single (hR : IsChoiceOfRungs J G S N R) {u v : W} (huv : J.Adj u v) {h : V}
    (h1 : (R u v).head? = some h) (hl : (R u v).length = 1) : (R v u).head? = some h := by
  rw [← ch_last hR huv]
  rcases hR' : R u v with _ | ⟨x, t⟩
  · rw [hR'] at hl; simp at hl
  · rw [hR'] at hl h1
    simp only [List.length_cons, add_eq_right, List.length_eq_zero_iff] at hl
    subst hl
    simpa using h1
end strip
section link
variable {W V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph W} {G : SimpleGraph V}
  {S : W → W → Set V} {N : W → Set V}
theorem link (hG : IsBerge G) (hS : IsStripSystem J G S N) (R₁ R₂ : W → W → List V)
    (hR₁ : IsChoiceOfRungs J G S N R₁) (hR₂ : IsChoiceOfRungs J G S N R₂)
    (a b c d : W) (hab : J.Adj a b) (hac : J.Adj a c) (had : J.Adj a d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) (y : V) (rab rba r'ab rac rad rda : V)
    (e1 : (R₁ a b).head? = some rab) (e2 : (R₁ b a).head? = some rba)
    (e3 : (R₂ a b).head? = some r'ab) (e4 : (R₁ a c).head? = some rac)
    (e5 : (R₁ a d).head? = some rad) (e6 : (R₁ d a).head? = some rda)
    (hne : rba ≠ rab) (hX1 : G.Adj y rba) (hX2 : G.Adj y rac) (hX3 : G.Adj y rda)
    (hn2 : ¬ G.Adj y rad) (hF1 : ∀ z ∈ R₂ a b, ¬ G.Adj y z)
    (hz : ∃ z ∈ R₂ a b, G.Adj rba z) : False := by
  classical
  have hba_mem : rba ∈ R₁ a b := ch_mem_rev hR₁ hab (List.mem_of_head? e2)
  have hbS : rba ∈ S a b := ch_S hR₁ hab hba_mem
  have hbN : rba ∉ N a := by
    rw [ch_Nu hR₁ hab hba_mem, e1]; intro h; exact hne (Option.some_inj.mp h).symm
  set L := R₂ a b with hLdef
  have hL : IsInducedPath G L := ch_ip hR₂ hab
  have hbL : rba ∉ L := fun h => hF1 _ h hX1
  have hex : ∃ k, ∃ hk : k < L.length, G.Adj rba L[k] := by
    obtain ⟨z, hzL, hzA⟩ := hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hzL
    exact ⟨k, hk, hzA⟩
  let k := Nat.find hex
  obtain ⟨hk, hkA⟩ := Nat.find_spec hex
  have hmin : ∀ i, i < k → ∀ hi : i < L.length, ¬ G.Adj rba L[i] := fun i hi hi' h =>
    Nat.find_min hex hi ⟨hi', h⟩
  let P0 := L.take (k + 1) ++ [rba]
  have htl : (L.take (k + 1)).length = k + 1 := by simp; omega
  have hP0 : IsInducedPath G P0 := by
    refine ip_append_single (ip_take hL (by omega)) (fun h => hbL (List.mem_of_mem_take h)) ?_
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    rw [last_iff ((hL.2.1).sublist (List.take_sublist _ _)) hi, htl]
    rw [htl] at hi
    simp only [List.getElem_take]
    constructor
    · intro hA
      by_contra hik
      exact hmin i (by omega) (by omega) (G.adj_symm hA)
    · intro hik
      have : i = k := by omega
      subst this
      exact G.adj_symm hkA
  let av : Fin 3 → V := ![r'ab, rac, rad]
  let P : Fin 3 → List V := ![P0, [rac], R₁ a d]
  let t : Fin 3 → W := ![b, c, d]
  have ht : ∀ i, J.Adj a (t i) := by
    intro i; fin_cases i
    · exact hab
    · exact hac
    · exact had
  have htinj : ∀ i j, i ≠ j → t i ≠ t j := by
    intro i j hij
    have h1 := hbc.symm; have h2 := hbd.symm; have h3 := hcd.symm
    fin_cases i <;> fin_cases j <;> simp_all [t]
  have hPS : ∀ i, ∀ x ∈ P i, x ∈ S a (t i) ∧ (x ∈ N a ↔ x = av i) := by
    intro i x hx
    fin_cases i
    · simp only [P, t, av, Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero] at hx ⊢
      rcases List.mem_append.mp hx with hx | hx
      · have hxL := List.mem_of_mem_take hx
        refine ⟨ch_S hR₂ hab hxL, ?_⟩
        rw [ch_Nu hR₂ hab hxL]
        show (R₂ a b).head? = some x ↔ x = r'ab
        rw [e3]; exact ⟨fun h => (Option.some_inj.mp h).symm, fun h => h ▸ rfl⟩
      · simp only [List.mem_singleton] at hx
        subst hx
        refine ⟨hbS, ?_⟩
        constructor
        · intro h; exact absurd h hbN
        · intro h; exfalso; subst h; exact hbL (List.mem_of_head? e3)
    · simp only [P, t, av, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        List.mem_singleton] at hx ⊢
      subst hx
      refine ⟨ch_S hR₁ hac (List.mem_of_head? e4), ?_⟩
      rw [ch_Nu hR₁ hac (List.mem_of_head? e4), e4]; simp
    · simp only [P, t, av, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val] at hx ⊢
      refine ⟨ch_S hR₁ had hx, ?_⟩
      rw [ch_Nu hR₁ had hx, e5]
      exact ⟨fun h => (Option.some_inj.mp h).symm, fun h => h ▸ rfl⟩
  have hPip : ∀ i, IsInducedPath G (P i) := by
    intro i; fin_cases i
    · exact hP0
    · exact ip_single G rac
    · exact ch_ip hR₁ had
  have hha : ∀ i, (P i).head? = some (av i) := by
    intro i; fin_cases i
    · show (L.take (k + 1) ++ [rba]).head? = some r'ab
      rw [List.head?_append, List.head?_take]
      simp only [Nat.add_one_ne_zero, if_false]
      rw [e3]; rfl
    · rfl
    · exact e5
  have hdisj : ∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j := by
    intro i j hij x hi hj
    have h1 := (hPS i x hi).1
    have h2 := (hPS j x hj).1
    refine st_dj hS (ht i) (ht j) ?_ h1 h2
    intro he
    rcases Sym2.eq_iff.mp he with ⟨-, h⟩ | ⟨h, h'⟩
    · exact htinj i j hij h
    · exact (ht j).ne h
  have hedge : ∀ i j, i ≠ j → ∀ x ∈ P i, ∀ z ∈ P j, (G.Adj x z ↔ x = av i ∧ z = av j) := by
    intro i j hij x hx z hz
    rw [st_sh hS (ht i) (ht j) (htinj i j hij) (hPS i x hx).1 (hPS j z hz).1,
      (hPS i x hx).2, (hPS j z hz).2]
  have hv : ∀ i, ∃ x ∈ P i, G.Adj y x := by
    intro i; fin_cases i
    · exact ⟨rba, List.mem_append_right _ (List.mem_singleton_self _), hX1⟩
    · exact ⟨rac, List.mem_singleton_self _, hX2⟩
    · exact ⟨rda, ch_mem_rev hR₁ had (List.mem_of_head? e6), hX3⟩
  obtain ⟨i, j, hij, hi, hj⟩ := SPGT.Tools.lemma_2_4 G hG y av P hPip hha hdisj hedge hv
  have hr'ab : ¬ G.Adj y r'ab := hF1 _ (List.mem_of_head? e3)
  fin_cases i <;> fin_cases j <;> simp_all [av]
end link
section more
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V} {S : W → W → Set V} {N : W → Set V}
  {R R' : W → W → List V}
theorem ch_sh (hS : IsStripSystem J G S N) (hR : IsChoiceOfRungs J G S N R)
    (hR' : IsChoiceOfRungs J G S N R') {u v w : W} (huv : J.Adj u v) (huw : J.Adj u w)
    (hvw : v ≠ w) {x z : V} (hx : x ∈ R u v) (hz : z ∈ R' u w) :
    G.Adj x z ↔ (R u v).head? = some x ∧ (R' u w).head? = some z := by
  rw [st_sh hS huv huw hvw (ch_S hR huv hx) (ch_S hR' huw hz), ch_Nu hR huv hx, ch_Nu hR' huw hz]
theorem ch_disj (hS : IsStripSystem J G S N) (hR : IsChoiceOfRungs J G S N R)
    (hR' : IsChoiceOfRungs J G S N R') {u v w x : W} (huv : J.Adj u v) (hwx : J.Adj w x)
    (hne : s(u, v) ≠ s(w, x)) {p : V} (h1 : p ∈ R u v) (h2 : p ∈ R' w x) : False :=
  st_dj hS huv hwx hne (ch_S hR huv h1) (ch_S hR' hwx h2)
theorem sat_use {X : Set V} (hs : Saturates J (appS R) (appN J R) X) {u v w : W} (huv : J.Adj u v)
    (huw : J.Adj u w) {x z : V} (hx : (R u v).head? = some x) (hz : (R u w).head? = some z)
    (hxX : x ∉ X) (hzX : z ∉ X) : v = w :=
  hs u v w huv huw (fun h => hxX (h ⟨⟨v, huv, hx⟩, List.mem_of_head? hx⟩))
    (fun h => hzX (h ⟨⟨w, huw, hz⟩, List.mem_of_head? hz⟩))
theorem notsub (hA : IsAppearance J G R) {X : Set V} {u v : W} (huv : J.Adj u v)
    (h : ¬ (appN J R u ∩ appS R u v ⊆ X)) {k : V} (hk : (R u v).head? = some k) : k ∉ X := by
  intro hkX; apply h
  rintro x ⟨⟨t, hut, hxt⟩, hxS⟩
  have e := same_edge J G R hA u t u v hut huv x (List.mem_of_head? hxt) hxS
  have htv : t = v := by
    rcases Sym2.eq_iff.mp e with ⟨-, h⟩ | ⟨h1, -⟩
    · exact h
    · exact absurd h1 huv.ne
  subst htv
  rw [hxt] at hk
  cases hk
  exact hkX
theorem U1 (hA : IsAppearance J G R) {X' : Set V} {p q : W}
    (hb : X' \ appS R p q = (appN J R p ∪ appN J R q) \ appS R p q) (hpq : J.Adj p q)
    {u v : W} (huv : J.Adj u v) {z : V} (hz : z ∈ R u v) (hzX : z ∈ X')
    (hne : s(u, v) ≠ s(p, q)) :
    ∃ w t, (w = p ∨ w = q) ∧ J.Adj w t ∧ (R w t).head? = some z ∧ s(u, v) = s(w, t) := by
  have h : z ∈ X' \ appS R p q := ⟨hzX, fun h => hA.2.1 u v p q huv hpq hne z hz h⟩
  rw [hb] at h
  rcases h.1 with ⟨t, ht, hh⟩ | ⟨t, ht, hh⟩
  · exact ⟨p, t, Or.inl rfl, ht, hh, same_edge J G R hA u v p t huv ht z hz (List.mem_of_head? hh)⟩
  · exact ⟨q, t, Or.inr rfl, ht, hh, same_edge J G R hA u v q t huv ht z hz (List.mem_of_head? hh)⟩
theorem U2 (hA : IsAppearance J G R) {X' : Set V} {p q : W}
    (hb : X' \ appS R p q = (appN J R p ∪ appN J R q) \ appS R p q) (hpq : J.Adj p q)
    {w t : W} (hw : w = p ∨ w = q) (hwt : J.Adj w t) (hne : s(w, t) ≠ s(p, q)) {k : V}
    (hk : (R w t).head? = some k) : k ∈ X' := by
  have hkS : k ∉ appS R p q := fun h =>
    hne (same_edge J G R hA w t p q hwt hpq k (List.mem_of_head? hk) h)
  have h : k ∈ (appN J R p ∪ appN J R q) \ appS R p q := by
    refine ⟨?_, hkS⟩
    rcases hw with rfl | rfl
    · exact Or.inl ⟨t, hwt, hk⟩
    · exact Or.inr ⟨t, hwt, hk⟩
  rw [← hb] at h
  exact h.1
theorem hb_swap (hA : IsAppearance J G R) {X' : Set V} {p q : W} (hpq : J.Adj p q)
    (hb : X' \ appS R p q = (appN J R p ∪ appN J R q) \ appS R p q) :
    X' \ appS R q p = (appN J R q ∪ appN J R p) \ appS R q p := by
  have e : appS R q p = appS R p q := by
    ext x; simp only [appS, Set.mem_setOf_eq, (hA.1 p q hpq).2, List.mem_reverse]
  rw [e, Set.union_comm, hb]
theorem fk2 (hA : IsAppearance J G R) {X' : Set V} {b₀ w v₁ v₂ : W} {k₁ k₂ : V}
    (hb : X' ⊆ appN J R b₀) (hne : v₁ ≠ v₂) (hv1 : J.Adj w v₁) (hv2 : J.Adj w v₂)
    (hk1 : (R w v₁).head? = some k₁) (hk2 : (R w v₂).head? = some k₂) (hx1 : k₁ ∈ X')
    (hx2 : k₂ ∈ X') : w = b₀ := by
  by_contra hwb
  obtain ⟨t₁, ht1, hht1⟩ := hb hx1
  obtain ⟨t₂, ht2, hht2⟩ := hb hx2
  have e1 := same_edge J G R hA w v₁ b₀ t₁ hv1 ht1 k₁ (List.mem_of_head? hk1) (List.mem_of_head? hht1)
  have e2 := same_edge J G R hA w v₂ b₀ t₂ hv2 ht2 k₂ (List.mem_of_head? hk2) (List.mem_of_head? hht2)
  have f1 : v₁ = b₀ := by
    rcases Sym2.eq_iff.mp e1 with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hwb
    · exact h
  have f2 : v₂ = b₀ := by
    rcases Sym2.eq_iff.mp e2 with ⟨h, -⟩ | ⟨-, h⟩
    · exact absurd h hwb
    · exact h
  exact hne (f1.trans f2.symm)
theorem fk3 (hA : IsAppearance J G R) {X' : Set V} {b1 b2 w v₁ v₂ : W} {k₁ k₂ : V}
    (hb12 : J.Adj b1 b2) (hb : X' ⊆ appS R b1 b2) (hne : v₁ ≠ v₂) (hv1 : J.Adj w v₁)
    (hv2 : J.Adj w v₂) (hk1 : (R w v₁).head? = some k₁) (hk2 : (R w v₂).head? = some k₂)
    (hx1 : k₁ ∈ X') (hx2 : k₂ ∈ X') : False := by
  have e1 := same_edge J G R hA w v₁ b1 b2 hv1 hb12 k₁ (List.mem_of_head? hk1) (hb hx1)
  have e2 := same_edge J G R hA w v₂ b1 b2 hv2 hb12 k₂ (List.mem_of_head? hk2) (hb hx2)
  rw [← e2] at e1
  rcases Sym2.eq_iff.mp e1 with ⟨-, h⟩ | ⟨h, h'⟩
  · exact hne h
  · exact hne (h'.trans h)
theorem fk4 (hA : IsAppearance J G R) {X' : Set V} {b1 b2 w v₁ v₂ : W} {k₁ k₂ : V}
    (hb12 : J.Adj b1 b2) (hb : X' \ appS R b1 b2 = appN J R b1 \ appS R b1 b2) (hne : v₁ ≠ v₂)
    (hv1 : J.Adj w v₁) (hv2 : J.Adj w v₂) (hk1 : (R w v₁).head? = some k₁)
    (hk2 : (R w v₂).head? = some k₂) (hx1 : k₁ ∈ X') (hx2 : k₂ ∈ X') : w = b1 := by
  by_contra hw
  have hcase : ∀ v k, J.Adj w v → (R w v).head? = some k → k ∈ X' → v = b1 := by
    intro v k hv hk hx
    by_cases hS' : k ∈ appS R b1 b2
    · have e := same_edge J G R hA w v b1 b2 hv hb12 k (List.mem_of_head? hk) hS'
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hw
      · exact h
    · have hk' : k ∈ X' \ appS R b1 b2 := ⟨hx, hS'⟩
      rw [hb] at hk'
      obtain ⟨t, ht, hht⟩ := hk'.1
      have e := same_edge J G R hA w v b1 t hv ht k (List.mem_of_head? hk) (List.mem_of_head? hht)
      rcases Sym2.eq_iff.mp e with ⟨h, -⟩ | ⟨-, h⟩
      · exact absurd h hw
      · exact h
  exact hne ((hcase _ _ hv1 hk1 hx1).trans (hcase _ _ hv2 hk2 hx2).symm)
end more
theorem hole_mem {V : Type*} (G : SimpleGraph V) (y : V) (Q : List V) (hQ : IsInducedPath G Q)
    (h3 : 3 ≤ Q.length) (hy : y ∉ Q) (p q : V) (hp : Q.head? = some p)
    (hq : Q.getLast? = some q) (h1 : G.Adj y p) (h2 : G.Adj y q)
    (hoth : ∀ x ∈ Q, G.Adj y x → x = p ∨ x = q) : IsHole G (y :: Q) := by
  refine hole_of_path G y Q hQ h3 hy ?_
  intro k hk
  have hnd := hQ.2.1
  constructor
  · intro hA
    rcases hoth _ (List.getElem_mem hk) hA with h | h
    · left; rw [← h] at hp; exact (head_iff hnd hk).mp hp
    · right; rw [← h] at hq; have := (last_iff hnd hk).mp hq; omega
  · rintro (h | h)
    · have := (head_iff hnd hk).mpr h
      rw [hp] at this; cases this; exact h1
    · have := (last_iff hnd hk).mpr (by omega)
      rw [hq] at this; cases this; exact h2
theorem getLast_cc {V : Type*} (x z : V) (L1 L2 : List V) (h : L2 ≠ []) :
    (x :: z :: (L1 ++ L2)).getLast? = L2.getLast? := by
  rw [List.getLast?_cons_cons, List.getLast?_cons, List.getLast?_append]
  rcases hL : L2.getLast? with _ | w
  · simp at hL; exact absurd hL h
  · simp
section holes
variable {W V : Type*} {J : SimpleGraph W} {G : SimpleGraph V}
  {S : W → W → Set V} {N : W → Set V}
theorem holeA (hS : IsStripSystem J G S N) (R₁ R₂ : W → W → List V)
    (hR₁ : IsChoiceOfRungs J G S N R₁) (hR₂ : IsChoiceOfRungs J G S N R₂)
    (a b d : W) (Aab : J.Adj a b) (Abd : J.Adj b d) (Aad : J.Adj a d)
    (y : V) (hy : ∀ u v, J.Adj u v → y ∉ S u v)
    (rab rba rbd rda : V) (eab : (R₁ a b).head? = some rab) (eba : (R₁ b a).head? = some rba)
    (ebd : (R₁ b d).head? = some rbd) (eda : (R₁ d a).head? = some rda)
    (hne : rba ≠ rab) (hbdl : (R₁ b d).length ≠ 1)
    (hno : ∀ z ∈ R₂ a b, ¬ G.Adj rba z) (hF1 : ∀ z ∈ R₂ a b, ¬ G.Adj y z)
    (hy1 : G.Adj y rba) (hy2 : ¬ G.Adj y rbd) (hy3 : ∀ z ∈ R₁ a d, G.Adj y z → z = rda)
    (hy4 : G.Adj y rda) :
    IsHole G (y :: rba :: rbd :: (R₂ b a ++ R₁ a d)) := by
  have hab := Aab.ne; have hbd := Abd.ne; have had := Aad.ne
  have hba := hab.symm; have hdb := hbd.symm; have hda := had.symm
  have Aba := Aab.symm; have Adb := Abd.symm; have Ada := Aad.symm
  have rbaM : rba ∈ R₁ a b := ch_mem_rev hR₁ Aab (List.mem_of_head? eba)
  have rbdM : rbd ∈ R₁ b d := List.mem_of_head? ebd
  have rdaM : rda ∈ R₁ a d := ch_mem_rev hR₁ Aad (List.mem_of_head? eda)
  have n1 : s(b, a) ≠ s(a, d) := by rw [Ne, Sym2.eq_iff]; tauto
  have n2 : s(b, d) ≠ s(b, a) := by rw [Ne, Sym2.eq_iff]; tauto
  have n3 : s(b, d) ≠ s(a, d) := by rw [Ne, Sym2.eq_iff]; tauto
  have n4 : s(a, b) ≠ s(b, d) := by rw [Ne, Sym2.eq_iff]; tauto
  have n5 : s(a, b) ≠ s(a, d) := by rw [Ne, Sym2.eq_iff]; tauto
  have hL : IsInducedPath G (R₂ b a ++ R₁ a d) := by
    refine ip_append (ch_ip hR₂ Aba) (ch_ip hR₁ Aad) ?_ ?_
    · intro x h1 h2
      exact ch_disj hS hR₂ hR₁ Aba Aad n1 h1 h2
    · intro x hx z hz
      rw [ch_sh hS hR₂ hR₁ Aab Aad hbd (ch_mem_rev hR₂ Aab hx) hz, ch_last hR₂ Aba]
  have hbdnL : rbd ∉ R₂ b a ++ R₁ a d := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact ch_disj hS hR₁ hR₂ Abd Aba n2 rbdM h
    · exact ch_disj hS hR₁ hR₁ Abd Aad n3 rbdM h
  have hdl : (R₁ d b).head? ≠ some rbd := fun h => hbdl (ch_single hR₁ Abd ebd h)
  obtain ⟨h0, eh0⟩ := ch_head_ex hR₂ Aba
  have hL2 : IsInducedPath G (rbd :: (R₂ b a ++ R₁ a d)) := by
    refine ip_cons hL hbdnL ?_
    intro x hx
    have hLh : (R₂ b a ++ R₁ a d).head? = some h0 := by rw [List.head?_append, eh0]; rfl
    rw [hLh]
    rcases List.mem_append.mp hx with hx | hx
    · rw [ch_sh hS hR₁ hR₂ Abd Aba hda rbdM hx, ebd, eh0]; simp
    · have hx' : x ∈ R₁ d a := ch_mem_rev hR₁ Ada hx
      rw [ch_sh hS hR₁ hR₁ Adb Ada hba (ch_mem_rev hR₁ Adb rbdM) hx']
      constructor
      · rintro ⟨h, -⟩; exact absurd h hdl
      · intro h; exfalso
        have : x ∈ R₂ b a := List.mem_of_head? (eh0.trans h)
        exact ch_disj hS hR₂ hR₁ Aba Aad n1 this hx
  have hbanL : rba ∉ rbd :: (R₂ b a ++ R₁ a d) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact ch_disj hS hR₁ hR₁ Aab Abd n4 rbaM (by rw [h]; exact rbdM)
    rcases List.mem_append.mp h with h | h
    · exact hF1 _ (ch_mem_rev hR₂ Aab h) hy1
    · exact ch_disj hS hR₁ hR₁ Aab Aad n5 rbaM h
  have hQ : IsInducedPath G (rba :: rbd :: (R₂ b a ++ R₁ a d)) := by
    refine ip_cons hL2 hbanL ?_
    intro x hx
    show G.Adj rba x ↔ some rbd = some x
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [iff_true]
      exact (ch_sh hS hR₁ hR₁ Aba Abd had (List.mem_of_head? eba) rbdM).mpr ⟨eba, ebd⟩
    · have hxne : rbd ≠ x := fun h => hbdnL (by rw [h]; exact hx)
      simp only [Option.some.injEq, hxne, iff_false]
      rcases List.mem_append.mp hx with hx | hx
      · exact hno _ (ch_mem_rev hR₂ Aab hx)
      · rw [ch_sh hS hR₁ hR₁ Aab Aad hbd rbaM hx, eab]
        rintro ⟨h, -⟩; exact hne (Option.some_inj.mp h).symm
  have hlast : (rba :: rbd :: (R₂ b a ++ R₁ a d)).getLast? = some rda := by
    rw [getLast_cc _ _ _ _ (ch_ip hR₁ Aad).1, ch_last hR₁ Aad, eda]
  refine hole_mem G y _ hQ ?_ ?_ rba rda rfl hlast hy1 hy4 ?_
  · have := List.length_pos_of_ne_nil (ch_ip hR₁ Aad).1
    simp only [List.length_cons, List.length_append]; omega
  · intro h
    simp only [List.mem_cons, List.mem_append] at h
    rcases h with h | h | h | h
    · exact hy a b Aab (by rw [h]; exact ch_S hR₁ Aab rbaM)
    · exact hy b d Abd (by rw [h]; exact ch_S hR₁ Abd rbdM)
    · exact hy b a Aba (ch_S hR₂ Aba h)
    · exact hy a d Aad (ch_S hR₁ Aad h)
  · intro x hx hA
    simp only [List.mem_cons, List.mem_append] at hx
    rcases hx with h | h | h | h
    · exact Or.inl h
    · subst h; exact absurd hA hy2
    · exact absurd hA (hF1 _ (ch_mem_rev hR₂ Aab h))
    · exact Or.inr (hy3 _ h hA)
theorem holeB (hS : IsStripSystem J G S N) (R₁ R₂ : W → W → List V)
    (hR₁ : IsChoiceOfRungs J G S N R₁) (hR₂ : IsChoiceOfRungs J G S N R₂)
    (a b c : W) (Aab : J.Adj a b) (Abc : J.Adj b c) (Aac : J.Adj a c)
    (y : V) (hy : ∀ u v, J.Adj u v → y ∉ S u v)
    (rab rba rbc rac : V) (eab : (R₁ a b).head? = some rab) (eba : (R₁ b a).head? = some rba)
    (ebc : (R₁ b c).head? = some rbc) (eac : (R₁ a c).head? = some rac)
    (eca : (R₁ c a).head? = some rac)
    (hne : rba ≠ rab) (hbcl : (R₁ b c).length ≠ 1)
    (hno : ∀ z ∈ R₂ a b, ¬ G.Adj rba z) (hF1 : ∀ z ∈ R₂ a b, ¬ G.Adj y z)
    (hy1 : G.Adj y rba) (hy2 : ¬ G.Adj y rbc) (hy3 : G.Adj y rac) :
    IsHole G (y :: rba :: rbc :: (R₂ b a ++ [rac])) := by
  have hab := Aab.ne; have hbc := Abc.ne; have hac := Aac.ne
  have hba := hab.symm; have hcb := hbc.symm; have hca := hac.symm
  have Aba := Aab.symm; have Acb := Abc.symm; have Aca := Aac.symm
  have rbaM : rba ∈ R₁ a b := ch_mem_rev hR₁ Aab (List.mem_of_head? eba)
  have rbcM : rbc ∈ R₁ b c := List.mem_of_head? ebc
  have racM : rac ∈ R₁ a c := List.mem_of_head? eac
  have n1 : s(b, a) ≠ s(a, c) := by rw [Ne, Sym2.eq_iff]; tauto
  have n2 : s(b, c) ≠ s(b, a) := by rw [Ne, Sym2.eq_iff]; tauto
  have n3 : s(b, c) ≠ s(a, c) := by rw [Ne, Sym2.eq_iff]; tauto
  have n4 : s(a, b) ≠ s(b, c) := by rw [Ne, Sym2.eq_iff]; tauto
  have n5 : s(a, b) ≠ s(a, c) := by rw [Ne, Sym2.eq_iff]; tauto
  have hracL : rac ∉ R₂ b a := fun h => ch_disj hS hR₂ hR₁ Aba Aac n1 h racM
  have hL : IsInducedPath G (R₂ b a ++ [rac]) := by
    refine ip_append_single (ch_ip hR₂ Aba) hracL ?_
    intro x hx
    rw [ch_sh hS hR₂ hR₁ Aab Aac hbc (ch_mem_rev hR₂ Aab hx) racM, ch_last hR₂ Aba, eac]
    simp
  have hbcnL : rbc ∉ R₂ b a ++ [rac] := by
    intro h
    rcases List.mem_append.mp h with h | h
    · exact ch_disj hS hR₁ hR₂ Abc Aba n2 rbcM h
    · simp only [List.mem_singleton] at h
      exact ch_disj hS hR₁ hR₁ Abc Aac n3 rbcM (by rw [h]; exact racM)
  have hcl : (R₁ c b).head? ≠ some rbc := fun h => hbcl (ch_single hR₁ Abc ebc h)
  obtain ⟨h0, eh0⟩ := ch_head_ex hR₂ Aba
  have hL2 : IsInducedPath G (rbc :: (R₂ b a ++ [rac])) := by
    refine ip_cons hL hbcnL ?_
    intro x hx
    have hLh : (R₂ b a ++ [rac]).head? = some h0 := by rw [List.head?_append, eh0]; rfl
    rw [hLh]
    rcases List.mem_append.mp hx with hx | hx
    · rw [ch_sh hS hR₁ hR₂ Abc Aba hca rbcM hx, ebc, eh0]; simp
    · simp only [List.mem_singleton] at hx
      subst hx
      rw [ch_sh hS hR₁ hR₁ Acb Aca hba (ch_mem_rev hR₁ Acb rbcM) (ch_mem_rev hR₁ Aca racM)]
      constructor
      · rintro ⟨h, -⟩; exact absurd h hcl
      · intro h; exfalso
        exact hracL (List.mem_of_head? (eh0.trans h))
  have hbanL : rba ∉ rbc :: (R₂ b a ++ [rac]) := by
    intro h
    rcases List.mem_cons.mp h with h | h
    · exact ch_disj hS hR₁ hR₁ Aab Abc n4 rbaM (by rw [h]; exact rbcM)
    rcases List.mem_append.mp h with h | h
    · exact hF1 _ (ch_mem_rev hR₂ Aab h) hy1
    · simp only [List.mem_singleton] at h
      exact ch_disj hS hR₁ hR₁ Aab Aac n5 rbaM (by rw [h]; exact racM)
  have hQ : IsInducedPath G (rba :: rbc :: (R₂ b a ++ [rac])) := by
    refine ip_cons hL2 hbanL ?_
    intro x hx
    show G.Adj rba x ↔ some rbc = some x
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [iff_true]
      exact (ch_sh hS hR₁ hR₁ Aba Abc hac (List.mem_of_head? eba) rbcM).mpr ⟨eba, ebc⟩
    · have hxne : rbc ≠ x := fun h => hbcnL (by rw [h]; exact hx)
      simp only [Option.some.injEq, hxne, iff_false]
      rcases List.mem_append.mp hx with hx | hx
      · exact hno _ (ch_mem_rev hR₂ Aab hx)
      · simp only [List.mem_singleton] at hx
        subst hx
        rw [ch_sh hS hR₁ hR₁ Aab Aac hbc rbaM racM, eab]
        rintro ⟨h, -⟩; exact hne (Option.some_inj.mp h).symm
  have hlast : (rba :: rbc :: (R₂ b a ++ [rac])).getLast? = some rac := by
    rw [getLast_cc _ _ _ _ (by simp)]; rfl
  refine hole_mem G y _ hQ ?_ ?_ rba rac rfl hlast hy1 hy3 ?_
  · simp only [List.length_cons, List.length_append, List.length_singleton]; omega
  · intro h
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at h
    rcases h with h | h | h | h
    · exact hy a b Aab (by rw [h]; exact ch_S hR₁ Aab rbaM)
    · exact hy b c Abc (by rw [h]; exact ch_S hR₁ Abc rbcM)
    · exact hy b a Aba (ch_S hR₂ Aba h)
    · exact hy a c Aac (by rw [h]; exact ch_S hR₁ Aac racM)
  · intro x hx hA
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with h | h | h | h
    · exact Or.inl h
    · subst h; exact absurd hA hy2
    · exact absurd hA (hF1 _ (ch_mem_rev hR₂ Aab h))
    · exact Or.inr h
end holes
open SPGT.S58 in
theorem core {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnd : IsNondegenerateSS J G S N) (y : V) (hy : y ∉ ssVerts J S)
    (R₁ R₂ : W → W → List V) (hR₁ : IsChoiceOfRungs J G S N R₁)
    (hR₂ : IsChoiceOfRungs J G S N R₂)
    (hsat₁ : Saturates J (appS R₁) (appN J R₁) {x | G.Adj y x})
    (hsat₂ : ¬ Saturates J (appS R₂) (appN J R₂) {x | G.Adj y x})
    (hov : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') (hK4 : IsK4Graph J)
    (hadj : ∀ u v, J.Adj u v ↔ u ≠ v) (a b c d : W)
    (hall : ∀ w, w = a ∨ w = b ∨ w = c ∨ w = d)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (heq : ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R₁ u v = R₂ u v)
    (hn1 : ∀ h, (R₂ a b).head? = some h → ¬ G.Adj y h)
    (hn2 : ∀ h, (R₁ a d).head? = some h → ¬ G.Adj y h) :
    EnlargementAppearsNondeg J G := by
  classical
  have hba := hab.symm; have hca := hac.symm; have hda := had.symm
  have hcb := hbc.symm; have hdb := hbd.symm; have hdc := hcd.symm
  have Aab := (hadj a b).2 hab; have Aac := (hadj a c).2 hac; have Aad := (hadj a d).2 had
  have Aba := Aab.symm; have Aca := Aac.symm; have Ada := Aad.symm
  have Abc := (hadj b c).2 hbc; have Abd := (hadj b d).2 hbd; have Acd := (hadj c d).2 hcd
  have Acb := Abc.symm; have Adb := Abd.symm; have Adc := Acd.symm
  have hA₁ := choice_is_appearance G hG J hJ S N hS R₁ hR₁
  have hA₂ := choice_is_appearance G hG J hJ S N hS R₂ hR₂
  obtain ⟨col, hcol⟩ := hA₁.2.2.2.2
  have E : ∀ u v, J.Adj u v → (u ≠ a ∧ u ≠ b) ∨ (v ≠ a ∧ v ≠ b) → R₁ u v = R₂ u v := by
    intro u v h h'; apply heq u v h; rw [Ne, Sym2.eq_iff]; tauto
  have Eca := E c a Aca (Or.inl ⟨hca, hcb⟩)
  have Ecb := E c b Acb (Or.inl ⟨hca, hcb⟩)
  have Ecd := E c d Acd (Or.inl ⟨hca, hcb⟩)
  have Eda := E d a Ada (Or.inl ⟨hda, hdb⟩)
  have Edb := E d b Adb (Or.inl ⟨hda, hdb⟩)
  have Eac := E a c Aac (Or.inr ⟨hca, hcb⟩)
  have Ead := E a d Aad (Or.inr ⟨hda, hdb⟩)
  have Ebc := E b c Abc (Or.inr ⟨hca, hcb⟩)
  have Ebd := E b d Abd (Or.inr ⟨hda, hdb⟩)
  obtain ⟨rab, eab⟩ := ch_head_ex hR₁ Aab
  obtain ⟨rba, eba⟩ := ch_head_ex hR₁ Aba
  obtain ⟨sab, esab⟩ := ch_head_ex hR₂ Aab
  obtain ⟨rac, eac⟩ := ch_head_ex hR₁ Aac
  obtain ⟨rca, eca⟩ := ch_head_ex hR₁ Aca
  obtain ⟨rad, ead⟩ := ch_head_ex hR₁ Aad
  obtain ⟨rda, eda⟩ := ch_head_ex hR₁ Ada
  obtain ⟨rbc, ebc⟩ := ch_head_ex hR₁ Abc
  obtain ⟨rcb, ecb⟩ := ch_head_ex hR₁ Acb
  obtain ⟨rbd, ebd⟩ := ch_head_ex hR₁ Abd
  obtain ⟨rdb, edb⟩ := ch_head_ex hR₁ Adb
  obtain ⟨rcd, ecd⟩ := ch_head_ex hR₁ Acd
  obtain ⟨rdc, edc⟩ := ch_head_ex hR₁ Adc
  have nad : ¬ G.Adj y rad := hn2 _ ead
  have nsab : ¬ G.Adj y sab := hn1 _ esab
  have xac : G.Adj y rac := by
    by_contra h; exact hcd (sat_use hsat₁ Aac Aad eac ead h nad)
  let X : Set V := {x | G.Adj y x}
  have hsubA : ∀ z, z ∈ appVerts J R₂ → z ∈ ssVerts J S := by
    rintro z ⟨u, v, huv, hz⟩; exact ⟨u, v, huv, (hR₂ u v huv).1.2.1 z hz⟩
  have hyA : y ∉ appVerts J R₂ := fun h => hy (hsubA y h)
  have hyS : ∀ u v, J.Adj u v → y ∉ S u v := fun u v h h' => hy ⟨u, v, h, h'⟩
  let X' : Set V := X ∩ appVerts J R₂
  have hno : ∀ Q : List V, IsInducedPath G Q → (∀ z ∈ Q, z ∈ appVerts J R₂) → Even Q.length →
      4 ≤ Q.length → ∀ a b, Q.head? = some a → Q.getLast? = some b → a ∈ X' → b ∈ X' →
      ∃ z ∈ Q.tail.dropLast, z ∈ X' := by
    intro Q hQ hQA hev h4 a b ha hb haX hbX
    by_contra hcon
    push Not at hcon
    have hyQ : y ∉ Q := fun h => hyA (hQA y h)
    have h0 : Q[0]'(by omega) = a := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at ha
      exact Option.some.inj ha
    have hL : Q[Q.length - 1]'(by omega) = b := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at hb
      exact Option.some.inj hb
    have hhole := hole_of_path G y Q hQ (by omega) hyQ (by
      intro k hk
      constructor
      · intro hadj
        by_contra hk'
        push Not at hk'
        have hmem : Q[k] ∈ Q.tail.dropLast := by
          rw [List.mem_iff_getElem]
          refine ⟨k - 1, by simp; omega, ?_⟩
          simp only [List.getElem_dropLast, List.getElem_tail]
          congr 1; omega
        exact hcon _ hmem ⟨hadj, hQA _ (List.getElem_mem hk)⟩
      · rintro (rfl | h)
        · rw [h0]; exact haX.1
        · subst h; rw [hL]; exact hbX.1)
    have he := hG.1 _ hhole
    rw [List.length_cons, Nat.even_add_one] at he
    exact he hev
  have inX' : ∀ u v z, J.Adj u v → z ∈ R₂ u v → G.Adj y z → z ∈ X' :=
    fun u v z h hz hyz => ⟨hyz, u, v, h, hz⟩
  have fork : ∀ w v₁ v₂ v₃, w ≠ a → w ≠ b → J.Adj w v₁ → J.Adj w v₂ → J.Adj w v₃ →
      v₁ ≠ v₂ → v₁ ≠ v₃ → v₂ ≠ v₃ → ∃ p q kp kq, p ≠ q ∧ J.Adj w p ∧ J.Adj w q ∧
        (R₂ w p).head? = some kp ∧ (R₂ w q).head? = some kq ∧ kp ∈ X' ∧ kq ∈ X' := by
    intro w v₁ v₂ v₃ hwa hwb h1 h2 h3 h12 h13 h23
    have Ew : ∀ v, J.Adj w v → R₁ w v = R₂ w v := fun v hv => E w v hv (Or.inl ⟨hwa, hwb⟩)
    obtain ⟨k₁, hk1⟩ := ch_head_ex hR₂ h1
    obtain ⟨k₂, hk2⟩ := ch_head_ex hR₂ h2
    obtain ⟨k₃, hk3⟩ := ch_head_ex hR₂ h3
    have bad : ∀ v v' k k', J.Adj w v → J.Adj w v' → (R₂ w v).head? = some k →
        (R₂ w v').head? = some k' → ¬ G.Adj y k → ¬ G.Adj y k' → v = v' := by
      intro v v' k k' hv hv' e e' n n'
      exact sat_use hsat₁ hv hv' (by rw [Ew v hv]; exact e) (by rw [Ew v' hv']; exact e') n n'
    have m : ∀ v k, J.Adj w v → (R₂ w v).head? = some k → G.Adj y k → k ∈ X' :=
      fun v k hv e hk => inX' w v k hv (List.mem_of_head? e) hk
    by_cases g1 : G.Adj y k₁ <;> by_cases g2 : G.Adj y k₂ <;> by_cases g3 : G.Adj y k₃
    · exact ⟨v₁, v₂, k₁, k₂, h12, h1, h2, hk1, hk2, m _ _ h1 hk1 g1, m _ _ h2 hk2 g2⟩
    · exact ⟨v₁, v₂, k₁, k₂, h12, h1, h2, hk1, hk2, m _ _ h1 hk1 g1, m _ _ h2 hk2 g2⟩
    · exact ⟨v₁, v₃, k₁, k₃, h13, h1, h3, hk1, hk3, m _ _ h1 hk1 g1, m _ _ h3 hk3 g3⟩
    · exact absurd (bad v₂ v₃ k₂ k₃ h2 h3 hk2 hk3 g2 g3) h23
    · exact ⟨v₂, v₃, k₂, k₃, h23, h2, h3, hk2, hk3, m _ _ h2 hk2 g2, m _ _ h3 hk3 g3⟩
    · exact absurd (bad v₁ v₃ k₁ k₃ h1 h3 hk1 hk3 g1 g3) h13
    · exact absurd (bad v₁ v₂ k₁ k₂ h1 h2 hk1 hk2 g1 g2) h12
    · exact absurd (bad v₁ v₂ k₁ k₂ h1 h2 hk1 hk2 g1 g2) h12
  obtain ⟨pc, qc, kpc, kqc, hpqc, Apc, Aqc, epc, eqc, xpc, xqc⟩ :=
    fork c a b d hca hcb Aca Acb Acd hab had hbd
  obtain ⟨pd, qd, kpd, kqd, hpqd, Apd, Aqd, epd, eqd, xpd, xqd⟩ :=
    fork d a b c hda hdb Ada Adb Adc hab hac hbc
  have key : ∀ x y z : ZMod 2, x + y = 1 → y + z = 1 → z + x = 1 → False := by decide
  have key2 : ∀ x y z : ZMod 2, x + z = 1 → y + z = 1 → x + y = 0 := by decide
  have key2' : ∀ x y z : ZMod 2, x + z = 1 → y + z = 0 → x + y = 1 := by decide
  rcases SPGT.S58.lemma_5_7 G J hJ R₂ hA₂ X' (fun z hz => hz.2) hno with
    h1 | ⟨b₀, hb⟩ | ⟨b1, b2, hb12, hb⟩ | ⟨b1, b2, hb12, hb⟩ | ⟨b1, b2, hb12, hodd, hb⟩ |
    ⟨c1, c2, hc1, hc2, hnb, -, hXc⟩
  · exfalso
    apply hsat₂
    intro u v w huv huw hv hw
    exact h1 u v w huv huw (fun h => hv (h.trans Set.inter_subset_left))
      (fun h => hw (h.trans Set.inter_subset_left))
  · exfalso
    exact hcd ((fk2 hA₂ hb hpqc Apc Aqc epc eqc xpc xqc).trans
      (fk2 hA₂ hb hpqd Apd Aqd epd eqd xpd xqd).symm)
  · exfalso
    exact fk3 hA₂ hb12 hb hpqc Apc Aqc epc eqc xpc xqc
  · exfalso
    exact hcd ((fk4 hA₂ hb12 hb hpqc Apc Aqc epc eqc xpc xqc).trans
      (fk4 hA₂ hb12 hb hpqd Apd Aqd epd eqd xpd xqd).symm)
  · exfalso
    have ha1 : a ≠ b1 := by
      intro h
      rw [← h] at hb hb12
      by_cases hb2 : b2 = b
      · rw [hb2] at hb hb12
        exact nad (U2 hA₂ hb hb12 (Or.inl rfl) Aad (by rw [Ne, Sym2.eq_iff]; tauto)
          (by rw [← Ead]; exact ead)).1
      · have hb2' := Ne.symm hb2
        exact nsab (U2 hA₂ hb hb12 (Or.inl rfl) Aab (by rw [Ne, Sym2.eq_iff]; tauto) esab).1
    have ha2 : a ≠ b2 := by
      intro h
      rw [← h] at hb hb12
      by_cases hb1 : b1 = b
      · rw [hb1] at hb hb12
        exact nad (U2 hA₂ hb hb12 (Or.inr rfl) Aad (by rw [Ne, Sym2.eq_iff]; tauto)
          (by rw [← Ead]; exact ead)).1
      · have hb1' := Ne.symm hb1
        exact nsab (U2 hA₂ hb hb12 (Or.inr rfl) Aab (by rw [Ne, Sym2.eq_iff]; tauto) esab).1
    have racM2 : rac ∈ R₂ a c := by rw [← Eac]; exact List.mem_of_head? eac
    obtain ⟨w, t, hw, -, hh, hs⟩ := U1 hA₂ hb hb12 Aac racM2 (inX' a c rac Aac racM2 xac)
      (by rw [Ne, Sym2.eq_iff]; tauto)
    have hwc : w = c ∧ t = a := by
      rcases Sym2.eq_iff.mp hs with ⟨h1, -⟩ | ⟨h1, h2⟩
      · exfalso; rcases hw with h | h
        · exact ha1 (h1.trans h)
        · exact ha2 (h1.trans h)
      · exact ⟨h2.symm, h1.symm⟩
    obtain ⟨hw1, ht1⟩ := hwc
    subst hw1; subst ht1
    have eca2 : (R₁ w t).head? = some rac := by rw [Eca]; exact hh
    have lac : (R₁ t w).length = 1 := ch_single hR₁ Aac eac eca2
    obtain ⟨e, hce, hea, hodd', hb'⟩ : ∃ e, J.Adj w e ∧ e ≠ t ∧ Odd (R₂ w e).length ∧
        X' \ appS R₂ w e = (appN J R₂ w ∪ appN J R₂ e) \ appS R₂ w e := by
      rcases hw with h | h
      · rw [h]; exact ⟨b2, hb12, ha2.symm, hodd, hb⟩
      · rw [h]; refine ⟨b1, hb12.symm, ha1.symm, ?_, hb_swap hA₂ hb12 hb⟩
        rw [ch_len_rev hR₂ hb12]; exact hodd
    have hec : e ≠ w := hce.ne.symm
    have cac : col t + col w = 1 := by rw [hcol t w Aac, lac]; simp
    rcases hall e with h | h | h | h
    · exact hea h
    · 
      subst h
      have nda : ¬ G.Adj y rda := by
        intro hx
        have hz : rda ∈ R₂ d t := by rw [← Eda]; exact List.mem_of_head? eda
        obtain ⟨w', t', hw', -, -, hs'⟩ := U1 hA₂ hb' hce Ada hz (inX' d t rda Ada hz hx)
          (by rw [Ne, Sym2.eq_iff]; tauto)
        rcases Sym2.eq_iff.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with h3 | h3 <;>
          (try rw [h3] at h1) <;> (try rw [h3] at h2)
        · exact hdc h1
        · exact hdb h1
        · exact hac h2
        · exact hab h2
      have xdb : G.Adj y rdb := by
        by_contra h; exact hab (sat_use hsat₁ Ada Adb eda edb nda h)
      have xdc : G.Adj y rdc := by
        by_contra h; exact hac (sat_use hsat₁ Ada Adc eda edc nda h)
      have lbd : (R₁ e d).length = 1 := by
        have hz : rdb ∈ R₂ d e := by rw [← Edb]; exact List.mem_of_head? edb
        obtain ⟨w', t', hw', -, hh', hs'⟩ := U1 hA₂ hb' hce Adb hz (inX' d e rdb Adb hz xdb)
          (by rw [Ne, Sym2.eq_iff]; tauto)
        rcases Sym2.eq_iff.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with h3 | h3 <;>
          (try rw [h3] at h1) <;> (try rw [h3] at h2) <;> (try rw [h3] at hh')
        · exact absurd h1 hdc
        · exact absurd h1 hdb
        · exact absurd h2 hbc
        · rw [← h1] at hh'
          exact ch_single hR₁ Abd (by rw [Ebd]; exact hh') edb
      have lcd : (R₁ w d).length = 1 := by
        have hz : rdc ∈ R₂ d w := by rw [← E d w Adc (Or.inl ⟨hda, hdb⟩)]; exact List.mem_of_head? edc
        obtain ⟨w', t', hw', -, hh', hs'⟩ := U1 hA₂ hb' hce Adc hz (inX' d w rdc Adc hz xdc)
          (by rw [Ne, Sym2.eq_iff]; tauto)
        rcases Sym2.eq_iff.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with h3 | h3 <;>
          (try rw [h3] at h1) <;> (try rw [h3] at h2) <;> (try rw [h3] at hh')
        · exact absurd h1 hdc
        · exact absurd h1 hdb
        · rw [← h1] at hh'
          exact ch_single hR₁ Acd (by rw [Ecd]; exact hh') edc
        · exact absurd h2 hcb
      have c1 : col e + col d = 1 := by rw [hcol e d Abd, lbd]; simp
      have c2 : col d + col w = 1 := by rw [add_comm, hcol w d Acd, lcd]; simp
      have c3 : col w + col e = 1 := by
        rw [hcol w e Acb, Ecb]; exact ZMod.natCast_eq_one_iff_odd.mpr hodd'
      exact key _ _ _ c1 c2 c3
    · exact hec h
    · 
      subst h
      have hne_cd : ∀ u v, s(u, v) = s(w, e) → (u = w ∨ u = e) := by
        intro u v h; rcases Sym2.eq_iff.mp h with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact Or.inl h1
        · exact Or.inr h1
      have F1 : ∀ z ∈ R₂ t b, ¬ G.Adj y z := by
        intro z hz hx
        obtain ⟨w', t', hw', -, -, hs'⟩ := U1 hA₂ hb' hce Aab hz (inX' t b z Aab hz hx)
          (by rw [Ne, Sym2.eq_iff]; tauto)
        rcases Sym2.eq_iff.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with h3 | h3 <;>
          (try rw [h3] at h1) <;> (try rw [h3] at h2)
        · exact hac h1
        · exact had h1
        · exact hbc h2
        · exact hbd h2
      have xca : G.Adj y rca := (U2 hA₂ hb' hce (Or.inl rfl) Aca
        (by rw [Ne, Sym2.eq_iff]; tauto) (by rw [← Eca]; exact eca)).1
      have xcb : G.Adj y rcb := (U2 hA₂ hb' hce (Or.inl rfl) Acb
        (by rw [Ne, Sym2.eq_iff]; tauto) (by rw [← Ecb]; exact ecb)).1
      have xda : G.Adj y rda := (U2 hA₂ hb' hce (Or.inr rfl) Ada
        (by rw [Ne, Sym2.eq_iff]; tauto) (by rw [← Eda]; exact eda)).1
      have xdb : G.Adj y rdb := (U2 hA₂ hb' hce (Or.inr rfl) Adb
        (by rw [Ne, Sym2.eq_iff]; tauto) (by rw [← Edb]; exact edb)).1
      have sbc : G.Adj y rbc → (R₁ b w).length = 1 := by
        intro hx
        have hz : rbc ∈ R₂ b w := by rw [← Ebc]; exact List.mem_of_head? ebc
        obtain ⟨w', t', hw', -, hh', hs'⟩ := U1 hA₂ hb' hce Abc hz (inX' b w rbc Abc hz hx)
          (by rw [Ne, Sym2.eq_iff]; tauto)
        rcases Sym2.eq_iff.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with h3 | h3 <;>
          (try rw [h3] at h1) <;> (try rw [h3] at h2) <;> (try rw [h3] at hh')
        · exact absurd h1 hbc
        · exact absurd h1 hbd
        · rw [← h1] at hh'
          exact ch_single hR₁ Abc ebc (by rw [Ecb]; exact hh')
        · exact absurd h2 hcd
      have sbd : G.Adj y rbd → (R₁ b e).length = 1 := by
        intro hx
        have hz : rbd ∈ R₂ b e := by rw [← Ebd]; exact List.mem_of_head? ebd
        obtain ⟨w', t', hw', -, hh', hs'⟩ := U1 hA₂ hb' hce Abd hz (inX' b e rbd Abd hz hx)
          (by rw [Ne, Sym2.eq_iff]; tauto)
        rcases Sym2.eq_iff.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with h3 | h3 <;>
          (try rw [h3] at h1) <;> (try rw [h3] at h2) <;> (try rw [h3] at hh')
        · exact absurd h1 hbc
        · exact absurd h1 hbd
        · exact absurd h2 hdc
        · rw [← h1] at hh'
          exact ch_single hR₁ Abd ebd (by rw [Edb]; exact hh')
      have sad : ∀ z ∈ R₁ t e, G.Adj y z → z = rda := by
        intro z hz hx
        have hz2 : z ∈ R₂ t e := by rw [← Ead]; exact hz
        obtain ⟨w', t', hw', -, hh', hs'⟩ := U1 hA₂ hb' hce Aad hz2 (inX' t e z Aad hz2 hx)
          (by rw [Ne, Sym2.eq_iff]; tauto)
        rcases Sym2.eq_iff.mp hs' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases hw' with h3 | h3 <;>
          (try rw [h3] at h1) <;> (try rw [h3] at h2) <;> (try rw [h3] at hh')
        · exact absurd h1 hac
        · exact absurd h1 had
        · exact absurd h2 hdc
        · rw [← h1, ← Eda, eda] at hh'
          exact (Option.some_inj.mp hh').symm
      have ccd : col w + col e = 1 := by
        rw [hcol w e Acd, Ecd]; exact ZMod.natCast_eq_one_iff_odd.mpr hodd'
      have ead' : Even (R₁ t e).length := ZMod.natCast_eq_zero_iff_even.mp
        (by rw [← hcol t e Aad]; exact key2 _ _ _ cac (by rw [add_comm]; exact ccd))
      have hnot : ¬ (G.Adj y rbc ∧ G.Adj y rbd) := by
        rintro ⟨h1, h2⟩
        have cbc : col b + col w = 1 := by rw [hcol b w Abc, sbc h1]; simp
        have cbd : col b + col e = 1 := by rw [hcol b e Abd, sbd h2]; simp
        exact key _ _ _ cbc ccd (by rw [add_comm]; exact cbd)
      have h81 := lemma_8_1 G hG J hJ S N hS t b Aab (R₁ t b) (R₂ t b) (hR₁ t b Aab).1
        (hR₂ t b Aab).1
      by_cases hbcX : G.Adj y rbc
      · 
        have nbd : ¬ G.Adj y rbd := fun h => hnot ⟨hbcX, h⟩
        have xba : G.Adj y rba := by
          by_contra h; exact had (sat_use hsat₁ Aba Abd eba ebd h nbd)
        have cbc : col b + col w = 1 := by rw [hcol b w Abc, sbc hbcX]; simp
        have eab' : Even (R₁ t b).length := ZMod.natCast_eq_zero_iff_even.mp
          (by rw [← hcol t b Aab]; exact key2 _ _ _ cac cbc)
        have ebd' : Even (R₁ b e).length := ZMod.natCast_eq_zero_iff_even.mp
          (by rw [← hcol b e Abd]; exact key2 _ _ _ cbc (by rw [add_comm]; exact ccd))
        have hne : rba ≠ rab := by
          intro h; rw [h] at eba
          have := ch_single hR₁ Aab eab eba
          rw [this] at eab'; exact absurd eab' (by decide)
        by_cases hz : ∃ z ∈ R₂ t b, G.Adj rba z
        · exact link hG hS R₁ R₂ hR₁ hR₂ t b w e Aab Aac Aad hbc hbd hcd y rab rba sab rac rad
            rda eab eba esab eac ead eda hne xba xac xda nad F1 hz
        · push Not at hz
          have hh := holeA hS R₁ R₂ hR₁ hR₂ t b e Aab Abd Aad y hyS rab rba rbd rda eab eba ebd
            eda hne (by intro h; rw [h] at ebd'; exact absurd ebd' (by decide)) hz F1 xba nbd
            sad xda
          have he := hG.1 _ hh
          simp only [List.length_cons, List.length_append, ch_len_rev hR₂ Aab] at he
          rw [Nat.even_iff] at he eab' ead'
          omega
      · 
        have xba : G.Adj y rba := by
          by_contra h; exact hac (sat_use hsat₁ Aba Abc eba ebc h hbcX)
        have xbd : G.Adj y rbd := by
          by_contra h; exact hcd (sat_use hsat₁ Abc Abd ebc ebd hbcX h)
        have lbd := sbd xbd
        have cbd : col b + col e = 1 := by rw [hcol b e Abd, lbd]; simp
        have cbc0 : col b + col w = 0 := key2 _ _ _ cbd ccd
        have lbc : (R₁ b w).length ≠ 1 := by
          intro h; rw [hcol b w Abc, h] at cbc0; revert cbc0; decide
        have cab : col t + col b = 1 := key2' _ _ _ cac cbc0
        have oab : Odd (R₁ t b).length := ZMod.natCast_eq_one_iff_odd.mp
          (by rw [← hcol t b Aab]; exact cab)
        have ocd : Odd (R₁ w e).length := by rw [Ecd]; exact hodd'
        by_cases h3 : 3 ≤ (R₁ w e).length
        · apply hov
          refine ⟨R₁, hA₁, w, e, Acd, ocd, h3, y, ?_, ?_⟩
          · calc {x | x ∈ appN J R₁ w ∧ ¬ G.Adj y x}.ncard ≤ ({rcd} : Set V).ncard := by
                  apply Set.ncard_le_ncard _ (Set.finite_singleton _)
                  rintro x ⟨⟨t', ht, hh'⟩, hx⟩
                  rcases hall t' with h | h | h | h <;> rw [h] at ht hh'
                  · rw [eca] at hh'; cases hh'; exact absurd xca hx
                  · rw [ecb] at hh'; cases hh'; exact absurd xcb hx
                  · exact absurd rfl ht.ne
                  · rw [ecd] at hh'; cases hh'; rfl
              _ = 1 := Set.ncard_singleton _
          · calc {x | x ∈ appN J R₁ e ∧ ¬ G.Adj y x}.ncard ≤ ({rdc} : Set V).ncard := by
                  apply Set.ncard_le_ncard _ (Set.finite_singleton _)
                  rintro x ⟨⟨t', ht, hh'⟩, hx⟩
                  rcases hall t' with h | h | h | h <;> rw [h] at ht hh'
                  · rw [eda] at hh'; cases hh'; exact absurd xda hx
                  · rw [edb] at hh'; cases hh'; exact absurd xdb hx
                  · rw [edc] at hh'; cases hh'; rfl
                  · exact absurd rfl ht.ne
              _ = 1 := Set.ncard_singleton _
        · have lcd : (R₁ w e).length = 1 := by obtain ⟨k, hk⟩ := ocd; omega
          by_cases hne : rba = rab
          · apply (crst_8_3 G hG J hJ S N hS hnd hov R₁ hR₁).2
            left
            refine ⟨hK4, t, b, e, w, hab, had, hac, hbd, hbc, hdc, ?_, lbd, ?_, ?_⟩
            · rw [hne] at eba; exact ch_single hR₁ Aab eab eba
            · rw [ch_len_rev hR₁ Acd]; exact lcd
            · rw [ch_len_rev hR₁ Aac]; exact lac
          · by_cases hz : ∃ z ∈ R₂ t b, G.Adj rba z
            · exact link hG hS R₁ R₂ hR₁ hR₂ t b w e Aab Aac Aad hbc hbd hcd y rab rba sab rac
                rad rda eab eba esab eac ead eda hne xba xac xda nad F1 hz
            · push Not at hz
              have hh := holeB hS R₁ R₂ hR₁ hR₂ t b w Aab Abc Aac y hyS rab rba rbc rac eab eba
                ebc eac eca2 hne lbc hz F1 xba hbcX xac
              have he := hG.1 _ hh
              simp only [List.length_cons, List.length_append, List.length_nil,
                ch_len_rev hR₂ Aab] at he
              rw [Nat.even_iff] at he
              rw [Nat.odd_iff] at oab
              omega
  · exact outcome1_enlargement G hG J hJ R₂ hA₂
      (fun _ => (crst_8_3 G hG J hJ S N hS hnd hov R₂ hR₂).2) [y] (ip_single G y)
      (by simpa using hyA) y y rfl rfl c1 c2 hc1 hc2 hnb
      (fun x hx => (show x ∈ X' by rw [hXc]; exact Or.inl hx).1)
      (fun x hx => (show x ∈ X' by rw [hXc]; exact Or.inr hx).1)
      (by
        intro z hz x hx hadj
        simp only [List.mem_singleton] at hz
        subst hz
        have : x ∈ X' := ⟨hadj, hx⟩
        rw [hXc] at this
        rcases this with h | h
        · exact Or.inl ⟨rfl, h⟩
        · exact Or.inr ⟨rfl, h⟩)
theorem core' {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W) (hJ : IsThreeConn J)
    (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnd : IsNondegenerateSS J G S N) (y : V) (hy : y ∉ ssVerts J S)
    (R₁ R₂ : W → W → List V) (hR₁ : IsChoiceOfRungs J G S N R₁)
    (hR₂ : IsChoiceOfRungs J G S N R₂)
    (hsat₁ : Saturates J (appS R₁) (appN J R₁) {x | G.Adj y x})
    (hsat₂ : ¬ Saturates J (appS R₂) (appN J R₂) {x | G.Adj y x})
    (hov : ¬ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') (hK4 : IsK4Graph J)
    (hadj : ∀ u v, J.Adj u v ↔ u ≠ v) (hcard : Fintype.card W = 4) (a b : W)
    (hab : a ≠ b) (hd : ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R₁ u v = R₂ u v)
    (v w : W) (huv : J.Adj a v) (huw : J.Adj a w) (hvw : v ≠ w) (kv kw : V)
    (ekv : (R₂ a v).head? = some kv) (ekw : (R₂ a w).head? = some kw)
    (nkv : ¬ G.Adj y kv) (nkw : ¬ G.Adj y kw) : EnlargementAppearsNondeg J G := by
  classical
  have main : ∀ d, a ≠ d → b ≠ d → (∀ h, (R₂ a b).head? = some h → ¬ G.Adj y h) →
      (∀ h, (R₁ a d).head? = some h → ¬ G.Adj y h) → EnlargementAppearsNondeg J G := by
    intro d had hbd hn1 hn2
    obtain ⟨c, hc⟩ : ∃ c, c ∉ ({a, b, d} : Finset W) := by
      by_contra h
      push Not at h
      have h1 := Finset.card_le_card (show (Finset.univ : Finset W) ⊆ {a, b, d} from
        fun x _ => h x)
      have h2 : ({a, b, d} : Finset W).card ≤ 3 := Finset.card_le_three
      rw [Finset.card_univ, hcard] at h1
      omega
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
    obtain ⟨hca, hcb, hcd⟩ := hc
    have hall : ∀ w, w = a ∨ w = b ∨ w = c ∨ w = d := by
      have hT : ({a, b, c, d} : Finset W) = Finset.univ := by
        apply Finset.eq_univ_of_card
        rw [hcard]
        have n1 := Ne.symm hca; have n2 := Ne.symm hcb
        simp [hab, had, hbd, n1, n2, hcd]
      intro w
      have := Finset.mem_univ w
      rw [← hT] at this
      simpa using this
    exact core G hG J hJ S N hS hnd y hy R₁ R₂ hR₁ hR₂ hsat₁ hsat₂ hov hK4 hadj a b c d hall
      hab (Ne.symm hca) had (Ne.symm hcb) hbd hcd hd hn1 hn2
  have nb : v = b ∨ w = b := by
    by_contra h
    push Not at h
    have hab' := hab
    have E1 : R₁ a v = R₂ a v := hd a v huv (by rw [Ne, Sym2.eq_iff]; tauto)
    have E2 : R₁ a w = R₂ a w := hd a w huw (by rw [Ne, Sym2.eq_iff]; tauto)
    exact hvw (sat_use hsat₁ huv huw (by rw [E1]; exact ekv) (by rw [E2]; exact ekw) nkv nkw)
  rcases nb with h | h
  · subst v
    have hwb : w ≠ b := Ne.symm hvw
    have E2 : R₁ a w = R₂ a w := hd a w huw (by rw [Ne, Sym2.eq_iff]; tauto)
    refine main w huw.ne hvw ?_ ?_
    · intro h e; rw [ekv] at e; cases e; exact nkv
    · intro h e; rw [E2, ekw] at e; cases e; exact nkw
  · subst w
    have hvb : v ≠ b := hvw
    have E1 : R₁ a v = R₂ a v := hd a v huv (by rw [Ne, Sym2.eq_iff]; tauto)
    refine main v huv.ne (Ne.symm hvw) ?_ ?_
    · intro h e; rw [ekw] at e; cases e; exact nkw
    · intro h e; rw [E1, ekv] at e; cases e; exact nkv
end S58nK
open S58nK SPGT.S58
theorem solution {W V : Type*} [Fintype W] [DecidableEq W] [Fintype V] [DecidableEq V] (G : SimpleGraph V) (hG : IsBerge G) (J : SimpleGraph W)
    (hJ : IsThreeConn J) (S : W → W → Set V) (N : W → Set V) (hS : IsStripSystem J G S N)
    (hnd : IsK4Graph J → IsNondegenerateSS J G S N) (y : V) (hy : y ∉ ssVerts J S)
    (R₁ R₂ : W → W → List V) (hR₁ : IsChoiceOfRungs J G S N R₁) (hR₂ : IsChoiceOfRungs J G S N R₂)
    (hsat₁ : Saturates J (appS R₁) (appN J R₁) {x | G.Adj y x})
    (hsat₂ : ¬ Saturates J (appS R₂) (appN J R₂) {x | G.Adj y x})
    (hdiff : ∃ a b, J.Adj a b ∧ ∀ u v, J.Adj u v → s(u, v) ≠ s(a, b) → R₁ u v = R₂ u v)
    (hK4 : IsK4Graph J) :
    EnlargementAppearsNondeg J G ∨ (IsK4Graph J ∧ ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R') := by
  classical
  by_cases hov : ∃ R', IsAppearance J G R' ∧ IsOvershadowed J G R'
  · exact Or.inr ⟨hK4, hov⟩
  left
  obtain ⟨e⟩ := hK4
  have hadj : ∀ u v, J.Adj u v ↔ u ≠ v := fun u v => by
    rw [← e.map_adj_iff, SimpleGraph.top_adj, ne_eq, e.injective.eq_iff]
  have hcard : Fintype.card W = 4 := by rw [Fintype.card_congr e.toEquiv, Fintype.card_fin]
  have hK4 : IsK4Graph J := ⟨e⟩
  have hA₂ := choice_is_appearance G hG J hJ S N hS R₂ hR₂
  obtain ⟨a, b, hAab, hd⟩ := hdiff
  have hsat₂' := hsat₂
  simp only [Saturates, not_forall] at hsat₂'
  obtain ⟨u, v, w, huv, huw, hv, hw, hvw⟩ := hsat₂'
  obtain ⟨kv, ekv⟩ := ch_head_ex hR₂ huv
  obtain ⟨kw, ekw⟩ := ch_head_ex hR₂ huw
  have nkv : ¬ G.Adj y kv := notsub hA₂ huv hv ekv
  have nkw : ¬ G.Adj y kw := notsub hA₂ huw hw ekw
  have hu : u = a ∨ u = b := by
    by_contra h
    push Not at h
    have E1 : R₁ u v = R₂ u v := hd u v huv (by rw [Ne, Sym2.eq_iff]; tauto)
    have E2 : R₁ u w = R₂ u w := hd u w huw (by rw [Ne, Sym2.eq_iff]; tauto)
    exact hvw (sat_use hsat₁ huv huw (by rw [E1]; exact ekv) (by rw [E2]; exact ekw) nkv nkw)
  rcases hu with h | h
  · subst u
    exact core' G hG J hJ S N hS (hnd hK4) y hy R₁ R₂ hR₁ hR₂ hsat₁ hsat₂ hov hK4 hadj hcard
      a b hAab.ne hd v w huv huw hvw kv kw ekv ekw nkv nkw
  · subst u
    exact core' G hG J hJ S N hS (hnd hK4) y hy R₁ R₂ hR₁ hR₂ hsat₁ hsat₂ hov hK4 hadj hcard
      b a hAab.ne.symm (fun u' v' h' hn => hd u' v' h' (fun he => hn (he.trans Sym2.eq_swap)))
      v w huv huw hvw kv kw ekv ekw nkv nkw
