-- Prove2me | solution 1 for WeightedThreeSetPacking.Main.nonfinal_decomposition
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T19:01:40.299981+00:00
-- url     : https://prove2.me/submissions/e94f0375-72ec-44c0-a6d0-7913cc3219ba

import Definitions.hex_8b.hex_28.Def_WeightedThreeSetPacking_Main_NonfinalGroup

open scoped BigOperators
open Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NDGen
open Relation
variable {V : Type} [DecidableEq V]

def lk (R : V → V → Prop) (S : Finset V) (u v : V) : Prop := u ∈ S ∧ v ∈ S ∧ R u v

def Conn (R : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ReflTransGen (lk R S) u v

noncomputable def comp (R : V → V → Prop) (S : Finset V) (y : V) : Finset V :=
  S.filter (fun z => ReflTransGen (lk R S) y z)

def Closed (at' : V → Finset V) (S : Finset V) : Prop := ∀ v ∈ S, at' v ⊆ S

variable {R : V → V → Prop}

theorem rtg_mono {S T : Finset V} (h : S ⊆ T) {u v : V}
    (hr : ReflTransGen (lk R S) u v) : ReflTransGen (lk R T) u v := by
  induction hr with
  | refl => exact ReflTransGen.refl
  | tail _ hl ih => exact ih.tail ⟨h hl.1, h hl.2.1, hl.2.2⟩

theorem rtg_symm (hR : ∀ u v, R u v → R v u) {S : Finset V} {u v : V}
    (h : ReflTransGen (lk R S) u v) : ReflTransGen (lk R S) v u := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hbc ih => exact ReflTransGen.head ⟨hbc.2.1, hbc.1, hR _ _ hbc.2.2⟩ ih

theorem mem_comp {S : Finset V} {y z : V} :
    z ∈ comp R S y ↔ z ∈ S ∧ ReflTransGen (lk R S) y z := by
  simp [comp]

theorem comp_sub (S : Finset V) (y : V) : comp R S y ⊆ S := fun _ h => (mem_comp.1 h).1

theorem comp_closed {S : Finset V} {y a b : V} (ha : a ∈ comp R S y) (hl : lk R S a b) :
    b ∈ comp R S y :=
  mem_comp.2 ⟨hl.2.1, (mem_comp.1 ha).2.tail hl⟩

theorem comp_conn {S : Finset V} {y : V} (hR : ∀ u v, R u v → R v u) (hy : y ∈ S) :
    Conn R (comp R S y) := by
  have key : ∀ z, ReflTransGen (lk R S) y z → ReflTransGen (lk R (comp R S y)) y z := by
    intro z hz
    induction hz with
    | refl => exact ReflTransGen.refl
    | @tail c b hyc hcb ih =>
      have hc : c ∈ comp R S y := mem_comp.2 ⟨hcb.1, hyc⟩
      exact ih.tail ⟨hc, comp_closed hc hcb, hcb.2.2⟩
  intro u hu v hv
  exact (rtg_symm hR (key u (mem_comp.1 hu).2)).trans (key v (mem_comp.1 hv).2)

theorem exit_edge {C Q : Finset V} {a b : V} (h : ReflTransGen (lk R C) a b) (ha : a ∈ Q)
    (hb : b ∉ Q) : ∃ y w, y ∈ Q ∧ w ∉ Q ∧ lk R C y w := by
  induction h with
  | refl => exact absurd ha hb
  | @tail c d _ hcd ih =>
    by_cases hc : c ∈ Q
    · exact ⟨c, d, hc, hb, hcd⟩
    · exact ih hc

theorem first_hit {Q X : Finset V} {u z : V} (h : ReflTransGen (lk R Q) u z) (hu : u ∈ X) :
    z ∈ X ∨ ∃ x ∈ X, ∃ y, lk R Q x y ∧ y ∉ X ∧ ReflTransGen (lk R (Q \ X)) y z := by
  induction h with
  | refl => exact Or.inl hu
  | @tail c b _ hcb ih =>
    by_cases hb : b ∈ X
    · exact Or.inl hb
    · right
      rcases ih with hc | ⟨x, hx, y, hxy, hy, hyc⟩
      · exact ⟨c, hc, b, hcb, hb, ReflTransGen.refl⟩
      · refine ⟨x, hx, y, hxy, hy, hyc.tail ⟨?_, ?_, hcb.2.2⟩⟩
        · -- c ∉ X
          have : c ∈ Q \ X := by
            rcases ReflTransGen.cases_tail hyc with h | ⟨d, _, hdc⟩
            · subst h; exact Finset.mem_sdiff.2 ⟨hxy.2.1, hy⟩
            · exact hdc.2.1
          exact this
        · exact Finset.mem_sdiff.2 ⟨hcb.2.1, hb⟩

theorem avoid (hR : ∀ u v, R u v → R v u) {S : Finset V} {y z t : V}
    (h : ReflTransGen (lk R S) z t) (hz : z ∉ comp R S y) :
    t ∉ comp R S y ∧ ReflTransGen (lk R (S \ comp R S y)) z t := by
  induction h with
  | refl => exact ⟨hz, ReflTransGen.refl⟩
  | @tail c b _ hcb ih =>
    have hb : b ∉ comp R S y := fun hb =>
      ih.1 (comp_closed hb ⟨hcb.2.1, hcb.1, hR _ _ hcb.2.2⟩)
    exact ⟨hb, ih.2.tail ⟨Finset.mem_sdiff.2 ⟨hcb.1, ih.1⟩, Finset.mem_sdiff.2 ⟨hcb.2.1, hb⟩,
      hcb.2.2⟩⟩

section Atoms
variable (at' : V → Finset V) (hself : ∀ v, v ∈ at' v)
  (heq : ∀ u v, u ∈ at' v → at' u = at' v) (hconn : ∀ v, Conn R (at' v))
include hself heq

theorem atom_disj {u v z : V} (hu : z ∈ at' u) (hv : z ∈ at' v) : at' u = at' v :=
  (heq z u hu).symm.trans (heq z v hv)

theorem closed_sdiff {C Q : Finset V} (hC : Closed at' C) (hQ : Closed at' Q) :
    Closed at' (C \ Q) := by
  intro v hv z hz
  rw [Finset.mem_sdiff] at hv ⊢
  refine ⟨hC v hv.1 hz, fun hzQ => hv.2 ?_⟩
  have := hQ z hzQ
  rw [heq z v hz] at this
  exact this (hself v)

end Atoms

theorem split (hR : ∀ u v, R u v → R v u) (at' : V → Finset V) (hself : ∀ v, v ∈ at' v)
    (heq : ∀ u v, u ∈ at' v → at' u = at' v) (hconn : ∀ v, Conn R (at' v))
    (m : ℕ) (hcard : ∀ v, (at' v).card ≤ m) (nb : V → Finset V)
    (hnb : ∀ u v, R u v → v ∈ nb u) (Δ : ℕ) (hnbc : ∀ u, (nb u).card ≤ Δ) (k : ℕ) (hk : 1 ≤ k)
    (C : Finset V) (hC : Conn R C) (hCc : Closed at' C) (hkC : k ≤ C.card) :
    ∃ Q ⊆ C, Conn R Q ∧ Closed at' Q ∧ k ≤ Q.card ∧ Q.card ≤ m + m * Δ * k ∧
      Conn R (C \ Q) := by
  set F := C.powerset.filter (fun Q => Conn R Q ∧ Closed at' Q ∧ k ≤ Q.card ∧ Conn R (C \ Q))
    with hF
  have hCF : C ∈ F := by
    rw [hF, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨le_refl _, hC, hCc, hkC, ?_⟩
    intro u hu; simp at hu
  obtain ⟨Q, hQF, hmin⟩ := Finset.exists_min_image F Finset.card ⟨C, hCF⟩
  rw [hF, Finset.mem_filter, Finset.mem_powerset] at hQF
  obtain ⟨hQC, hQconn, hQcl, hkQ, hCQconn⟩ := hQF
  refine ⟨Q, hQC, hQconn, hQcl, hkQ, ?_, hCQconn⟩
  have hQne : Q.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨q0, hq0⟩ := hQne
  -- choose u ∈ Q adjacent to C \ Q if the latter is nonempty
  obtain ⟨u, huQ, hu⟩ : ∃ u ∈ Q, (C \ Q).Nonempty → ∃ w ∈ C \ Q, R u w := by
    by_cases hE : (C \ Q).Nonempty
    · obtain ⟨w0, hw0⟩ := hE
      have hp := hC q0 (hQC hq0) w0 (Finset.mem_sdiff.1 hw0).1
      obtain ⟨y, w, hy, hw, hl⟩ := exit_edge hp hq0 (Finset.mem_sdiff.1 hw0).2
      exact ⟨y, hy, fun _ => ⟨w, Finset.mem_sdiff.2 ⟨hl.2.1, hw⟩, hl.2.2⟩⟩
    · exact ⟨q0, hq0, fun h => absurd h hE⟩
  set X := at' u with hX
  have hXQ : X ⊆ Q := hQcl u huQ
  have huX : u ∈ X := hself u
  -- small components
  have hsmall : ∀ y ∈ Q \ X, (comp R (Q \ X) y).card < k := by
    intro y hy
    by_contra hge
    push Not at hge
    set Y := comp R (Q \ X) y with hY
    have hYsub : Y ⊆ Q \ X := comp_sub _ _
    have hYQ : Y ⊆ Q := hYsub.trans Finset.sdiff_subset
    have hYF : Y ∈ F := by
      rw [hF, Finset.mem_filter, Finset.mem_powerset]
      refine ⟨hYQ.trans hQC, comp_conn hR hy, ?_, hge, ?_⟩
      · -- closed
        intro v hv z hz
        have hvQX := hYsub hv
        rw [Finset.mem_sdiff] at hvQX
        have hzQ : z ∈ Q := hQcl v hvQX.1 hz
        have hzX : z ∉ X := by
          intro hzX
          have := atom_disj at' hself heq hz hzX
          exact hvQX.2 (by show v ∈ at' u; rw [← this]; exact hself v)
        have hvz : ReflTransGen (lk R (Q \ X)) v z := by
          refine rtg_mono ?_ (hconn v v (hself v) z hz)
          intro t ht
          refine Finset.mem_sdiff.2 ⟨hQcl v hvQX.1 ht, fun htX => hvQX.2 ?_⟩
          have := atom_disj at' hself heq ht htX
          show v ∈ at' u; rw [← this]; exact hself v
        exact mem_comp.2 ⟨Finset.mem_sdiff.2 ⟨hzQ, hzX⟩, (mem_comp.1 hv).2.trans hvz⟩
      · -- C \ Y connected
        have hXCY : X ⊆ C \ Y := by
          intro t ht
          exact Finset.mem_sdiff.2 ⟨hQC (hXQ ht), fun htY => (Finset.mem_sdiff.1 (hYsub htY)).2 ht⟩
        have hreach : ∀ z ∈ C \ Y, ReflTransGen (lk R (C \ Y)) z u := by
          intro z hz
          by_cases hzX : z ∈ X
          · exact rtg_mono hXCY (hconn u z hzX u huX)
          by_cases hzQ : z ∈ Q
          · have hp := hQconn u huQ z hzQ
            rcases first_hit hp huX with h | ⟨x, hx, y', hxy, hy'X, hy'z⟩
            · exact absurd h hzX
            · have hzy := rtg_symm hR hy'z
              have hzY : z ∉ Y := (Finset.mem_sdiff.1 hz).2
              obtain ⟨hy'Y, hpath⟩ := avoid hR hzy hzY
              have h1 : ReflTransGen (lk R (C \ Y)) z y' := by
                refine rtg_mono ?_ hpath
                intro t ht
                rw [Finset.mem_sdiff] at ht ⊢
                exact ⟨hQC (Finset.mem_sdiff.1 ht.1).1, ht.2⟩
              have hy'CY : y' ∈ C \ Y := Finset.mem_sdiff.2 ⟨hQC hxy.2.1, hy'Y⟩
              exact (h1.tail ⟨hy'CY, hXCY hx, hR _ _ hxy.2.2⟩).trans
                (rtg_mono hXCY (hconn u x hx u huX))
          · have hzCQ : z ∈ C \ Q := Finset.mem_sdiff.2 ⟨(Finset.mem_sdiff.1 hz).1, hzQ⟩
            obtain ⟨w, hw, huw⟩ := hu ⟨z, hzCQ⟩
            have hsub : C \ Q ⊆ C \ Y := Finset.sdiff_subset_sdiff (le_refl _) hYQ
            exact (rtg_mono hsub (hCQconn z hzCQ w hw)).tail ⟨hsub hw, hXCY huX, hR _ _ huw⟩
        intro a ha b hb
        exact (hreach a ha).trans (rtg_symm hR (hreach b hb))
    have hlt : Y.card < Q.card := by
      apply Finset.card_lt_card
      refine ⟨hYQ, fun h => ?_⟩
      exact (Finset.mem_sdiff.1 (hYsub (h huQ))).2 huX
    have := hmin Y hYF
    omega
  -- covering of Q \ X
  have hcover : Q \ X ⊆ ((X.biUnion nb).filter (· ∈ Q \ X)).biUnion (fun y => comp R (Q \ X) y) := by
    intro z hz
    have hp := hQconn u huQ z (Finset.mem_sdiff.1 hz).1
    rcases first_hit hp huX with h | ⟨x, hx, y', hxy, hy'X, hy'z⟩
    · exact absurd h (Finset.mem_sdiff.1 hz).2
    · rw [Finset.mem_biUnion]
      refine ⟨y', ?_, mem_comp.2 ⟨hz, hy'z⟩⟩
      rw [Finset.mem_filter, Finset.mem_biUnion]
      exact ⟨⟨x, hx, hnb _ _ hxy.2.2⟩, Finset.mem_sdiff.2 ⟨hxy.2.1, hy'X⟩⟩
  have h1 : (Q \ X).card ≤ m * Δ * k := by
    refine (Finset.card_le_card hcover).trans ?_
    refine (Finset.card_biUnion_le_card_mul _ _ k ?_).trans ?_
    · intro y hy
      exact (hsmall y (Finset.mem_filter.1 hy).2).le
    · refine Nat.mul_le_mul_right _ ?_
      refine (Finset.card_filter_le _ _).trans ?_
      refine (Finset.card_biUnion_le_card_mul _ _ Δ (fun x _ => hnbc x)).trans ?_
      exact Nat.mul_le_mul_right _ (hcard u)
  have h2 := Finset.card_sdiff_add_card_eq_card hXQ
  have h3 := hcard u
  rw [← hX] at h3
  omega

theorem cut (hR : ∀ u v, R u v → R v u) (at' : V → Finset V) (hself : ∀ v, v ∈ at' v)
    (heq : ∀ u v, u ∈ at' v → at' u = at' v) (hconn : ∀ v, Conn R (at' v))
    (m : ℕ) (hcard : ∀ v, (at' v).card ≤ m) (nb : V → Finset V)
    (hnb : ∀ u v, R u v → v ∈ nb u) (Δ : ℕ) (hnbc : ∀ u, (nb u).card ≤ Δ) (k : ℕ) (hk : 1 ≤ k) :
    ∀ n, ∀ C : Finset V, C.card = n → Conn R C → Closed at' C → k ≤ C.card →
    ∃ ps : Finset (Finset V), (∀ P ∈ ps, ∀ P' ∈ ps, P ≠ P' → Disjoint P P') ∧
      ps.biUnion id = C ∧
      ∀ P ∈ ps, Conn R P ∧ Closed at' P ∧ k ≤ P.card ∧ P.card ≤ m + m * Δ * k + k := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro C hn hC hCc hkC
  by_cases hsmall : C.card ≤ m + m * Δ * k + k
  · refine ⟨{C}, ?_, by simp, ?_⟩
    · intro P hP P' hP' hne; simp at hP hP'; exact absurd (hP.trans hP'.symm) hne
    · intro P hP; simp at hP; subst hP; exact ⟨hC, hCc, hkC, hsmall⟩
  obtain ⟨Q, hQC, hQconn, hQcl, hkQ, hQb, hrest⟩ :=
    split hR at' hself heq hconn m hcard nb hnb Δ hnbc k hk C hC hCc hkC
  have hcd := Finset.card_sdiff_add_card_eq_card hQC
  obtain ⟨ps, hdisj, hU, hPs⟩ := ih (C \ Q).card (by omega) (C \ Q) rfl hrest
    (closed_sdiff at' hself heq hCc hQcl) (by omega)
  have hsubR : ∀ P ∈ ps, P ⊆ C \ Q := fun P hP => by
    rw [← hU]; exact Finset.subset_biUnion_of_mem id hP
  have hQne : Q.Nonempty := Finset.card_pos.1 (by omega)
  have hQnot : Q ∉ ps := by
    intro h
    obtain ⟨x, hx⟩ := hQne
    exact (Finset.mem_sdiff.1 (hsubR Q h hx)).2 hx
  refine ⟨insert Q ps, ?_, ?_, ?_⟩
  · have hdQ : ∀ P ∈ ps, Disjoint Q P := fun P hP =>
      Finset.disjoint_of_subset_right (hsubR P hP) Finset.disjoint_sdiff
    intro P hP P' hP' hne
    rw [Finset.mem_insert] at hP hP'
    rcases hP with rfl | hP <;> rcases hP' with rfl | hP'
    · exact absurd rfl hne
    · exact hdQ P' hP'
    · exact (hdQ P hP).symm
    · exact hdisj P hP P' hP' hne
  · rw [Finset.biUnion_insert, hU]; simpa using Finset.union_sdiff_of_subset hQC
  · intro P hP
    rw [Finset.mem_insert] at hP
    rcases hP with rfl | hP
    · exact ⟨hQconn, hQcl, hkQ, by omega⟩
    · exact hPs P hP

end NDGen


open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical

namespace L46Aux
variable {V : Type} [Fintype V] [DecidableEq V]

theorem remaining_succ_subset (D : Analysis V) (i : ℕ) :
    remaining D (i+1) ⊆ remaining D i := by
  intro x hx
  simp only [remaining, Finset.mem_filter] at hx
  exact hx.1

theorem remaining_subset_A (D : Analysis V) : ∀ i, remaining D i ⊆ D.A
  | 0 => by simp [remaining]
  | i+1 => (remaining_succ_subset D i).trans (remaining_subset_A D i)

theorem linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hl : linked D i I u w) : linked D i J u w :=
  ⟨h hl.1, h hl.2.1, hl.2.2⟩

theorem linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : linked D i I u w) : linked D i I w u := by
  obtain ⟨hu, hw, e, he, hl, h⟩ := h
  exact ⟨hw, hu, e, he, hl, h.symm⟩

theorem rtg_linked_symm (D : Analysis V) (i : ℕ) (I : Finset V) {u w : V}
    (h : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i I) w u := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact Relation.ReflTransGen.head (linked_symm D i I hbc) ih

theorem rtg_linked_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) {u w : V}
    (hr : Relation.ReflTransGen (linked D i I) u w) :
    Relation.ReflTransGen (linked D i J) u w := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hbc ih => exact ih.tail (linked_mono D i h hbc)

theorem component_mono (D : Analysis V) (i : ℕ) {I J : Finset V} (h : I ⊆ J) (v : V) :
    component D i I v ⊆ component D i J v := by
  intro u hu
  simp only [component, Finset.mem_filter] at hu ⊢
  exact ⟨h hu.1, rtg_linked_mono D i h hu.2⟩

theorem component_eq_of_reach (D : Analysis V) (i : ℕ) (I : Finset V) {v w : V}
    (h : Relation.ReflTransGen (linked D i I) v w) :
    component D i I w = component D i I v := by
  ext u
  simp only [component, Finset.mem_filter]
  constructor
  · rintro ⟨hu, h2⟩; exact ⟨hu, h.trans h2⟩
  · rintro ⟨hu, h2⟩; exact ⟨hu, (rtg_linked_symm D i I h).trans h2⟩

theorem remaining_three_eq (D : Analysis V) :
    remaining D 3 = (remaining D 2).filter (fun v =>
      (component D 3 (remaining D 2) v).card < D.cutoff ∧
      (2 = 0 ∨ component D 3 (remaining D 2) v = component D 3 D.A v)) := rfl

theorem mem_remaining_three (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    v ∈ remaining D 2 ∧ (component D 3 (remaining D 2) v).card < D.cutoff ∧
      component D 3 (remaining D 2) v = component D 3 D.A v := by
  rw [remaining_three_eq, Finset.mem_filter] at hv
  exact ⟨hv.1, hv.2.1, hv.2.2.resolve_left (by norm_num)⟩

/-- For a vertex of `remaining D 3`, its layer-3 component inside `remaining D 3`
equals its layer-3 component in all of `A`. -/
theorem component_three_eq (D : Analysis V) {v : V} (hv : v ∈ remaining D 3) :
    component D 3 (remaining D 3) v = component D 3 D.A v := by
  obtain ⟨hv2, hcard, hcomp⟩ := mem_remaining_three D hv
  have hR2A := remaining_subset_A D 2
  have key : ∀ w, Relation.ReflTransGen (linked D 3 (remaining D 2)) v w →
      w ∈ remaining D 3 ∧ Relation.ReflTransGen (linked D 3 (remaining D 3)) v w := by
    intro w hw
    induction hw with
    | refl => exact ⟨hv, Relation.ReflTransGen.refl⟩
    | @tail b c hvb hbc ih =>
      have hc2 : c ∈ remaining D 2 := hbc.2.1
      have hreach : Relation.ReflTransGen (linked D 3 (remaining D 2)) v c := hvb.tail hbc
      have e1 := component_eq_of_reach D 3 _ hreach
      have e2 := component_eq_of_reach D 3 D.A
        (rtg_linked_mono D 3 hR2A hreach)
      have hc3 : c ∈ remaining D 3 := by
        rw [remaining_three_eq, Finset.mem_filter]
        refine ⟨hc2, by rw [e1]; exact hcard, Or.inr (by rw [e1, e2]; exact hcomp)⟩
      exact ⟨hc3, ih.2.tail ⟨ih.1, hc3, hbc.2.2⟩⟩
  apply Finset.Subset.antisymm
  · exact component_mono D 3 (remaining_subset_A D 3) v
  · rw [← hcomp]
    intro u hu
    simp only [component, Finset.mem_filter] at hu ⊢
    exact key u hu.2

theorem finalComponent_spec (D : Analysis V) {T : Finset V} (hT : FinalComponent D T) :
    ∃ v ∈ remaining D 3, T = component D 3 D.A v ∧ T ⊆ D.A ∧ T.card < D.cutoff := by
  obtain ⟨v, hv, rfl⟩ := hT
  obtain ⟨-, hcard, hcomp⟩ := mem_remaining_three D hv
  refine ⟨v, hv, component_three_eq D hv, ?_, ?_⟩
  · intro u hu; exact remaining_subset_A D 3 (Finset.mem_filter.1 hu).1
  · rw [component_three_eq D hv, ← hcomp]; exact hcard

theorem mem_neighbors (D : Analysis V) (X Y : Finset V) (y : V) :
    y ∈ neighbors D X Y ↔ y ∈ Y ∧ (y ∈ X ∨ ∃ x ∈ X, D.graph.Adj x y) := by
  simp [neighbors]

theorem mem_claw (D : Analysis V) (u o : V) :
    o ∈ claw D u ↔ o ∈ D.O ∧ D.center o = u := by
  simp [claw]

/-- Claw members are the center or adjacent to it. -/
theorem claw_adj (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) : u ∈ D.A ∧ (o = u ∨ D.graph.Adj o u) := by
  rw [mem_claw] at ho
  have h := (hvalid.2.2.2.2.2 o ho.1).1
  rw [ho.2, mem_neighbors] at h
  rcases h with ⟨hu, h | ⟨x, hx, hadj⟩⟩
  · exact ⟨hu, Or.inl (Finset.mem_singleton.1 h).symm⟩
  · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨hu, Or.inr hadj⟩

theorem claw_common (D : Analysis V) (hvalid : ValidAnalysis D) {u o : V}
    (ho : o ∈ claw D u) (hoA : o ∈ D.A) : o = u := by
  obtain ⟨huA, h | h⟩ := claw_adj D hvalid ho
  · exact h
  · exact absurd h (hvalid.2.1 o hoA u huA (D.graph.ne_of_adj h))

theorem claw_card (D : Analysis V) (hvalid : ValidAnalysis D) {u : V} (hu : u ∈ D.A) :
    (claw D u).card ≤ 3 := by
  refine le_trans (Finset.card_le_card ?_) (hvalid.2.2.2.2.1 u hu)
  intro o ho
  have hoO := ((mem_claw D u o).1 ho).1
  rw [mem_neighbors]
  rcases (claw_adj D hvalid ho).2 with h | h
  · exact ⟨hoO, Or.inl (by simp [h])⟩
  · exact ⟨hoO, Or.inr ⟨u, by simp, h.symm⟩⟩

theorem s0_ge : (18 : ℕ) ≤ 3 * s₀ := by
  norm_num [s₀, layerExchangeRadius, Finset.sum_range_succ]

theorem sqm_nonneg_mono (D : Analysis V) {X Y : Finset V} (h : X ⊆ Y) :
    squareMass D X ≤ squareMass D Y :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)

end L46Aux



open WeightedThreeSetPacking.Main
open scoped BigOperators
open Classical
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace NDB
open Relation
variable {V : Type} [Fintype V] [DecidableEq V]

def Rq (D : Analysis V) (q : ℕ) (u v : V) : Prop :=
  ∃ e ∈ arcs D, arcLayer D e ≤ q ∧ ((e.2.1 = u ∧ e.2.2 = v) ∨ (e.2.1 = v ∧ e.2.2 = u))

theorem Rq_symm (D : Analysis V) (q : ℕ) : ∀ u v, Rq D q u v → Rq D q v u := by
  rintro u v ⟨e, he, hl, h⟩
  exact ⟨e, he, hl, h.symm⟩

theorem Rq_mono (D : Analysis V) {p q : ℕ} (h : p ≤ q) {u v : V} (hr : Rq D p u v) :
    Rq D q u v := by
  obtain ⟨e, he, hl, h'⟩ := hr
  exact ⟨e, he, hl.trans h, h'⟩

theorem linked_eq (D : Analysis V) (q : ℕ) (I : Finset V) :
    linked D q I = NDGen.lk (Rq D q) I := rfl

theorem component_eq (D : Analysis V) (q : ℕ) (I : Finset V) (v : V) :
    component D q I v = NDGen.comp (Rq D q) I v := by
  ext u; rw [component, NDGen.comp, Finset.mem_filter, Finset.mem_filter]; rfl

theorem mem_component (D : Analysis V) {q : ℕ} {I : Finset V} {v u : V} :
    u ∈ component D q I v ↔ u ∈ I ∧ ReflTransGen (NDGen.lk (Rq D q) I) v u := by
  rw [component_eq]; exact NDGen.mem_comp

theorem rtg_rel_mono {R R' : V → V → Prop} (hRR : ∀ u v, R u v → R' u v) {S : Finset V}
    {u v : V} (h : ReflTransGen (NDGen.lk R S) u v) : ReflTransGen (NDGen.lk R' S) u v := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hl ih => exact ih.tail ⟨hl.1, hl.2.1, hRR _ _ hl.2.2⟩

theorem arcLayer_pos (D : Analysis V) (e : V × V × V) : 1 ≤ arcLayer D e := by
  unfold arcLayer; split_ifs <;> omega

theorem arc_mem (D : Analysis V) (hvalid : ValidAnalysis D) {e : V × V × V} (he : e ∈ arcs D) :
    e.1 ∈ D.O ∧ e.2.1 ∈ neighbors D {e.1} D.A ∧ e.2.2 ∈ neighbors D {e.1} D.A := by
  simp only [arcs, Finset.mem_filter, Finset.mem_univ, true_and] at he
  obtain ⟨hcA, hcl, hb⟩ := he
  rw [L46Aux.mem_claw] at hcl
  have hcen := (hvalid.2.2.2.2.2 e.1 hcl.1).1
  rw [hcl.2] at hcen
  refine ⟨hcl.1, ?_, hcen⟩
  rw [L46Aux.mem_neighbors] at hb ⊢
  exact ⟨(Finset.mem_sdiff.1 hb.1).1, hb.2⟩

theorem Rq_A (D : Analysis V) (hvalid : ValidAnalysis D) {q : ℕ} {u v : V} (h : Rq D q u v) :
    u ∈ D.A ∧ v ∈ D.A := by
  obtain ⟨e, he, -, h⟩ := h
  obtain ⟨-, h1, h2⟩ := arc_mem D hvalid he
  rw [L46Aux.mem_neighbors] at h1 h2
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨h1.1, h2.1⟩
  · exact ⟨h2.1, h1.1⟩

noncomputable def nb (D : Analysis V) (u : V) : Finset V :=
  if u ∈ D.A then (neighbors D {u} D.O).biUnion (fun t => neighbors D {t} D.A) else ∅

theorem nb_spec (D : Analysis V) (hvalid : ValidAnalysis D) {q : ℕ} :
    ∀ u v, Rq D q u v → v ∈ nb D u := by
  intro u v h
  have hA := Rq_A D hvalid h
  obtain ⟨e, he, -, h⟩ := h
  obtain ⟨hO, h1, h2⟩ := arc_mem D hvalid he
  have key : ∀ x y, x ∈ neighbors D {e.1} D.A → y ∈ neighbors D {e.1} D.A → y ∈ nb D x := by
    intro x y hx hy
    rw [L46Aux.mem_neighbors] at hx
    simp only [nb, hx.1, if_true, Finset.mem_biUnion]
    refine ⟨e.1, ?_, hy⟩
    rw [L46Aux.mem_neighbors]
    refine ⟨hO, ?_⟩
    rcases hx.2 with h | ⟨t, ht, hadj⟩
    · exact Or.inl (by rw [Finset.mem_singleton] at h ⊢; exact h.symm)
    · rw [Finset.mem_singleton] at ht; subst ht
      exact Or.inr ⟨x, Finset.mem_singleton_self _, hadj.symm⟩
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact key _ _ h1 h2
  · exact key _ _ h2 h1

theorem nb_card (D : Analysis V) (hvalid : ValidAnalysis D) (u : V) : (nb D u).card ≤ 9 := by
  unfold nb
  split_ifs with hu
  · refine (Finset.card_biUnion_le_card_mul _ _ 3 ?_).trans ?_
    · intro t ht
      rw [L46Aux.mem_neighbors] at ht
      exact hvalid.2.2.2.1 t ht.1
    · have := hvalid.2.2.2.2.1 u hu
      omega
  · simp

/-- membership in `remaining (i+1)` -/
theorem mem_rem_succ (D : Analysis V) (i : ℕ) (v : V) :
    v ∈ remaining D (i+1) ↔ v ∈ remaining D i ∧
      (component D (i+1) (remaining D i) v).card < D.cutoff ∧
      (i = 0 ∨ component D (i+1) (remaining D i) v = component D (i+1) D.A v) := by
  show v ∈ (remaining D i).filter _ ↔ _
  rw [Finset.mem_filter]

theorem rem_sub (D : Analysis V) (i : ℕ) : remaining D (i+1) ⊆ remaining D i :=
  L46Aux.remaining_succ_subset D i

theorem rem_A (D : Analysis V) (i : ℕ) : remaining D i ⊆ D.A := L46Aux.remaining_subset_A D i

theorem rem_zero (D : Analysis V) : remaining D 0 = D.A := rfl

/-- Lemma R: the induced and full components agree, and the full component stays inside. -/
theorem comp_rem (D : Analysis V) (i : ℕ) {x : V} (hx : x ∈ remaining D (i+1)) :
    component D (i+1) (remaining D i) x = component D (i+1) D.A x ∧
      component D (i+1) D.A x ⊆ remaining D (i+1) := by
  have hx' := (mem_rem_succ D i x).1 hx
  have heq : component D (i+1) (remaining D i) x = component D (i+1) D.A x := by
    rcases hx'.2.2 with h | h
    · subst h; rfl
    · exact h
  refine ⟨heq, ?_⟩
  intro u hu
  rw [← heq] at hu
  have hu' := (L46Aux.component_eq_of_reach D (i+1) _ (Finset.mem_filter.1 hu).2)
  have hu2 := L46Aux.component_eq_of_reach D (i+1) D.A
    (L46Aux.rtg_linked_mono D (i+1) (rem_A D i) (Finset.mem_filter.1 hu).2)
  rw [mem_rem_succ]
  refine ⟨(Finset.mem_filter.1 hu).1, by rw [hu']; exact hx'.2.1, ?_⟩
  rcases hx'.2.2 with h | h
  · exact Or.inl h
  · exact Or.inr (by rw [hu', hu2]; exact h)

theorem comp_self (D : Analysis V) {i : ℕ} {I : Finset V} {v : V} (hv : v ∈ I) :
    v ∈ component D i I v := (mem_component D).2 ⟨hv, ReflTransGen.refl⟩

theorem comp_sub (D : Analysis V) {i : ℕ} {I : Finset V} {v : V} : component D i I v ⊆ I :=
  fun _ h => ((mem_component D).1 h).1

theorem comp_conn (D : Analysis V) {i q : ℕ} (hiq : i ≤ q) {I : Finset V} {v : V} (hv : v ∈ I) :
    NDGen.Conn (Rq D q) (component D i I v) := by
  intro a ha b hb
  rw [component_eq] at ha hb ⊢
  exact rtg_rel_mono (fun _ _ h => Rq_mono D hiq h) (NDGen.comp_conn (Rq_symm D i) hv a ha b hb)

theorem comp_zero (D : Analysis V) {I : Finset V} {v : V} : component D 0 I v ⊆ {v} := by
  intro u hu
  have h := ((mem_component D).1 hu).2
  rcases ReflTransGen.cases_head h with h | ⟨c, hc, -⟩
  · rw [h]; exact Finset.mem_singleton_self _
  · obtain ⟨e, -, hl, -⟩ := hc.2.2
    have := arcLayer_pos D e; omega

noncomputable def atq (D : Analysis V) (i : ℕ) (v : V) : Finset V :=
  if v ∈ D.A ∧ (component D i D.A v).card ≤ 6 then component D i D.A v else {v}

theorem atq_self (D : Analysis V) (i : ℕ) (v : V) : v ∈ atq D i v := by
  unfold atq; split_ifs with h
  · exact comp_self D h.1
  · exact Finset.mem_singleton_self _

theorem atq_eq (D : Analysis V) (i : ℕ) (u v : V) (h : u ∈ atq D i v) : atq D i u = atq D i v := by
  unfold atq at h ⊢
  by_cases hv : v ∈ D.A ∧ (component D i D.A v).card ≤ 6
  · rw [if_pos hv] at h
    have hr := ((mem_component D).1 h)
    have he := L46Aux.component_eq_of_reach D i D.A hr.2
    rw [if_pos hv, if_pos ⟨hr.1, by rw [he]; exact hv.2⟩, he]
  · rw [if_neg hv] at h
    rw [Finset.mem_singleton.1 h]

theorem atq_conn (D : Analysis V) {i q : ℕ} (hiq : i ≤ q) (v : V) :
    NDGen.Conn (Rq D q) (atq D i v) := by
  unfold atq; split_ifs with h
  · exact comp_conn D hiq h.1
  · intro a ha b hb
    rw [Finset.mem_singleton] at ha hb; subst ha; subst hb; exact ReflTransGen.refl

theorem atq_card (D : Analysis V) (i : ℕ) (v : V) : (atq D i v).card ≤ 6 := by
  unfold atq; split_ifs with h
  · exact h.2
  · simp

theorem atq_of_rem (D : Analysis V) (hpar : FixedParameters D) {i : ℕ} {x : V}
    (hx : x ∈ remaining D i) :
    atq D i x = component D i D.A x ∧ component D i D.A x ⊆ remaining D i := by
  have hcomp : (component D i D.A x).card ≤ 6 ∧ component D i D.A x ⊆ remaining D i := by
    cases i with
    | zero =>
      refine ⟨(Finset.card_le_card (comp_zero D)).trans (by rw [Finset.card_singleton]; norm_num), comp_sub D⟩
    | succ j =>
      obtain ⟨h1, h2⟩ := comp_rem D j hx
      have hc := ((mem_rem_succ D j x).1 hx).2.1
      rw [hpar.1, h1] at hc
      exact ⟨by omega, h2⟩
  unfold atq
  rw [if_pos ⟨rem_A D i hx, hcomp.1⟩]
  exact ⟨rfl, hcomp.2⟩

noncomputable def cls (D : Analysis V) (v : V) : ℕ :=
  if v ∉ remaining D 1 then 0 else if v ∉ remaining D 2 then 1 else 2

noncomputable def C123 (D : Analysis V) : Finset V := D.A \ remaining D 3

theorem cls_spec (D : Analysis V) {v : V} (hv : v ∈ C123 D) :
    cls D v ≤ 2 ∧ v ∈ remaining D (cls D v) ∧ v ∉ remaining D (cls D v + 1) := by
  rw [C123, Finset.mem_sdiff] at hv
  by_cases h1 : v ∈ remaining D 1
  · by_cases h2 : v ∈ remaining D 2
    · have : cls D v = 2 := by unfold cls; rw [if_neg (not_not.2 h1), if_neg (not_not.2 h2)]
      rw [this]; exact ⟨le_refl _, h2, hv.2⟩
    · have : cls D v = 1 := by unfold cls; rw [if_neg (not_not.2 h1), if_pos h2]
      rw [this]; exact ⟨by norm_num, h1, h2⟩
  · have : cls D v = 0 := by unfold cls; rw [if_pos h1]
    rw [this]; exact ⟨by norm_num, hv.1, h1⟩

theorem cls_of (D : Analysis V) {v : V} {i : ℕ} (hi : i ≤ 2) (h1 : v ∈ remaining D i)
    (h2 : v ∉ remaining D (i+1)) : cls D v = i := by
  have s1 := rem_sub D 0; have s2 := rem_sub D 1; have s3 := rem_sub D 2
  unfold cls
  interval_cases i
  · rw [if_pos h2]
  · rw [if_neg (not_not.2 h1), if_pos h2]
  · rw [if_neg (not_not.2 (s2 h1)), if_neg (not_not.2 h1)]

theorem layerClass_succ (D : Analysis V) {i : ℕ} (hi : i ≤ 2) :
    layerClass D (i+1) = remaining D i \ remaining D (i+1) := by
  interval_cases i <;> rfl

theorem union_eq (D : Analysis V) :
    layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3 = C123 D := by
  have s1 := rem_sub D 0; have s2 := rem_sub D 1; have s3 := rem_sub D 2
  rw [rem_zero] at s1
  ext v
  simp only [layerClass, C123, Finset.mem_union, Finset.mem_sdiff]
  constructor
  · rintro ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)
    · exact ⟨h1, fun h => h2 (s2 (s3 h))⟩
    · exact ⟨s1 h1, fun h => h2 (s3 h)⟩
    · exact ⟨s1 (s2 h1), h2⟩
  · rintro ⟨h1, h2⟩
    by_cases a1 : v ∈ remaining D 1
    · by_cases a2 : v ∈ remaining D 2
      · exact Or.inr ⟨a2, h2⟩
      · exact Or.inl (Or.inr ⟨a1, a2⟩)
    · exact Or.inl (Or.inl ⟨h1, a1⟩)

noncomputable def K (D : Analysis V) (v : V) : Finset V :=
  component D (cls D v + 1) (remaining D (cls D v)) v

theorem K_spec (D : Analysis V) {v u : V} (hv : v ∈ C123 D) (hu : u ∈ K D v) :
    u ∈ C123 D ∧ cls D u = cls D v ∧ K D u = K D v := by
  obtain ⟨hc, hv1, hv2⟩ := cls_spec D hv
  set i := cls D v with hi
  have hu' := Finset.mem_filter.1 hu
  have e1 := L46Aux.component_eq_of_reach D (i+1) _ hu'.2
  have e2 := L46Aux.component_eq_of_reach D (i+1) D.A
    (L46Aux.rtg_linked_mono D (i+1) (rem_A D i) hu'.2)
  have hu2 : u ∉ remaining D (i+1) := by
    intro h
    apply hv2
    rw [mem_rem_succ] at h ⊢
    refine ⟨hv1, by rw [← e1]; exact h.2.1, ?_⟩
    rcases h.2.2 with h | h
    · exact Or.inl h
    · exact Or.inr (by rw [← e1, ← e2]; exact h)
  have hcu : cls D u = i := cls_of D hc hu'.1 hu2
  refine ⟨?_, hcu, ?_⟩
  · rw [C123, Finset.mem_sdiff]
    refine ⟨rem_A D i hu'.1, fun h => hu2 ?_⟩
    have s2 := rem_sub D 1; have s3 := rem_sub D 2
    interval_cases i
    · exact s2 (s3 h)
    · exact s3 h
    · exact h
  · unfold K; rw [hcu]; exact e1

theorem K_sub (D : Analysis V) {v : V} : K D v ⊆ remaining D (cls D v) := comp_sub D

theorem K_self (D : Analysis V) {v : V} (hv : v ∈ C123 D) : v ∈ K D v :=
  comp_self D (cls_spec D hv).2.1

theorem K_class (D : Analysis V) {v : V} (hv : v ∈ C123 D) :
    K D v ⊆ layerClass D (cls D v + 1) := by
  intro u hu
  obtain ⟨hu1, hcu, -⟩ := K_spec D hv hu
  rw [layerClass_succ D (cls_spec D hv).1, Finset.mem_sdiff]
  have := cls_spec D hu1
  rw [hcu] at this
  exact ⟨this.2.1, this.2.2⟩

theorem K_conn (D : Analysis V) {v : V} (hv : v ∈ C123 D) :
    NDGen.Conn (Rq D (cls D v + 1)) (K D v) :=
  comp_conn D (le_refl _) (cls_spec D hv).2.1

theorem K_closed (D : Analysis V) (hpar : FixedParameters D) {v : V} (hv : v ∈ C123 D) :
    NDGen.Closed (atq D (cls D v)) (K D v) := by
  intro u hu z hz
  set i := cls D v
  have hu' := (mem_component D).1 hu
  obtain ⟨ha, hsub⟩ := atq_of_rem D hpar hu'.1
  rw [ha] at hz
  have hz' := (mem_component D).1 hz
  have hconn := comp_conn D (Nat.le_succ i) hu'.1 |> fun h => h
  have huA : u ∈ D.A := rem_A D i hu'.1
  have p : ReflTransGen (NDGen.lk (Rq D (i+1)) (remaining D i)) u z :=
    NDGen.rtg_mono hsub (comp_conn D (Nat.le_succ i) huA u (comp_self D huA) z hz)
  exact (mem_component D).2 ⟨hsub hz, hu'.2.trans p⟩

/-- Clause 3 of `NonfinalPiece`. -/
theorem clause3 (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D) {i : ℕ}
    {P : Finset V} (hP : P ⊆ remaining D i) (hcl : NDGen.Closed (atq D i) P) :
    ∀ e ∈ arcs D, e.2.2 ∈ P → e.2.1 ∉ P → i + 1 ≤ arcLayer D e := by
  intro e he hc hb
  by_contra hlt
  push Not at hlt
  have hr : Rq D i e.2.2 e.2.1 := ⟨e, he, by omega, Or.inr ⟨rfl, rfl⟩⟩
  have hA := Rq_A D hvalid hr
  have hmem : e.2.1 ∈ component D i D.A e.2.2 :=
    (mem_component D).2 ⟨hA.2, ReflTransGen.single ⟨hA.1, hA.2, hr⟩⟩
  rw [← (atq_of_rem D hpar (hP hc)).1] at hmem
  exact hb (hcl _ hc hmem)

def BridgeTo (D : Analysis V) (i : ℕ) (Kset : Finset V) (u : V) : Prop :=
  u ∈ D.A ∧ u ∉ remaining D i ∧ ∃ e ∈ arcs D, arcLayer D e = i + 1 ∧
    ((e.2.2 ∈ Kset ∧ e.2.1 = u) ∨ (e.2.1 ∈ Kset ∧ e.2.2 = u))

theorem pendant (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D) {v : V}
    (hv : v ∈ C123 D) (hsm : (K D v).card < 7) :
    1 ≤ cls D v ∧ ∃ u, BridgeTo D (cls D v) (K D v) u := by
  obtain ⟨hc, hv1, hv2⟩ := cls_spec D hv
  set i := cls D v with hi
  rw [mem_rem_succ] at hv2
  have hcut := hpar.1
  have hne : ¬ (i = 0 ∨ K D v = component D (i+1) D.A v) := by
    intro h; exact hv2 ⟨hv1, by rw [hcut]; exact hsm, h⟩
  push Not at hne
  refine ⟨by omega, ?_⟩
  have hss : K D v ⊂ component D (i+1) D.A v :=
    Finset.ssubset_iff_subset_ne.2 ⟨L46Aux.component_mono D (i+1) (rem_A D i) v, hne.2⟩
  obtain ⟨z, hzA, hzK⟩ := Finset.exists_of_ssubset hss
  have hp := ((mem_component D).1 hzA).2
  obtain ⟨y, w, hy, hw, hl⟩ := NDGen.exit_edge hp (K_self D hv) hzK
  have hyR : y ∈ remaining D i := K_sub D hy
  have hwR : w ∉ remaining D i := by
    intro hwR
    have : NDGen.lk (Rq D (i+1)) (remaining D i) y w := ⟨hyR, hwR, hl.2.2⟩
    exact hw (by rw [K, component_eq] at hy ⊢; exact NDGen.comp_closed hy this)
  obtain ⟨e, he, hle, hor⟩ := hl.2.2
  have hlay : arcLayer D e = i + 1 := by
    by_contra hneq
    have hr : Rq D i y w := ⟨e, he, by omega, hor⟩
    have hmem : w ∈ component D i D.A y :=
      (mem_component D).2 ⟨hl.2.1, ReflTransGen.single ⟨hl.1, hl.2.1, hr⟩⟩
    rw [← (atq_of_rem D hpar hyR).1] at hmem
    exact hw (K_closed D hpar hv y hy hmem)
  refine ⟨w, hl.2.1, hwR, e, he, hlay, ?_⟩
  rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inr ⟨h1 ▸ hy, h2⟩
  · exact Or.inl ⟨h2 ▸ hy, h1⟩

theorem rem_anti (D : Analysis V) {j i : ℕ} (h : j ≤ i) : remaining D i ⊆ remaining D j := by
  induction i, h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih => exact (rem_sub D n).trans ih

theorem bridge_cls (D : Analysis V) {i : ℕ} (hi : i ≤ 2) {Kset : Finset V} {u : V}
    (h : BridgeTo D i Kset u) : u ∈ C123 D ∧ cls D u < i := by
  have hu3 : u ∈ C123 D := by
    rw [C123, Finset.mem_sdiff]
    exact ⟨h.1, fun h3 => h.2.1 (rem_anti D (by omega) h3)⟩
  refine ⟨hu3, ?_⟩
  by_contra hc
  push Not at hc
  exact h.2.1 (rem_anti D hc (cls_spec D hu3).2.1)

def Good (D : Analysis V) (i : ℕ) (Kset : Finset V) (ps : Finset (Finset V)) : Prop :=
  (∀ P ∈ ps, ∀ P' ∈ ps, P ≠ P' → Disjoint P P') ∧ ps.biUnion id = Kset ∧
  ∀ P ∈ ps, NDGen.Conn (Rq D (i+1)) P ∧ NDGen.Closed (atq D i) P ∧ 7 ≤ P.card ∧ P.card ≤ 391

noncomputable def cutF (D : Analysis V) (i : ℕ) (Kset : Finset V) : Finset (Finset V) :=
  if h : ∃ ps, Good D i Kset ps then Classical.choose h else ∅

theorem cutF_good (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D) {v : V}
    (hv : v ∈ C123 D) (hbig : ¬ (K D v).card < 7) :
    Good D (cls D v) (K D v) (cutF D (cls D v) (K D v)) := by
  have hex : ∃ ps, Good D (cls D v) (K D v) ps := by
    obtain ⟨ps, h1, h2, h3⟩ := NDGen.cut (Rq_symm D (cls D v + 1)) (atq D (cls D v))
      (atq_self D _) (atq_eq D _) (fun w => atq_conn D (Nat.le_succ _) w) 6 (atq_card D _)
      (nb D) (nb_spec D hvalid) 9 (nb_card D hvalid) 7 (by norm_num) _ (K D v) rfl
      (K_conn D hv) (K_closed D hpar hv) (by omega)
    exact ⟨ps, h1, h2, fun P hP => by
      obtain ⟨a, b, c, d⟩ := h3 P hP; exact ⟨a, b, c, by omega⟩⟩
  unfold cutF; rw [dif_pos hex]; exact Classical.choose_spec hex

noncomputable def pieceOf (D : Analysis V) (v : V) : Finset V :=
  if (K D v).card < 7 then K D v else
    if h : ∃ P ∈ cutF D (cls D v) (K D v), v ∈ P then Classical.choose h else {v}

theorem pieceOf_big (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {v : V} (hv : v ∈ C123 D) (hbig : ¬ (K D v).card < 7) :
    pieceOf D v ∈ cutF D (cls D v) (K D v) ∧ v ∈ pieceOf D v := by
  have hg := cutF_good D hvalid hpar hv hbig
  have hex : ∃ P ∈ cutF D (cls D v) (K D v), v ∈ P := by
    have := K_self D hv
    rw [← hg.2.1, Finset.mem_biUnion] at this
    exact this
  unfold pieceOf; rw [if_neg hbig, dif_pos hex]
  exact Classical.choose_spec hex

theorem pieceOf_sub (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {v : V} (hv : v ∈ C123 D) : pieceOf D v ⊆ K D v ∧ v ∈ pieceOf D v := by
  by_cases hsm : (K D v).card < 7
  · unfold pieceOf; rw [if_pos hsm]; exact ⟨le_refl _, K_self D hv⟩
  · obtain ⟨h1, h2⟩ := pieceOf_big D hvalid hpar hv hsm
    refine ⟨?_, h2⟩
    rw [← (cutF_good D hvalid hpar hv hsm).2.1]
    exact Finset.subset_biUnion_of_mem id h1

theorem pieceOf_eq (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {v z : V} (hv : v ∈ C123 D) (hz : z ∈ pieceOf D v) : pieceOf D z = pieceOf D v := by
  have hzK := (pieceOf_sub D hvalid hpar hv).1 hz
  obtain ⟨hz3, hc, hK⟩ := K_spec D hv hzK
  by_cases hsm : (K D v).card < 7
  · have hsm' : (K D z).card < 7 := by rw [hK]; exact hsm
    unfold pieceOf; rw [if_pos hsm, if_pos hsm', hK]
  · have hsm' : ¬ (K D z).card < 7 := by rw [hK]; exact hsm
    obtain ⟨a1, a2⟩ := pieceOf_big D hvalid hpar hz3 hsm'
    obtain ⟨b1, b2⟩ := pieceOf_big D hvalid hpar hv hsm
    rw [hc, hK] at a1
    by_contra hne
    have := (cutF_good D hvalid hpar hv hsm).1 _ a1 _ b1 hne
    exact Finset.disjoint_left.1 this a2 hz

noncomputable def partner (D : Analysis V) (v : V) : V :=
  if h : ∃ u, BridgeTo D (cls D v) (K D v) u then Classical.choose h else v

theorem partner_spec (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {v : V} (hv : v ∈ C123 D) (hsm : (K D v).card < 7) :
    1 ≤ cls D v ∧ BridgeTo D (cls D v) (K D v) (partner D v) ∧
      partner D v ∈ C123 D ∧ cls D (partner D v) < cls D v := by
  obtain ⟨h1, hex⟩ := pendant D hvalid hpar hv hsm
  have hb : BridgeTo D (cls D v) (K D v) (partner D v) := by
    unfold partner; rw [dif_pos hex]; exact Classical.choose_spec hex
  exact ⟨h1, hb, bridge_cls D (cls_spec D hv).1 hb⟩

noncomputable def root2 (D : Analysis V) (v : V) : Finset V :=
  if cls D v = 1 ∧ (K D v).card < 7 then pieceOf D (partner D v) else pieceOf D v

noncomputable def root (D : Analysis V) (v : V) : Finset V :=
  if cls D v = 2 ∧ (K D v).card < 7 then root2 D (partner D v) else root2 D v

theorem root_eq (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {v z : V} (hv : v ∈ C123 D) (hz : z ∈ pieceOf D v) : root D z = root D v := by
  have hzK := (pieceOf_sub D hvalid hpar hv).1 hz
  obtain ⟨hz3, hc, hK⟩ := K_spec D hv hzK
  have hpe := pieceOf_eq D hvalid hpar hv hz
  by_cases hsm : (K D v).card < 7
  · have hex := (pendant D hvalid hpar hv hsm).2
    have hp : partner D z = partner D v := by
      unfold partner; rw [hc, hK, dif_pos hex, dif_pos hex]
    unfold root root2; rw [hc, hK, hp, hpe]
  · unfold root root2; simp only [hc, hK, hsm, and_false, if_false, hpe]

theorem partner_root (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {v : V} (hv : v ∈ C123 D) (hsm : (K D v).card < 7) : root D (partner D v) = root D v := by
  obtain ⟨h1, -, hu3, hlt⟩ := partner_spec D hvalid hpar hv hsm
  have hc2 := (cls_spec D hv).1
  have hne2 : ¬ (cls D (partner D v) = 2 ∧ (K D (partner D v)).card < 7) := fun h => by omega
  by_cases hv2 : cls D v = 2
  · unfold root; rw [if_neg hne2, if_pos ⟨hv2, hsm⟩]
  · have hv1 : cls D v = 1 := by omega
    have hu0 : cls D (partner D v) = 0 := by omega
    have hne1 : ¬ (cls D (partner D v) = 1 ∧ (K D (partner D v)).card < 7) := fun h => by omega
    unfold root root2
    rw [if_neg hne2, if_neg hne1, if_neg (fun h => hv2 h.1), if_pos ⟨hv1, hsm⟩]

noncomputable def smallC (D : Analysis V) (y : V) : Finset V :=
  (if (component D 2 (remaining D 1) y).card < 7 then component D 2 (remaining D 1) y else ∅) ∪
  (if (component D 3 (remaining D 2) y).card < 7 then component D 3 (remaining D 2) y else ∅)

noncomputable def T (D : Analysis V) (X : Finset V) : Finset V :=
  X ∪ (X.biUnion (nb D)).biUnion (smallC D)

theorem smallC_card (D : Analysis V) (y : V) : (smallC D y).card ≤ 12 := by
  unfold smallC
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : (if (component D 2 (remaining D 1) y).card < 7 then component D 2 (remaining D 1) y
      else ∅).card ≤ 6 := by split_ifs with h <;> first | omega | simp
  have h2 : (if (component D 3 (remaining D 2) y).card < 7 then component D 3 (remaining D 2) y
      else ∅).card ≤ 6 := by split_ifs with h <;> first | omega | simp
  omega

theorem T_card (D : Analysis V) (hvalid : ValidAnalysis D) (X : Finset V) :
    (T D X).card ≤ 109 * X.card := by
  unfold T
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((X.biUnion (nb D)).biUnion (smallC D)).card ≤ (X.card * 9) * 12 :=
    (Finset.card_biUnion_le_card_mul _ _ 12 (fun y _ => smallC_card D y)).trans
      (Nat.mul_le_mul_right _ (Finset.card_biUnion_le_card_mul _ _ 9
        (fun u _ => nb_card D hvalid u)))
  omega

theorem sub_T (D : Analysis V) (X : Finset V) : X ⊆ T D X := Finset.subset_union_left

theorem pend_mem_T (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {z : V} (hz : z ∈ C123 D) (hsm : (K D z).card < 7) {X : Finset V}
    (hu : partner D z ∈ X) : z ∈ T D X := by
  obtain ⟨h1, ⟨-, -, e, he, hlay, hor⟩, -, -⟩ := partner_spec D hvalid hpar hz hsm
  have hc := (cls_spec D hz).1
  -- the endpoint y ∈ K z adjacent to the partner
  obtain ⟨y, hyK, hR⟩ : ∃ y ∈ K D z, Rq D (cls D z + 1) (partner D z) y := by
    rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact ⟨e.2.2, h1, e, he, hlay.le, Or.inl ⟨h2, rfl⟩⟩
    · exact ⟨e.2.1, h1, e, he, hlay.le, Or.inr ⟨rfl, h2⟩⟩
  have hynb : y ∈ X.biUnion (nb D) := Finset.mem_biUnion.2 ⟨_, hu, nb_spec D hvalid _ _ hR⟩
  obtain ⟨-, hcy, hKy⟩ := K_spec D hz hyK
  have hKy' : component D (cls D z + 1) (remaining D (cls D z)) y = K D z := by
    rw [← hKy]; unfold K; rw [hcy]
  have hzs : z ∈ smallC D y := by
    unfold smallC
    rw [Finset.mem_union]
    have hzK := K_self D hz
    by_cases h1' : cls D z = 1
    · left
      rw [h1'] at hKy'
      rw [hKy', if_pos hsm]; exact hzK
    · have h2' : cls D z = 2 := by omega
      right
      rw [h2'] at hKy'
      rw [hKy', if_pos hsm]; exact hzK
  exact Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨y, hynb, hzs⟩)

theorem lemA (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {z : V} (hz : z ∈ C123 D) : z ∈ T D (root2 D z) := by
  unfold root2
  split_ifs with h
  · obtain ⟨-, -, hu3, -⟩ := partner_spec D hvalid hpar hz h.2
    exact pend_mem_T D hvalid hpar hz h.2 (pieceOf_sub D hvalid hpar hu3).2
  · exact sub_T D _ (pieceOf_sub D hvalid hpar hz).2

theorem T_mono (D : Analysis V) {X Y : Finset V} (h : X ⊆ Y) : T D X ⊆ T D Y := by
  unfold T
  exact Finset.union_subset_union h (Finset.biUnion_subset_biUnion_of_subset_left _
    (Finset.biUnion_subset_biUnion_of_subset_left _ h))

theorem lemB (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {z : V} (hz : z ∈ C123 D) : z ∈ T D (T D (root D z)) := by
  unfold root
  split_ifs with h
  · obtain ⟨-, -, hu3, -⟩ := partner_spec D hvalid hpar hz h.2
    exact pend_mem_T D hvalid hpar hz h.2 (lemA D hvalid hpar hu3)
  · exact sub_T D _ (lemA D hvalid hpar hz)

theorem lemC2 (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {z : V} (hz : z ∈ C123 D) (hc : cls D z ≤ 1) :
    ∃ w ∈ C123 D, ¬ (K D w).card < 7 ∧ root2 D z = pieceOf D w := by
  unfold root2
  split_ifs with h
  · obtain ⟨-, -, hu3, hlt⟩ := partner_spec D hvalid hpar hz h.2
    refine ⟨_, hu3, fun hs => ?_, rfl⟩
    have := (pendant D hvalid hpar hu3 hs).1
    omega
  · refine ⟨z, hz, fun hs => ?_, rfl⟩
    have := (pendant D hvalid hpar hz hs).1
    exact h ⟨by omega, hs⟩

theorem lemC (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {z : V} (hz : z ∈ C123 D) :
    ∃ w ∈ C123 D, ¬ (K D w).card < 7 ∧ root D z = pieceOf D w := by
  have hc := (cls_spec D hz).1
  unfold root
  split_ifs with h
  · obtain ⟨-, -, hu3, hlt⟩ := partner_spec D hvalid hpar hz h.2
    exact lemC2 D hvalid hpar hu3 (by omega)
  · by_cases hc1 : cls D z ≤ 1
    · exact lemC2 D hvalid hpar hz hc1
    · refine ⟨z, hz, fun hs => h ⟨by omega, hs⟩, ?_⟩
      unfold root2; rw [if_neg (fun h' => by omega)]

theorem root_card (D : Analysis V) (hvalid : ValidAnalysis D) (hpar : FixedParameters D)
    {z : V} (hz : z ∈ C123 D) : (root D z).card ≤ 391 := by
  obtain ⟨w, hw, hbig, he⟩ := lemC D hvalid hpar hz
  rw [he]
  exact ((cutF_good D hvalid hpar hw hbig).2.2 _ (pieceOf_big D hvalid hpar hw hbig).1).2.2.2

theorem s0_big : 109 * (109 * 391) ≤ s₀ := by
  norm_num [s₀, layerExchangeRadius, Finset.sum_range_succ]

end NDB

open NDB in
theorem solution {V : Type} [Fintype V] [DecidableEq V] (D : Analysis V)
    (hvalid : ValidAnalysis D) (hparameters : FixedParameters D) :
    ∃ groups : Finset (Finset V),
      (∀ G ∈ groups, ∀ G' ∈ groups, G ≠ G' → Disjoint G G') ∧
      groups.biUnion id = layerClass D 1 ∪ layerClass D 2 ∪ layerClass D 3 ∧
      ∀ G ∈ groups, NonfinalGroup D G := by
  classical
  refine ⟨(C123 D).image (fun v => (C123 D).filter (fun u => root D u = root D v)), ?_, ?_, ?_⟩
  · intro G hG G' hG' hne
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hG
    obtain ⟨v', -, rfl⟩ := Finset.mem_image.1 hG'
    rw [Finset.disjoint_left]
    intro z hz hz'
    rw [Finset.mem_filter] at hz hz'
    apply hne
    ext u
    simp only [Finset.mem_filter]
    rw [← hz.2, hz'.2]
  · rw [union_eq]
    ext z
    simp only [Finset.mem_biUnion, Finset.mem_image, id, Finset.mem_filter]
    constructor
    · rintro ⟨G, ⟨v, -, rfl⟩, hz⟩; exact (Finset.mem_filter.1 hz).1
    · intro hz; exact ⟨_, ⟨z, hz, rfl⟩, Finset.mem_filter.2 ⟨hz, rfl⟩⟩
  · intro G hG
    obtain ⟨v0, hv0, rfl⟩ := Finset.mem_image.1 hG
    set G := (C123 D).filter (fun u => root D u = root D v0) with hGdef
    have hmemG : ∀ z, z ∈ G ↔ z ∈ C123 D ∧ root D z = root D v0 := fun z => Finset.mem_filter
    refine ⟨?_, G.image (pieceOf D), ?_, ?_, ?_⟩
    · -- size
      have hsub : G ⊆ T D (T D (root D v0)) := by
        intro z hz
        rw [hmemG] at hz
        have := lemB D hvalid hparameters hz.1
        rwa [hz.2] at this
      refine (Finset.card_le_card hsub).trans ?_
      refine (T_card D hvalid _).trans ?_
      refine le_trans (Nat.mul_le_mul_left _ (T_card D hvalid _)) ?_
      refine le_trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
        (root_card D hvalid hparameters hv0))) ?_
      exact s0_big
    · intro z hz
      exact ⟨pieceOf D z, Finset.mem_image_of_mem _ hz,
        (pieceOf_sub D hvalid hparameters ((hmemG z).1 hz).1).2⟩
    · intro P hP P' hP' hne
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hP'
      rw [Finset.disjoint_left]
      intro z hza hzb
      apply hne
      rw [← pieceOf_eq D hvalid hparameters ((hmemG a).1 ha).1 hza,
        pieceOf_eq D hvalid hparameters ((hmemG b).1 hb).1 hzb]
    · intro P hP
      obtain ⟨v, hvG, rfl⟩ := Finset.mem_image.1 hP
      obtain ⟨hv, hrv⟩ := (hmemG v).1 hvG
      obtain ⟨hc2, hvR, -⟩ := cls_spec D hv
      obtain ⟨hPK, hvP⟩ := pieceOf_sub D hvalid hparameters hv
      have hPR : pieceOf D v ⊆ remaining D (cls D v) := hPK.trans (K_sub D)
      have hPG : pieceOf D v ⊆ G := by
        intro z hz
        rw [hmemG]
        exact ⟨(K_spec D hv (hPK hz)).1, (root_eq D hvalid hparameters hv hz).trans hrv⟩
      -- connectivity and closedness
      have hcc : NDGen.Conn (Rq D (cls D v + 1)) (pieceOf D v) ∧
          NDGen.Closed (atq D (cls D v)) (pieceOf D v) := by
        by_cases hsm : (K D v).card < 7
        · have : pieceOf D v = K D v := by unfold pieceOf; rw [if_pos hsm]
          rw [this]; exact ⟨K_conn D hv, K_closed D hparameters hv⟩
        · obtain ⟨h1, -⟩ := pieceOf_big D hvalid hparameters hv hsm
          obtain ⟨a, b, -, -⟩ := (cutF_good D hvalid hparameters hv hsm).2.2 _ h1
          exact ⟨a, b⟩
      refine ⟨cls D v + 1, ⟨v, hvP⟩, hPG, by omega, by omega,
        hPK.trans (K_class D hv), ?_, ?_, ?_⟩
      · intro a ha b hb
        rw [linked_eq]; exact hcc.1 a ha b hb
      · intro e he hc _ hb
        exact clause3 D hvalid hparameters hPR hcc.2 e he hc hb
      · by_cases hsm : (K D v).card < 7
        · right
          have hPeq : pieceOf D v = K D v := by unfold pieceOf; rw [if_pos hsm]
          obtain ⟨h1, ⟨huA, huR, e, he, hlay, hor⟩, hu3, hlt⟩ :=
            partner_spec D hvalid hparameters hv hsm
          set u := partner D v with hu
          have huG : u ∈ G := (hmemG u).2 ⟨hu3, (partner_root D hvalid hparameters hv hsm).trans hrv⟩
          have huP : u ∉ pieceOf D v := fun h => huR (hPR h)
          have huc : u ∈ layerClass D (cls D u + 1) := by
            obtain ⟨hcu, hu1, hu2⟩ := cls_spec D hu3
            rw [layerClass_succ D hcu]; exact Finset.mem_sdiff.2 ⟨hu1, hu2⟩
          refine ⟨e, he, hlay, cls D u + 1, by omega, by omega, ?_⟩
          rcases hor with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · left
            refine ⟨hPeq ▸ h1, ?_, ?_⟩
            · rw [h2]; exact Finset.mem_sdiff.2 ⟨huG, huP⟩
            · rw [h2]; exact huc
          · right
            refine ⟨hPeq ▸ h1, ?_, ?_⟩
            · rw [h2]; exact Finset.mem_sdiff.2 ⟨huG, huP⟩
            · rw [h2]; exact huc
        · left
          obtain ⟨h1, -⟩ := pieceOf_big D hvalid hparameters hv hsm
          exact ((cutF_good D hvalid hparameters hv hsm).2.2 _ h1).2.2.1
