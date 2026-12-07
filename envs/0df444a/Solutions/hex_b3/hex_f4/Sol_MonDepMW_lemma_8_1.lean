-- Prove2me | solution 1 for MonDepMW.lemma_8_1
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T11:18:30.443375+00:00
-- url     : https://prove2.me/submissions/6c6635ec-4d03-4f6c-902a-3e2448a647bd

import Mathlib
import Definitions.hex_9b.hex_5b.Def_MonDepMW_rType
import Definitions.hex_e7.hex_c0.Def_MonDepMW_IsFlip
import Definitions.hex_a7.hex_ee.Def_MonDepMW_MismatchLE

set_option autoImplicit false

namespace MonDepMW

open Finset

section
variable {n : ℕ}

lemma rType_succ_le (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (s : ℕ) (hs : 1 ≤ s)
    (a b : Fin n) (h : (rType G B (s + 1)).r a b) : (rType G B s).r a b := by
  obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
  exact h.1

lemma rType_le (G : SimpleGraph (Fin n)) (B : Finset (Fin n)) (s : ℕ) (hs : 1 ≤ s) :
    ∀ d : ℕ, ∀ a b : Fin n, (rType G B (s + d)).r a b → (rType G B s).r a b := by
  intro d
  induction d with
  | zero => intro a b h; exact h
  | succ d ih =>
    intro a b h
    exact ih a b (rType_succ_le G B (s + d) (by omega) a b h)

lemma partsHit_refine (P P' : Setoid (Fin n)) (hPP : ∀ a b, P.r a b → P'.r a b)
    (Z : Set (Fin n)) : partsHit P' Z ≤ partsHit P Z := by
  unfold partsHit
  have : Quotient.mk P' '' Z = (Quotient.map' id (fun a b h => hPP a b h)) '' (Quotient.mk P '' Z) := by
    rw [Set.image_image]; rfl
  rw [this]
  exact Set.ncard_image_le (Set.toFinite _)

lemma partsHit_mono (P : Setoid (Fin n)) {Z Z' : Set (Fin n)} (h : Z ⊆ Z') :
    partsHit P Z ≤ partsHit P Z' :=
  Set.ncard_le_ncard (Set.image_mono h) (Set.toFinite _)

lemma partsHit_union (P : Setoid (Fin n)) (Z Z' : Set (Fin n)) :
    partsHit P (Z ∪ Z') ≤ partsHit P Z + partsHit P Z' := by
  unfold partsHit
  rw [Set.image_union]
  exact Set.ncard_union_le _ _

lemma partsHit_le_ncard (P : Setoid (Fin n)) (Z : Set (Fin n)) : partsHit P Z ≤ Z.ncard :=
  Set.ncard_image_le (Set.toFinite _)

lemma ball_zero_subset (H : SimpleGraph (Fin n)) (u : Fin n) : ball H 0 u ⊆ {u} := by
  intro v hv
  simp only [ball, Set.mem_ofPred_eq, Nat.cast_zero, nonpos_iff_eq_zero,
    SimpleGraph.edist_eq_zero_iff] at hv
  exact hv.symm

lemma ball_succ_subset (H : SimpleGraph (Fin n)) (j : ℕ) (u : Fin n) :
    ball H (j + 1) u ⊆ ball H j u ∪ {v | ∃ w ∈ ball H j u, H.Adj w v} := by
  intro v hv
  simp only [ball, Set.mem_ofPred_eq] at hv
  have hne : H.edist u v ≠ ⊤ := ne_top_of_le_ne_top (by simp) hv
  obtain ⟨p, hp⟩ := (SimpleGraph.reachable_of_edist_ne_top hne).exists_walk_length_eq_edist
  have hlen : p.length ≤ j + 1 := by
    have : (p.length : ℕ∞) ≤ (j + 1 : ℕ) := hp ▸ hv
    exact_mod_cast this
  obtain ⟨q, hq⟩ : ∃ q : H.Walk v u, q = p.reverse := ⟨_, rfl⟩
  have hql : q.length = p.length := by rw [hq, SimpleGraph.Walk.length_reverse]
  cases q with
  | nil =>
    left
    simp [ball]
  | cons h q' =>
    right
    rename_i w
    refine ⟨w, ?_, h.symm⟩
    simp only [ball, Set.mem_ofPred_eq]
    rw [SimpleGraph.edist_comm]
    simp only [SimpleGraph.Walk.length_cons] at hql
    calc H.edist w u ≤ q'.length := SimpleGraph.edist_le q'
      _ ≤ (j : ℕ∞) := by exact_mod_cast (by omega : q'.length ≤ j)

variable (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
  (σ : Quotient (oneType G B) → Quotient (oneType G B) → Prop) (hσ : ∀ X Y, σ X Y → σ Y X)

lemma flip_adj_iff (x y : Fin n) :
    (flipBy G (oneType G B) σ hσ).Adj x y ↔
      x ≠ y ∧ (G.Adj x y ↔ ¬ σ (Quotient.mk _ x) (Quotient.mk _ y)) := Iff.rfl

lemma mk_one_of_rType (s : ℕ) (hs : 1 ≤ s) (a b : Fin n) (h : (rType G B s).r a b) :
    Quotient.mk (oneType G B) a = Quotient.mk (oneType G B) b := by
  apply Quotient.sound
  have := rType_le G B 1 le_rfl (s - 1) a b (by rw [show 1 + (s - 1) = s by omega]; exact h)
  exact this

lemma hit_transfer (s : ℕ) (hs : 1 ≤ s) (v v' : Fin n) (hvv : (rType G B (s + 1)).r v v')
    (w : Fin n) (hw : (flipBy G (oneType G B) σ hσ).Adj v w) :
    ∃ x, (flipBy G (oneType G B) σ hσ).Adj v' x ∧ (rType G B s).r w x := by
  obtain ⟨s0, rfl⟩ : ∃ s0, s = s0 + 1 := ⟨s - 1, by omega⟩
  have hQ : Quotient.mk (oneType G B) v = Quotient.mk (oneType G B) v' :=
    mk_one_of_rType G B (s0 + 1 + 1) (by omega) v v' hvv
  have hstep := hvv.2
  rw [flip_adj_iff] at hw
  have hQw : ∀ z, (rType G B (s0 + 1)).r w z →
      Quotient.mk (oneType G B) z = Quotient.mk (oneType G B) w :=
    fun z hz => (mk_one_of_rType G B (s0 + 1) (by omega) w z hz).symm
  have hwmem : w ∈ {z | (rType G B (s0 + 1)).r w z} \ {v} :=
    ⟨(rType G B (s0 + 1)).refl' w, fun h => hw.1 (Set.mem_singleton_iff.1 h).symm⟩
  by_cases hσw : σ (Quotient.mk _ v) (Quotient.mk _ w)
  · have hnadj : ¬ G.Adj v w := fun h => (hw.2.1 h) hσw
    have hnc : ¬ CompleteTo G v ({z | (rType G B (s0 + 1)).r w z} \ {v}) :=
      fun hc => hnadj (hc.2 w hwmem)
    have hnc' : ¬ CompleteTo G v' ({z | (rType G B (s0 + 1)).r w z} \ {v'}) :=
      fun hc => hnc ((hstep.1 w).2 hc)
    have : ∃ x ∈ {z | (rType G B (s0 + 1)).r w z} \ {v'}, ¬ G.Adj v' x := by
      by_contra hno
      apply hnc'
      refine ⟨fun h => h.2 rfl, fun x hx => ?_⟩
      by_contra hna
      exact hno ⟨x, hx, hna⟩
    obtain ⟨x, ⟨hxQ, hxv⟩, hna⟩ := this
    refine ⟨x, ?_, hxQ⟩
    rw [flip_adj_iff]
    refine ⟨fun e => hxv (Set.mem_singleton_iff.2 e.symm), ?_⟩
    rw [← hQ, hQw x hxQ]
    exact ⟨fun h => absurd h hna, fun h => absurd hσw h⟩
  · have hadj : G.Adj v w := hw.2.2 hσw
    have hna : ¬ AnticompleteTo G v ({z | (rType G B (s0 + 1)).r w z} \ {v}) :=
      fun ha => ha.2 w hwmem hadj
    have hna' : ¬ AnticompleteTo G v' ({z | (rType G B (s0 + 1)).r w z} \ {v'}) :=
      fun ha => hna ((hstep.2 w).2 ha)
    have : ∃ x ∈ {z | (rType G B (s0 + 1)).r w z} \ {v'}, G.Adj v' x := by
      by_contra hno
      apply hna'
      refine ⟨fun h => h.2 rfl, fun x hx ha => ?_⟩
      exact hno ⟨x, hx, ha⟩
    obtain ⟨x, ⟨hxQ, hxv⟩, ha⟩ := this
    refine ⟨x, ?_, hxQ⟩
    rw [flip_adj_iff]
    refine ⟨fun e => hxv (Set.mem_singleton_iff.2 e.symm), ?_⟩
    rw [← hQ, hQw x hxQ]
    exact ⟨fun _ => hσw, fun _ => ha⟩

lemma nbr_bound (r m : ℕ) (hm : MismatchLE G (oneType G B) (rType G B (r + 1)) σ m)
    (s : ℕ) (hs : 1 ≤ s) (hsr : s ≤ r) (Z : Set (Fin n)) :
    partsHit (rType G B s) {w | ∃ v ∈ Z, (flipBy G (oneType G B) σ hσ).Adj v w} ≤
      m * partsHit (rType G B (s + 1)) Z := by
  classical
  set H := flipBy G (oneType G B) σ hσ with hH
  let Hf : Fin n → Finset (Quotient (rType G B s)) := fun v =>
    (univ.filter (fun w => H.Adj v w)).image (Quotient.mk _)
  have hHf : ∀ v, (Hf v).card ≤ m := by
    intro v
    let D : Set (Fin n) := symmDiff (G.neighborSet v)
      {w | σ (Quotient.mk (oneType G B) v) (Quotient.mk (oneType G B) w)}
    calc (Hf v).card ≤ partsHit (rType G B s) D := by
          unfold partsHit
          rw [← Set.ncard_coe_finset, coe_image]
          apply Set.ncard_le_ncard _ (Set.toFinite _)
          apply Set.image_mono
          intro w hw
          rw [coe_filter, Set.mem_ofPred_eq] at hw
          obtain ⟨_, hiff⟩ := (flip_adj_iff G B σ hσ v w).1 hw.2
          simp only [D, Set.mem_symmDiff, SimpleGraph.mem_neighborSet, Set.mem_ofPred_eq]
          by_cases hs' : σ (Quotient.mk (oneType G B) v) (Quotient.mk (oneType G B) w)
          · right; exact ⟨hs', fun h => (hiff.1 h) hs'⟩
          · left; exact ⟨hiff.2 hs', hs'⟩
      _ ≤ partsHit (rType G B (r + 1)) D := by
          apply partsHit_refine
          intro a b h
          exact rType_le G B s hs (r + 1 - s) a b (by rw [show s + (r + 1 - s) = r + 1 by omega]; exact h)
      _ ≤ m := hm v
  have hZt : ∀ (Y : Set (Fin n)), Y.toFinset = univ.filter (· ∈ Y) := by
    intro Y; ext; simp
  unfold partsHit
  have e1 : Quotient.mk (rType G B s) '' {w | ∃ v ∈ Z, H.Adj v w} ⊆
      (((univ.filter (· ∈ Z)).image (Quotient.mk (rType G B (s + 1)))).biUnion
        (fun c => Hf c.out) : Set _) := by
    rintro c ⟨w, ⟨v, hvZ, hvw⟩, rfl⟩
    have hout : (rType G B (s + 1)).r v (Quotient.mk (rType G B (s + 1)) v).out :=
      (rType G B (s + 1)).symm' (Quotient.mk_out v)
    obtain ⟨x, hx, hwx⟩ := hit_transfer G B σ hσ s hs v _ hout w hvw
    rw [mem_coe, mem_biUnion]
    refine ⟨Quotient.mk _ v, mem_image.2 ⟨v, by simpa using hvZ, rfl⟩, ?_⟩
    rw [mem_image]
    exact ⟨x, by rw [mem_filter]; exact ⟨mem_univ _, hx⟩, (Quotient.sound hwx).symm⟩
  calc (Quotient.mk (rType G B s) '' {w | ∃ v ∈ Z, H.Adj v w}).ncard
      ≤ (((univ.filter (· ∈ Z)).image (Quotient.mk (rType G B (s + 1)))).biUnion
          (fun c => Hf c.out)).card := by
        rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard e1 (Set.toFinite _)
    _ ≤ ∑ c ∈ (univ.filter (· ∈ Z)).image (Quotient.mk (rType G B (s + 1))), (Hf c.out).card :=
        card_biUnion_le
    _ ≤ ∑ c ∈ (univ.filter (· ∈ Z)).image (Quotient.mk (rType G B (s + 1))), m :=
        sum_le_sum (fun c _ => hHf _)
    _ = m * (Quotient.mk (rType G B (s + 1)) '' Z).ncard := by
        rw [sum_const, smul_eq_mul, mul_comm]
        congr 1
        rw [← Set.ncard_coe_finset, coe_image, coe_filter]
        congr 1
        ext; simp

end

theorem lemma_8_1' (r : ℕ) (hr : 1 ≤ r) {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (σ : Quotient (oneType G B) → Quotient (oneType G B) → Prop) (hσ : ∀ X Y, σ X Y → σ Y X) (m : ℕ)
    (hm : MismatchLE G (oneType G B) (rType G B (r + 1)) σ m) (u : Fin n) :
    partsHit (oneType G B) (ball (flipBy G (oneType G B) σ hσ) r u) ≤ (m + 1) ^ r := by
  set H := flipBy G (oneType G B) σ hσ with hH
  have key : ∀ j, j ≤ r → partsHit (rType G B (r + 1 - j)) (ball H j u) ≤ (m + 1) ^ j := by
    intro j
    induction j with
    | zero =>
      intro _
      calc partsHit (rType G B (r + 1 - 0)) (ball H 0 u) ≤ (ball H 0 u).ncard :=
            partsHit_le_ncard _ _
        _ ≤ ({u} : Set (Fin n)).ncard := Set.ncard_le_ncard (ball_zero_subset H u) (Set.toFinite _)
        _ = (m + 1) ^ 0 := by simp
    | succ j ih =>
      intro hj
      have ih' := ih (by omega)
      have e1 : r + 1 - j = (r - j) + 1 := by omega
      have e2 : r + 1 - (j + 1) = r - j := by omega
      rw [e1] at ih'
      rw [e2]
      calc partsHit (rType G B (r - j)) (ball H (j + 1) u)
          ≤ partsHit (rType G B (r - j)) (ball H j u ∪ {v | ∃ w ∈ ball H j u, H.Adj w v}) :=
            partsHit_mono _ (ball_succ_subset H j u)
        _ ≤ partsHit (rType G B (r - j)) (ball H j u) +
              partsHit (rType G B (r - j)) {v | ∃ w ∈ ball H j u, H.Adj w v} :=
            partsHit_union _ _ _
        _ ≤ partsHit (rType G B (r - j + 1)) (ball H j u) +
              m * partsHit (rType G B (r - j + 1)) (ball H j u) := by
            apply add_le_add
            · exact partsHit_refine _ _ (fun a b h => rType_succ_le G B (r - j) (by omega) a b h) _
            · exact nbr_bound G B σ hσ r m hm (r - j) (by omega) (by omega) _
        _ = (m + 1) * partsHit (rType G B (r - j + 1)) (ball H j u) := by ring
        _ ≤ (m + 1) * (m + 1) ^ j := Nat.mul_le_mul_left _ ih'
        _ = (m + 1) ^ (j + 1) := by ring
  have := key r le_rfl
  rw [show r + 1 - r = 1 by omega] at this
  exact this

end MonDepMW

open MonDepMW in
theorem solution (r : ℕ) (hr : 1 ≤ r) {n : ℕ} (G : SimpleGraph (Fin n)) (B : Finset (Fin n))
    (σ : Quotient (oneType G B) → Quotient (oneType G B) → Prop) (hσ : ∀ X Y, σ X Y → σ Y X) (m : ℕ)
    (hm : MismatchLE G (oneType G B) (rType G B (r + 1)) σ m) (u : Fin n) :
    partsHit (oneType G B) (ball (flipBy G (oneType G B) σ hσ) r u) ≤ (m + 1) ^ r :=
  lemma_8_1' r hr G B σ hσ m hm u

#print axioms solution
