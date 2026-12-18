-- Prove2me | solution 1 for LindbladShallow.lemma_5_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:34:35.594283+00:00
-- url     : https://prove2.me/submissions/f75a91ad-67b9-4a4d-b46d-c65da85cedca

import Mathlib
import Definitions.hex_06.hex_db.Def_LindbladShallow_routing

open scoped Matrix

open LindbladShallow

namespace L58

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- permutation-type matrix of a map on basis states -/
noncomputable def permM (f : (W → Bool) → (W → Bool)) : Matrix (W → Bool) (W → Bool) ℂ :=
  Matrix.of fun σ' σ => if σ' = f σ then 1 else 0

theorem permM_mul (g f : (W → Bool) → (W → Bool)) : permM g * permM f = permM (g ∘ f) := by
  ext σ' σ
  simp only [Matrix.mul_apply, permM, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Function.comp_apply]

theorem permM_id : permM (id : (W → Bool) → (W → Bool)) = 1 := by
  ext σ' σ
  simp [permM, Matrix.one_apply]

/-- the CNOT map with control `a` and target `b` -/
def cnotF (a b : W) (σ : W → Bool) : W → Bool := Function.update σ b (xor (σ a) (σ b))

/-- the wire swap -/
def swapF (a b : W) (σ : W → Bool) : W → Bool := σ ∘ Equiv.swap a b

theorem bitIdx_xor (x y : Bool) : bitIdx (xor x y) = bitIdx x + bitIdx y := by
  cases x <;> cases y <;> decide

theorem bitIdx_inj {x y : Bool} (h : bitIdx x = bitIdx y) : x = y := by
  cases x <;> cases y <;> simp_all [bitIdx]

theorem twoOn_cx (a b : W) (hab : a ≠ b) : twoOn cxMat a b = permM (cnotF a b) := by
  ext σ' σ
  simp only [twoOn, permM, cxMat, Matrix.of_apply]
  by_cases h : σ' = cnotF a b σ
  · rw [if_pos h]
    unfold cnotF at h
    have h1 : ∀ v, v ≠ a → v ≠ b → σ' v = σ v := by
      intro v _ hvb; rw [h, Function.update_of_ne hvb]
    rw [if_pos h1]
    have ha : σ' a = σ a := by rw [h, Function.update_of_ne hab]
    have hb : σ' b = xor (σ a) (σ b) := by rw [h, Function.update_self]
    rw [if_pos]
    rw [ha, hb, bitIdx_xor]
  · rw [if_neg h]
    unfold cnotF at h
    split_ifs with h1 h2
    · exfalso
      apply h
      simp only [Prod.mk.injEq] at h2
      obtain ⟨h2a, h2b⟩ := h2
      funext v
      by_cases hvb : v = b
      · subst hvb
        rw [Function.update_self]
        apply bitIdx_inj
        rw [h2b, bitIdx_xor]
      · rw [Function.update_of_ne hvb]
        by_cases hva : v = a
        · subst hva; exact bitIdx_inj h2a
        · exact h1 v hva hvb
    · rfl
    · rfl

theorem cnot3_eq_swap (a b : W) (hab : a ≠ b) :
    cnotF a b ∘ cnotF b a ∘ cnotF a b = swapF a b := by
  funext σ v
  simp only [Function.comp_apply, cnotF, swapF]
  by_cases hva : v = a
  · subst hva
    rw [Equiv.swap_apply_left]
    simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm]
    cases σ v <;> cases σ b <;> rfl
  · by_cases hvb : v = b
    · subst hvb
      rw [Equiv.swap_apply_right]
      simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm]
      cases σ a <;> cases σ v <;> rfl
    · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]
      simp only [Function.update_of_ne hva, Function.update_of_ne hvb]

theorem swapF_swapF (a b : W) (σ : W → Bool) : swapF a b (swapF a b σ) = σ := by
  funext v; simp [swapF]

theorem permM_swap_mul (a b : W) (M : Matrix (W → Bool) (W → Bool) ℂ) :
    permM (swapF a b) * M = Matrix.of fun σ' τ => M (swapF a b σ') τ := by
  ext σ' τ
  simp only [Matrix.mul_apply, permM, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (swapF a b σ')]
  · rw [if_pos (swapF_swapF a b σ').symm]
  · intro ρ _ hρ
    rw [if_neg]
    intro h
    apply hρ
    rw [h, swapF_swapF]
  · simp

theorem mul_permM (f : (W → Bool) → (W → Bool)) (M : Matrix (W → Bool) (W → Bool) ℂ) :
    M * permM f = Matrix.of fun ρ σ => M ρ (f σ) := by
  ext ρ σ
  simp only [Matrix.mul_apply, permM, Matrix.of_apply, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem conj_twoOn (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (p a b : W)
    (hpa : p ≠ a) (hpb : p ≠ b) (hab : a ≠ b) :
    permM (swapF a b) * twoOn U p b * permM (swapF a b) = twoOn U p a := by
  rw [permM_swap_mul, mul_permM]
  ext σ' σ
  simp only [Matrix.of_apply, twoOn, swapF, Function.comp_apply]
  rw [Equiv.swap_apply_of_ne_of_ne hpa hpb, Equiv.swap_apply_right]
  have hiff : (∀ v, v ≠ p → v ≠ b → σ' (Equiv.swap a b v) = σ (Equiv.swap a b v)) ↔
      (∀ v, v ≠ p → v ≠ a → σ' v = σ v) := by
    constructor
    · intro h v hvp hva
      have := h (Equiv.swap a b v)
      rw [Equiv.swap_apply_self] at this
      apply this
      · intro h'
        apply hvp
        have := congrArg (Equiv.swap a b) h'
        rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hpa hpb] at this
        exact this
      · intro h'
        apply hva
        have := congrArg (Equiv.swap a b) h'
        rw [Equiv.swap_apply_self, Equiv.swap_apply_right] at this
        exact this
    · intro h v hvp hvb
      apply h
      · intro h'
        apply hvp
        have := congrArg (Equiv.swap a b) h'
        rw [Equiv.swap_apply_self, Equiv.swap_apply_of_ne_of_ne hpa hpb] at this
        exact this
      · intro h'
        apply hvb
        have := congrArg (Equiv.swap a b) h'
        rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at this
        exact this
  simp only [hiff]
  split_ifs <;> rfl

theorem foldl_eq {n : Type*} [Fintype n] [DecidableEq n] (l : List (Matrix n n ℂ))
    (init : Matrix n n ℂ) : l.foldl (fun acc A => A * acc) init = orderedProd l * init := by
  induction l generalizing init with
  | nil => simp [orderedProd]
  | cons A l ih =>
    simp only [List.foldl_cons]
    rw [ih (A * init)]
    have h2 : orderedProd (A :: l) = orderedProd l * A := by
      show (A :: l).foldl (fun acc A => A * acc) 1 = orderedProd l * A
      rw [List.foldl_cons, ih, Matrix.mul_one]
    rw [h2, Matrix.mul_assoc]

theorem orderedProd_append {n : Type*} [Fintype n] [DecidableEq n] (l1 l2 : List (Matrix n n ℂ)) :
    orderedProd (l1 ++ l2) = orderedProd l2 * orderedProd l1 := by
  unfold orderedProd
  rw [List.foldl_append, foldl_eq l2]
  rfl

variable {D : ℕ}

theorem hostU_append (Hs : Finset (Fin D → ℤ)) (l1 l2 : List (HGate D)) :
    hostU Hs (l1 ++ l2) = hostU Hs l2 * hostU Hs l1 := by
  unfold hostU
  rw [List.map_append, orderedProd_append]

theorem hostU_nil (Hs : Finset (Fin D → ℤ)) : hostU Hs [] = 1 := by
  simp [hostU, orderedProd]

theorem hostU_single (Hs : Finset (Fin D → ℤ)) (g : HGate D) : hostU Hs [g] = HGate.mat Hs g := by
  simp [hostU, orderedProd]

theorem mat_two (Hs : Finset (Fin D → ℤ)) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p q : Fin D → ℤ) (hp : p ∈ Hs) (hq : q ∈ Hs) :
    HGate.mat Hs (.two U p q) = twoOn U (⟨p, hp⟩ : {x // x ∈ Hs}) ⟨q, hq⟩ := by
  simp only [HGate.mat]
  rw [dif_pos ⟨hp, hq⟩]

/-- three CNOTs implementing a SWAP -/
def swap3 (a b : Fin D → ℤ) : List (HGate D) := [.two cxMat a b, .two cxMat b a, .two cxMat a b]

theorem hostU_swap3 (Hs : Finset (Fin D → ℤ)) (a b : Fin D → ℤ) (ha : a ∈ Hs) (hb : b ∈ Hs)
    (hab : a ≠ b) :
    hostU Hs (swap3 a b) = permM (swapF (⟨a, ha⟩ : {x // x ∈ Hs}) ⟨b, hb⟩) := by
  have hab' : (⟨a, ha⟩ : {x // x ∈ Hs}) ≠ ⟨b, hb⟩ := fun h => hab (congrArg Subtype.val h)
  simp only [hostU, swap3, List.map_cons, List.map_nil, orderedProd, List.foldl_cons, List.foldl_nil]
  rw [mat_two Hs _ a b ha hb, mat_two Hs _ b a hb ha, twoOn_cx _ _ hab', twoOn_cx _ _ hab'.symm,
    Matrix.mul_one, permM_mul, permM_mul, ← cnot3_eq_swap _ _ hab']

/-- the forward swap network moving the content of the last wire of `l` to its first wire -/
def fwd : List (Fin D → ℤ) → List (HGate D)
  | x0 :: x1 :: rest => fwd (x1 :: rest) ++ swap3 x1 x0
  | _ => []

theorem fwd_length : ∀ l : List (Fin D → ℤ), (fwd l).length = 3 * (l.length - 1)
  | [] => rfl
  | [_] => rfl
  | x0 :: x1 :: rest => by
    rw [fwd, List.length_append, fwd_length (x1 :: rest)]
    simp [swap3]
    ring

theorem conj_route (Hs : Finset (Fin D → ℤ)) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (p : Fin D → ℤ) (hp : p ∈ Hs) :
    ∀ (rest : List (Fin D → ℤ)) (x0 : Fin D → ℤ), (∀ x ∈ x0 :: rest, x ∈ Hs) → p ∉ x0 :: rest →
      (x0 :: rest).IsChain (fun x y => x ≠ y) →
      hostU Hs (fwd (x0 :: rest)).reverse * HGate.mat Hs (.two U p x0) * hostU Hs (fwd (x0 :: rest)) =
        HGate.mat Hs (.two U p ((x0 :: rest).getLast (List.cons_ne_nil _ _))) := by
  intro rest
  induction rest with
  | nil =>
    intro x0 _ _ _
    simp [fwd, hostU_nil]
  | cons x1 rest' ih =>
    intro x0 hmem hp' hchain
    have hx0 : x0 ∈ Hs := hmem x0 (by simp)
    have hx1 : x1 ∈ Hs := hmem x1 (by simp)
    have hpx0 : p ≠ x0 := fun h => hp' (by rw [h]; simp)
    have hpx1 : p ≠ x1 := fun h => hp' (by rw [h]; simp)
    rw [List.isChain_cons_cons] at hchain
    have hx01 : x0 ≠ x1 := hchain.1
    have hrev : (fwd (x0 :: x1 :: rest')).reverse = swap3 x1 x0 ++ (fwd (x1 :: rest')).reverse := by
      simp [fwd, swap3]
    rw [hrev, fwd, hostU_append, hostU_append, hostU_swap3 Hs x1 x0 hx1 hx0 hx01.symm]
    have hstep : permM (swapF (⟨x1, hx1⟩ : {x // x ∈ Hs}) ⟨x0, hx0⟩) * HGate.mat Hs (.two U p x0) *
        permM (swapF (⟨x1, hx1⟩ : {x // x ∈ Hs}) ⟨x0, hx0⟩) = HGate.mat Hs (.two U p x1) := by
      rw [mat_two Hs U p x0 hp hx0, mat_two Hs U p x1 hp hx1]
      apply conj_twoOn
      · exact fun h => hpx1 (congrArg Subtype.val h)
      · exact fun h => hpx0 (congrArg Subtype.val h)
      · exact fun h => hx01 (congrArg Subtype.val h).symm
    have ih' := ih x1 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
      (fun h => hp' (List.mem_cons_of_mem _ h)) hchain.2
    calc hostU Hs (fwd (x1 :: rest')).reverse * permM (swapF (⟨x1, hx1⟩ : {x // x ∈ Hs}) ⟨x0, hx0⟩) *
          HGate.mat Hs (.two U p x0) *
          (permM (swapF (⟨x1, hx1⟩ : {x // x ∈ Hs}) ⟨x0, hx0⟩) * hostU Hs (fwd (x1 :: rest')))
        = hostU Hs (fwd (x1 :: rest')).reverse * (permM (swapF (⟨x1, hx1⟩ : {x // x ∈ Hs}) ⟨x0, hx0⟩) *
          HGate.mat Hs (.two U p x0) * permM (swapF (⟨x1, hx1⟩ : {x // x ∈ Hs}) ⟨x0, hx0⟩)) *
          hostU Hs (fwd (x1 :: rest')) := by
          simp only [Matrix.mul_assoc]
      _ = hostU Hs (fwd (x1 :: rest')).reverse * HGate.mat Hs (.two U p x1) *
          hostU Hs (fwd (x1 :: rest')) := by rw [hstep]
      _ = _ := by rw [ih']; simp

theorem l1dist_comm (p q : Fin D → ℤ) : l1dist p q = l1dist q p := by
  unfold l1dist
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← Int.natAbs_neg, neg_sub]

theorem grid_adj {p q : Fin D → ℤ} (h : (gridGraph D).Adj p q) : p ≠ q ∧ l1dist p q = 1 := by
  rw [gridGraph, SimpleGraph.fromRel_adj] at h
  obtain ⟨hne, h1 | h1⟩ := h
  · exact ⟨hne, h1⟩
  · exact ⟨hne, by rw [l1dist_comm]; exact h1⟩

theorem exists_route (Hs : Finset (Fin D → ℤ))
    (hconn : ((gridGraph D).induce (Hs : Set (Fin D → ℤ))).Preconnected)
    (p q : Fin D → ℤ) (hp : p ∈ Hs) (hq : q ∈ Hs) (hpq : p ≠ q) :
    ∃ (x0 : Fin D → ℤ) (rest : List (Fin D → ℤ)),
      (∀ x ∈ x0 :: rest, x ∈ Hs) ∧ p ∉ x0 :: rest ∧
      (x0 :: rest).IsChain (fun x y => x ≠ y ∧ l1dist x y = 1) ∧
      p ≠ x0 ∧ l1dist p x0 = 1 ∧
      (x0 :: rest).getLast (List.cons_ne_nil _ _) = q ∧
      (x0 :: rest).length ≤ Hs.card := by
  obtain ⟨w⟩ := hconn ⟨p, Finset.mem_coe.mpr hp⟩ ⟨q, Finset.mem_coe.mpr hq⟩
  set w' := w.bypass with hw'
  have hpath : w'.IsPath := w.bypass_isPath
  have hsupp := w'.support_eq_cons
  have hnodup := hpath.support_nodup
  have hchain := w'.isChain_adj_support
  have hlast := w'.getLast_support
  set t := w'.support.tail with ht
  have hne : t ≠ [] := by
    intro h
    rw [h] at hsupp
    have : w'.support.getLast (SimpleGraph.Walk.support_ne_nil w') =
        (⟨p, Finset.mem_coe.mpr hp⟩ : (Hs : Set (Fin D → ℤ))) := by
      simp only [hsupp, List.getLast_singleton]
    rw [hlast] at this
    exact hpq (congrArg Subtype.val this).symm
  obtain ⟨y0, ys, hys⟩ := List.exists_cons_of_ne_nil hne
  rw [hys] at hsupp
  rw [hsupp] at hnodup hchain
  refine ⟨y0.val, ys.map Subtype.val, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rw [← List.map_cons] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_coe.mp z.2
  · intro hx
    rw [← List.map_cons] at hx
    obtain ⟨z, hz, hzp⟩ := List.mem_map.mp hx
    have : z = ⟨p, Finset.mem_coe.mpr hp⟩ := Subtype.ext hzp
    rw [this] at hz
    exact (List.nodup_cons.mp hnodup).1 hz
  · rw [← List.map_cons, List.isChain_map]
    rw [List.isChain_cons] at hchain
    refine List.IsChain.imp (fun a b hab => ?_) hchain.2
    exact grid_adj (SimpleGraph.induce_adj.mp hab)
  · rw [List.isChain_cons_cons] at hchain
    exact (grid_adj (SimpleGraph.induce_adj.mp hchain.1)).1
  · rw [List.isChain_cons_cons] at hchain
    exact (grid_adj (SimpleGraph.induce_adj.mp hchain.1)).2
  · show ((y0 :: ys).map Subtype.val).getLast (by simp) = q
    rw [List.getLast_map]
    have h1 : w'.support.getLast (SimpleGraph.Walk.support_ne_nil w') =
        (y0 :: ys).getLast (List.cons_ne_nil _ _) := by
      simp only [hsupp]
      rw [List.getLast_cons]
    rw [← h1, hlast]
  · rw [← List.map_cons]
    have hnd : ((y0 :: ys).map Subtype.val).Nodup :=
      (List.nodup_cons.mp hnodup).2.map Subtype.val_injective
    rw [← List.toFinset_card_of_nodup hnd]
    apply Finset.card_le_card
    intro x hx
    rw [List.mem_toFinset] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact Finset.mem_coe.mp z.2

theorem fwd_mem (Hs : Finset (Fin D → ℤ)) : ∀ (l : List (Fin D → ℤ)) (g' : HGate D), g' ∈ fwd l →
    l.IsChain (fun x y => x ≠ y ∧ l1dist x y = 1) → (∀ x ∈ l, x ∈ Hs) →
    ∃ a b, g' = .two cxMat a b ∧ a ∈ Hs ∧ b ∈ Hs ∧ a ≠ b ∧ l1dist a b = 1
  | [], g', h, _, _ => by simp [fwd] at h
  | [_], g', h, _, _ => by simp [fwd] at h
  | x0 :: x1 :: rest, g', h, hchain, hmem => by
    rw [fwd, List.mem_append] at h
    rw [List.isChain_cons_cons] at hchain
    rcases h with h | h
    · exact fwd_mem Hs (x1 :: rest) g' h hchain.2 (fun x hx => hmem x (List.mem_cons_of_mem _ hx))
    · have hx0 : x0 ∈ Hs := hmem x0 (by simp)
      have hx1 : x1 ∈ Hs := hmem x1 (by simp)
      simp only [swap3, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl
      · exact ⟨x1, x0, rfl, hx1, hx0, hchain.1.1.symm, by rw [l1dist_comm]; exact hchain.1.2⟩
      · exact ⟨x0, x1, rfl, hx0, hx1, hchain.1.1, hchain.1.2⟩
      · exact ⟨x1, x0, rfl, hx1, hx0, hchain.1.1.symm, by rw [l1dist_comm]; exact hchain.1.2⟩

/-- the properties required of the replacement block of a gate -/
def BlockOK (Hs : Finset (Fin D → ℤ)) (g : HGate D) (blk : List (List (HGate D))) : Prop :=
  hostU Hs blk.flatten = hostU Hs [g] ∧
  (∀ L ∈ blk, ∀ g' ∈ L,
    (∀ p ∈ g'.wires, p ∈ Hs) ∧
    (∀ U p q, g' = .two U p q → p ≠ q ∧ l1dist p q = 1) ∧
    ((∃ p q, g' = .two cxMat p q) ∨
      (∃ U p, g = .one U p ∧ ∃ p', g' = .one U p') ∨
      (∃ U p q, g = .two U p q ∧ ∃ p' q', g' = .two U p' q'))) ∧
  (∀ L ∈ blk, L.Pairwise fun g g' => ∀ p ∈ g.wires, p ∉ g'.wires) ∧
  (blk.map List.length).sum ≤ 6 * Hs.card + 1 ∧
  blk.length ≤ 6 * Hs.card + 1

theorem flatten_singletons (l : List (HGate D)) : (l.map fun g => [g]).flatten = l := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem sum_length_singletons (l : List (HGate D)) :
    ((l.map fun g => [g]).map List.length).sum = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, List.length_nil, ih]
    omega

theorem block_exists (Hs : Finset (Fin D → ℤ))
    (hconn : ((gridGraph D).induce (Hs : Set (Fin D → ℤ))).Preconnected) (g : HGate D) :
    ∃ blk, (∀ p ∈ g.wires, p ∈ Hs) → (∀ U p q, g = .two U p q → p ≠ q) → BlockOK Hs g blk := by
  cases g with
  | one U p =>
    refine ⟨[[.one U p]], fun hw _ => ?_⟩
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro L hL g' hg'
      simp only [List.mem_singleton] at hL
      subst hL
      simp only [List.mem_singleton] at hg'
      subst hg'
      exact ⟨hw, fun U' p' q' h => by simp at h, Or.inr (Or.inl ⟨U, p, rfl, p, rfl⟩)⟩
    · intro L hL
      simp only [List.mem_singleton] at hL
      subst hL
      exact List.pairwise_singleton _ _
    · simp
    · simp
  | two U p q =>
    by_cases hw : (∀ x ∈ (HGate.two U p q).wires, x ∈ Hs)
    · by_cases hd : p ≠ q
      · have hp : p ∈ Hs := hw p (by simp [HGate.wires])
        have hq : q ∈ Hs := hw q (by simp [HGate.wires])
        obtain ⟨x0, rest, hmem, hpnot, hchain, hpx0, hdx0, hlast, hlen⟩ :=
          exists_route Hs hconn p q hp hq hd
        have hx0 : x0 ∈ Hs := hmem x0 (by simp)
        let gates : List (HGate D) := fwd (x0 :: rest) ++ [.two U p x0] ++ (fwd (x0 :: rest)).reverse
        refine ⟨gates.map fun g => [g], fun _ _ => ?_⟩
        refine ⟨?_, ?_, ?_, ?_, ?_⟩
        · rw [flatten_singletons]
          simp only [gates]
          rw [hostU_append, hostU_append, hostU_single, hostU_single, ← Matrix.mul_assoc]
          rw [conj_route Hs U p hp rest x0 hmem hpnot (hchain.imp (fun a b h => h.1)), hlast]
        · intro L hL g' hg'
          obtain ⟨g'', hg'', rfl⟩ := List.mem_map.mp hL
          rw [List.mem_singleton] at hg'
          rw [hg']
          simp only [gates, List.mem_append, List.mem_reverse, List.mem_singleton] at hg''
          have hcx : g'' ∈ fwd (x0 :: rest) → (∀ p ∈ g''.wires, p ∈ Hs) ∧
              (∀ U p q, g'' = .two U p q → p ≠ q ∧ l1dist p q = 1) ∧
              ((∃ p q, g'' = .two cxMat p q) ∨
                (∃ U' p', HGate.two U p q = .one U' p' ∧ ∃ p'', g'' = .one U' p'') ∨
                (∃ U' p' q', HGate.two U p q = .two U' p' q' ∧ ∃ p'' q'', g'' = .two U' p'' q'')) := by
            intro h
            obtain ⟨a, b, rfl, ha, hb, hab, hdab⟩ := fwd_mem Hs (x0 :: rest) g'' h hchain hmem
            refine ⟨?_, ?_, Or.inl ⟨a, b, rfl⟩⟩
            · intro x hx
              simp only [HGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact ha
              · exact hb
            · intro U' p' q' h'
              simp only [HGate.two.injEq] at h'
              obtain ⟨_, rfl, rfl⟩ := h'
              exact ⟨hab, hdab⟩
          rcases hg'' with (h | h) | h
          · exact hcx h
          · subst h
            refine ⟨?_, ?_, Or.inr (Or.inr ⟨U, p, q, rfl, p, x0, rfl⟩)⟩
            · intro x hx
              simp only [HGate.wires, List.mem_cons, List.not_mem_nil, or_false] at hx
              rcases hx with rfl | rfl
              · exact hp
              · exact hx0
            · intro U' p' q' h'
              simp only [HGate.two.injEq] at h'
              obtain ⟨_, rfl, rfl⟩ := h'
              exact ⟨hpx0, hdx0⟩
          · exact hcx h
        · intro L hL
          obtain ⟨g'', _, rfl⟩ := List.mem_map.mp hL
          exact List.pairwise_singleton _ _
        · rw [sum_length_singletons]
          simp only [gates, List.length_append, List.length_reverse, List.length_singleton,
            fwd_length]
          have : (x0 :: rest).length - 1 ≤ Hs.card := by omega
          omega
        · rw [List.length_map]
          simp only [gates, List.length_append, List.length_reverse, List.length_singleton,
            fwd_length]
          have : (x0 :: rest).length - 1 ≤ Hs.card := by omega
          omega
      · exact ⟨[], fun _ h => absurd (h U p q rfl) hd⟩
    · exact ⟨[], fun h => absurd h hw⟩

end L58

/-- **Lemma 5.8** (Routing and restoration of qubit positions; arXiv:2610.05362, held version
sha256 8f4637ef…, p.48). A circuit of `g` one- and two-qubit gates on a connected `H`-qubit host
has a nearest-neighbour implementation with at most `(6H + 1)g` gates and depth. Every replacement
restores all homes and equals the original gate tensored with identity on the remaining wires,
including entangled spectators.

**Formalization Note** The host is a finite set of positions of `ℤ^D`, one qubit each, connected in
the grid graph (ℓ¹ adjacency). The implementation is a list of `g` blocks, block `i` replacing gate
`i`; a block is a list of layers of gates on disjoint wires. Its gates are CNOTs and copies of the
original gate `i` (one-qubit, or two-qubit on an adjacent ordered pair). "Restores all homes and
equals the original gate tensored with identity" is the full-space operator identity
`U(block i) = U(gate i)` on the host register. -/
theorem solution {D : ℕ} (Hs : Finset (Fin D → ℤ))
    (hconn : ((gridGraph D).induce (Hs : Set (Fin D → ℤ))).Preconnected)
    (gs : List (HGate D)) (hpos : ∀ g ∈ gs, ∀ p ∈ g.wires, p ∈ Hs)
    (hdist : ∀ g ∈ gs, ∀ U p q, g = .two U p q → p ≠ q) :
    ∃ blocks : List (List (List (HGate D))),
      blocks.length = gs.length ∧
      (∀ (i : ℕ) (hi : i < blocks.length) (hg : i < gs.length),
        hostU Hs (blocks.get ⟨i, hi⟩).flatten = hostU Hs [gs.get ⟨i, hg⟩] ∧
        ∀ L ∈ blocks.get ⟨i, hi⟩, ∀ g' ∈ L,
          (∀ p ∈ g'.wires, p ∈ Hs) ∧
          (∀ U p q, g' = .two U p q → p ≠ q ∧ l1dist p q = 1) ∧
          ((∃ p q, g' = .two cxMat p q) ∨
            (∃ U p, gs.get ⟨i, hg⟩ = .one U p ∧ ∃ p', g' = .one U p') ∨
            (∃ U p q, gs.get ⟨i, hg⟩ = .two U p q ∧ ∃ p' q', g' = .two U p' q'))) ∧
      (∀ blk ∈ blocks, ∀ L ∈ blk, L.Pairwise fun g g' => ∀ p ∈ g.wires, p ∉ g'.wires) ∧
      ((blocks.map fun blk => (blk.map List.length).sum).sum ≤ (6 * Hs.card + 1) * gs.length) ∧
      ((blocks.map List.length).sum ≤ (6 * Hs.card + 1) * gs.length) := by
  have hb := fun g => L58.block_exists Hs hconn g
  choose f hf using hb
  have hok : ∀ g ∈ gs, L58.BlockOK Hs g (f g) := fun g hg => hf g (hpos g hg) (hdist g hg)
  refine ⟨gs.map f, by simp, ?_, ?_, ?_, ?_⟩
  · intro i hi hg
    have hget : (gs.map f).get ⟨i, hi⟩ = f (gs.get ⟨i, hg⟩) := by simp
    rw [hget]
    have h := hok (gs.get ⟨i, hg⟩) (List.get_mem _ _)
    exact ⟨h.1, h.2.1⟩
  · intro blk hblk
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hblk
    exact (hok g hg).2.2.1
  · have : ∀ x ∈ (gs.map f).map (fun blk => (blk.map List.length).sum), x ≤ 6 * Hs.card + 1 := by
      intro x hx
      rw [List.map_map] at hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact (hok g hg).2.2.2.1
    have h2 := List.sum_le_card_nsmul _ _ this
    simp only [List.length_map, smul_eq_mul] at h2
    rw [mul_comm]; exact h2
  · have : ∀ x ∈ (gs.map f).map List.length, x ≤ 6 * Hs.card + 1 := by
      intro x hx
      rw [List.map_map] at hx
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
      exact (hok g hg).2.2.2.2
    have h2 := List.sum_le_card_nsmul _ _ this
    simp only [List.length_map, smul_eq_mul] at h2
    rw [mul_comm]; exact h2
