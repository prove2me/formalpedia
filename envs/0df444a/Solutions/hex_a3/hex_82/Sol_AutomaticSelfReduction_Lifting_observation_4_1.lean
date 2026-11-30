-- Prove2me | solution 1 for AutomaticSelfReduction.Lifting.observation_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:47:29.462377+00:00
-- url     : https://prove2.me/submissions/db9940f7-fe7e-40c1-8277-aac11b8ca8b1

import Definitions.hex_37.hex_4d.Def_AutomaticSelfReduction_Lifting_Problem
namespace SWPObs
open AutomaticSelfReduction.Lifting
variable {L : Type*} [DecidableEq L]
theorem dist_eq_sum_of_subset (X Y : Multiset L) (s : Finset L) (hs : (X + Y).toFinset ⊆ s) :
    multisetDist X Y = (∑ ℓ ∈ s, Int.natAbs ((X.count ℓ : ℤ) - (Y.count ℓ : ℤ))) / 2 := by
  unfold multisetDist
  congr 1
  apply Finset.sum_subset hs
  intro x _ hx
  have h1 : X.count x = 0 := by
    rw [Multiset.count_eq_zero]; intro h; exact hx (by simp [h])
  have h2 : Y.count x = 0 := by
    rw [Multiset.count_eq_zero]; intro h; exact hx (by simp [h])
  simp [h1, h2]
theorem dist_cons_cons (a : L) (X Y : Multiset L) :
    multisetDist (a ::ₘ X) (a ::ₘ Y) = multisetDist X Y := by
  rw [dist_eq_sum_of_subset X Y (a ::ₘ X + a ::ₘ Y).toFinset
    (by intro x; simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_cons]; tauto)]
  unfold multisetDist
  congr 1
  apply Finset.sum_congr rfl
  intro x _
  rw [Multiset.count_cons, Multiset.count_cons]
  congr 1
  push_cast
  ring
theorem dist_self' (X : Multiset L) : multisetDist X X = 0 := by
  simp [multisetDist]
theorem dist_cons_ne (a b : L) (X : Multiset L) :
    multisetDist (a ::ₘ X) (b ::ₘ X) ≤ 1 := by
  by_cases hab : a = b
  · subst hab; rw [dist_self']; omega
  rw [dist_eq_sum_of_subset _ _ (insert a (insert b X.toFinset))
    (by intro x; simp only [Multiset.mem_toFinset, Multiset.mem_add, Multiset.mem_cons,
      Finset.mem_insert]; tauto)]
  have key : ∀ x, Int.natAbs (((a ::ₘ X).count x : ℤ) - ((b ::ₘ X).count x : ℤ)) =
      (if x = a then 1 else 0) + (if x = b then 1 else 0) := by
    intro x
    rw [Multiset.count_cons, Multiset.count_cons]
    by_cases ha : x = a
    · subst ha; simp [hab]
    · by_cases hb : x = b
      · subst hb; simp [ha]
      · simp [ha, hb]
  simp_rw [key]
  rw [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp
omit [DecidableEq L] in
theorem isChoice_map_singleton (N C : Multiset L) :
    Problem.IsChoice N (C.map fun ℓ => ({ℓ} : Finset L)) ↔ N = C := by
  unfold Problem.IsChoice
  rw [Multiset.rel_map_right]
  simp only [Finset.mem_singleton]
  exact Multiset.rel_eq
omit [DecidableEq L] in
theorem exists_choice (M : Multiset (Finset L)) (h : ∀ S ∈ M, S.Nonempty) :
    ∃ N, Problem.IsChoice N M := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, Multiset.Rel.zero⟩
  | cons S M ih =>
    obtain ⟨x, hx⟩ := h S (Multiset.mem_cons_self _ _)
    obtain ⟨N, hN⟩ := ih (fun T hT => h T (Multiset.mem_cons_of_mem hT))
    exact ⟨x ::ₘ N, Multiset.Rel.cons hx hN⟩
theorem near_choice (C : Multiset L) (C' : Multiset (Finset L)) (h : Problem.IsChoice C C')
    (hfat : ∃ S ∈ C', ∃ x ∈ S, ∃ y ∈ S, x ≠ y) :
    ∃ N, Problem.IsChoice N C' ∧ N ≠ C ∧ multisetDist C N ≤ 1 := by
  unfold Problem.IsChoice at h
  induction h with
  | zero => obtain ⟨S, hS, _⟩ := hfat; simp at hS
  | @cons a S as bs hab hrest ih =>
    by_cases hS : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
    · obtain ⟨x, hx, y, hy, hxy⟩ := hS
      have : ∃ z ∈ S, z ≠ a := by
        by_cases hxa : x = a
        · exact ⟨y, hy, fun h => hxy (hxa.trans h.symm)⟩
        · exact ⟨x, hx, hxa⟩
      obtain ⟨z, hz, hza⟩ := this
      refine ⟨z ::ₘ as, Multiset.Rel.cons hz hrest, ?_, dist_cons_ne _ _ _⟩
      intro h; exact hza ((Multiset.cons_inj_left _).1 h)
    · have hfat' : ∃ S ∈ bs, ∃ x ∈ S, ∃ y ∈ S, x ≠ y := by
        obtain ⟨T, hT, rest⟩ := hfat
        rcases Multiset.mem_cons.1 hT with rfl | hT'
        · exact absurd rest hS
        · exact ⟨T, hT', rest⟩
      obtain ⟨N, hN, hne, hd⟩ := ih hfat'
      refine ⟨a ::ₘ N, Multiset.Rel.cons hab hN, ?_, ?_⟩
      · intro h; exact hne ((Multiset.cons_inj_right _).1 h)
      · rw [dist_cons_cons]; exact hd
variable {Δ δ : ℕ}
theorem singleton_mem_REAll (P : Problem L Δ δ) (C : Multiset L) (hC : C ∈ P.CB) :
    C.map (fun ℓ => ({ℓ} : Finset L)) ∈ P.REAll := by
  refine ⟨by rw [Multiset.card_map]; exact P.CB_card C hC, ?_, ?_⟩
  · intro S hS
    obtain ⟨ℓ, _, rfl⟩ := Multiset.mem_map.1 hS
    exact Finset.singleton_nonempty ℓ
  · intro N hN
    rw [(isChoice_map_singleton N C).1 hN]; exact hC
theorem singleton_mem_REMax (P : Problem L Δ δ) (h2 : P.TwoSeparated) (C : Multiset L)
    (hC : C ∈ P.CB) : C.map (fun ℓ => ({ℓ} : Finset L)) ∈ P.REMax := by
  refine ⟨singleton_mem_REAll P C hC, ?_⟩
  intro C' hC' hrel
  have hch : Problem.IsChoice C C' := by
    unfold Problem.IsChoice
    rw [Multiset.rel_map_left] at hrel
    exact hrel.mono (fun a _ b _ h => h (Finset.mem_singleton_self a))
  by_cases hfat : ∃ S ∈ C', ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · exfalso
    obtain ⟨N, hN, hne, hd⟩ := near_choice C C' hch hfat
    have := h2.2 C hC N (hC'.2.2 N hN) (Ne.symm hne)
    omega
  · push Not at hfat
    have : Multiset.Rel (fun a S => S = ({a} : Finset L)) C C' := by
      unfold Problem.IsChoice at hch
      refine hch.mono (fun a _ S hS haS => ?_)
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨fun hx => hfat S hS x hx a haS, fun hx => hx ▸ haS⟩
    rw [← Multiset.rel_map_left (r := fun b S => S = b) (f := fun ℓ => ({ℓ} : Finset L))] at this
    exact (Multiset.rel_flip_eq.1 this).symm
theorem REMax_iff (P : Problem L Δ δ) (h2 : P.TwoSeparated) (M : Multiset (Finset L)) :
    M ∈ P.REMax ↔ ∃ C ∈ P.CB, M = C.map (fun ℓ => ({ℓ} : Finset L)) := by
  constructor
  · intro hM
    obtain ⟨N, hN⟩ := exists_choice M hM.1.2.1
    have hNC : N ∈ P.CB := hM.1.2.2 N hN
    refine ⟨N, hNC, ?_⟩
    have hrel : Multiset.Rel (fun S S' => S ⊆ S') (N.map fun ℓ => ({ℓ} : Finset L)) M := by
      rw [Multiset.rel_map_left]
      unfold Problem.IsChoice at hN
      exact hN.mono (fun a _ S _ h => Finset.singleton_subset_iff.2 h)
    exact (singleton_mem_REMax P h2 N hNC).2 M hM.1 hrel
  · rintro ⟨C, hC, rfl⟩
    exact singleton_mem_REMax P h2 C hC
theorem singleton_mem_RSigma (P : Problem L Δ δ) (hN : P.IsNormalized) (h2 : P.TwoSeparated)
    (ℓ : L) : ({ℓ} : Finset L) ∈ P.RSigma := by
  obtain ⟨C, hC, hℓ⟩ := hN.2.2.2 ℓ
  exact ⟨_, singleton_mem_REMax P h2 C hC, Multiset.mem_map.2 ⟨ℓ, hℓ, rfl⟩⟩
theorem RSigma_singleton (P : Problem L Δ δ) (h2 : P.TwoSeparated) (S : Finset L)
    (hS : S ∈ P.RSigma) : ∃ ℓ, S = {ℓ} := by
  obtain ⟨M, hM, hSM⟩ := hS
  obtain ⟨C, _, rfl⟩ := (REMax_iff P h2 M).1 hM
  obtain ⟨ℓ, _, rfl⟩ := Multiset.mem_map.1 hSM
  exact ⟨ℓ, rfl⟩
end SWPObs
open AutomaticSelfReduction.Lifting SWPObs in
theorem solution {L : Type*} [DecidableEq L] {Δ δ : ℕ} (P : Problem L Δ δ)
    (hN : P.IsNormalized) (h2 : P.TwoSeparated) :
    Nonempty (Problem.Equiv (R P) P.swap) := by
  let ψ : L → RLabel P := fun ℓ => ⟨{ℓ}, singleton_mem_RSigma P hN h2 ℓ⟩
  have hψ : Function.Bijective ψ := by
    constructor
    · intro a b h
      have := congrArg Subtype.val h
      exact Finset.singleton_injective this
    · intro S
      obtain ⟨ℓ, hℓ⟩ := RSigma_singleton P h2 S.1 S.2
      exact ⟨ℓ, Subtype.ext hℓ.symm⟩
  let φ : RLabel P ≃ L := (Equiv.ofBijective ψ hψ).symm
  have hval : ∀ M : Multiset (RLabel P),
      M.map Subtype.val = (M.map φ).map (fun ℓ => ({ℓ} : Finset L)) := by
    intro M
    rw [Multiset.map_map]
    congr 1
    funext S
    have : ψ (φ S) = S := (Equiv.ofBijective ψ hψ).apply_symm_apply S
    exact (congrArg Subtype.val this).symm
  refine ⟨⟨φ, ?_, ?_⟩⟩
  · intro M
    show M.map Subtype.val ∈ P.REMax ↔ M.map φ ∈ P.CB
    rw [hval, REMax_iff P h2]
    constructor
    · rintro ⟨C, hC, hEq⟩
      rw [Multiset.map_injective Finset.singleton_injective hEq]; exact hC
    · intro h; exact ⟨_, h, rfl⟩
  · intro M
    show (Multiset.card M = Δ ∧ ∃ N : Multiset L, Problem.IsChoice N (M.map Subtype.val) ∧ N ∈ P.CW) ↔
      M.map φ ∈ P.CW
    rw [hval]
    simp only [isChoice_map_singleton]
    constructor
    · rintro ⟨_, N, rfl, hN'⟩; exact hN'
    · intro h
      refine ⟨?_, _, rfl, h⟩
      have := P.CW_card _ h
      rw [Multiset.card_map] at this
      exact this
