-- Prove2me | solution 1 for MildHamilton.Main.router_extend
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:40:31.500167+00:00
-- url     : https://prove2.me/submissions/da9405d7-8410-499e-9871-cd41aa2e098f

import Mathlib
import Definitions.hex_12.hex_08.Def_MildHamilton_Main_Router

open MildHamilton.Main

namespace MHx_RT

theorem chain_join {V : Type*} {r : V → V → Prop} {l p : List V} {w : V}
    (hl : l.IsChain r) (hp : p.IsChain r) (hlw : l.getLast? = some w) (hpw : p.head? = some w) :
    (l ++ p.tail).IsChain r := by
  rcases p with _ | ⟨x, t⟩
  · simp at hpw
  · simp only [List.head?_cons, Option.some.injEq] at hpw
    subst hpw
    simp only [List.tail_cons]
    refine List.IsChain.append hl hp.tail ?_
    intro y hy z hz
    rw [hlw] at hy
    simp only [Option.mem_def, Option.some.injEq] at hy
    subst hy
    exact hp.rel_head? hz

theorem mem_head_tail {V : Type*} {l : List V} {a v : V} (h : l.head? = some a) (hv : v ∈ l) :
    v = a ∨ v ∈ l.tail := by
  rcases l with _ | ⟨x, t⟩
  · simp at hv
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h
    simpa using hv

theorem rpath_head_mem {V : Type*} {r : V → V → Prop} {u v : V} {l : List V}
    (h : IsRPath r u v l) : u ∈ l := List.mem_of_mem_head? h.2.2.1

theorem rpath_last_mem {V : Type*} {r : V → V → Prop} {u v : V} {l : List V}
    (h : IsRPath r u v l) : v ∈ l := List.mem_of_mem_getLast? h.2.2.2

theorem rpath_head_not_mem_tail {V : Type*} {r : V → V → Prop} {u v : V} {l : List V}
    (h : IsRPath r u v l) : u ∉ l.tail := by
  obtain ⟨_, h2, h3, _⟩ := h
  rcases l with _ | ⟨x, t⟩
  · simp at h3
  · simp only [List.head?_cons, Option.some.injEq] at h3
    subst h3
    exact (List.nodup_cons.1 h2).1

theorem rpath_join {V : Type*} {r : V → V → Prop} {u w v : V} {l p : List V}
    (hl : IsRPath r u w l) (hp : IsRPath r w v p) (hd : ∀ x ∈ l, x ∈ p → x = w) :
    IsRPath r u v (l ++ p.tail) := by
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hl
  obtain ⟨hp1, hp2, hp3, hp4⟩ := hp
  rcases p with _ | ⟨x, t⟩
  · simp at hp3
  simp only [List.head?_cons, Option.some.injEq] at hp3
  subst hp3
  refine ⟨chain_join hl1 hp1 hl4 rfl, ?_, ?_, ?_⟩
  · rw [List.nodup_append]
    refine ⟨hl2, (List.nodup_cons.1 hp2).2, ?_⟩
    intro a ha b hb hab
    subst hab
    have := hd a ha (List.mem_cons_of_mem _ hb)
    subst this
    exact (List.nodup_cons.1 hp2).1 hb
  · rcases l with _ | ⟨y, l'⟩
    · simp at hl3
    · simpa using hl3
  · simp only [List.tail_cons]
    by_cases ht : t = []
    · subst ht
      simp only [List.getLast?_singleton, Option.some.injEq] at hp4
      subst hp4
      simpa using hl4
    · cases t with
      | nil => exact absurd rfl ht
      | cons y t =>
        rw [List.getLast?_append_of_ne_nil _ ht, ← hp4, List.getLast?_cons_cons]

/-! Function-level description of routers. -/

def FunRoute {V : Type*} (r : V → V → Prop) (W A B : Finset V) (ψ : V → V) : Prop :=
  ∃ (s : V → V) (P : V → List V),
    (∀ a ∈ A, s a ∈ B) ∧ Set.InjOn s A ∧
    (∀ a ∈ A, IsRPath r a (s a) (P a)) ∧
    (∀ v, v ∈ W ↔ ∃ a ∈ A, v ∈ P a) ∧
    (∀ a ∈ A, ∀ a' ∈ A, a ≠ a' → List.Disjoint (P a) (P a')) ∧
    (∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, (ψ ∘ s)^[n] x = y)

theorem iter_mem {V : Type*} (F : V → V) (A : Finset V) (hF : ∀ c ∈ A, F c ∈ A) :
    ∀ n, ∀ c ∈ A, F^[n] c ∈ A := by
  intro n
  induction n with
  | zero => intro c hc; exact hc
  | succ n ih =>
    intro c hc
    rw [Function.iterate_succ_apply']
    exact hF _ (ih c hc)

theorem router_iff {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B : Finset V) :
    IsHamiltonRouter r W A B ↔ (A ⊆ W ∧ B ⊆ W ∧ Disjoint A B ∧ A.card = B.card ∧
      ∀ ψ : V → V, (∀ b ∈ B, ψ b ∈ A) → Set.InjOn ψ B → FunRoute r W A B ψ) := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro ψ hψm hψi
    let ψ0 : B → A := fun b => ⟨ψ b, hψm b b.2⟩
    have hψ0 : Function.Bijective ψ0 := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [h4]⟩
      intro x y hxy
      apply Subtype.ext
      exact hψi x.2 y.2 (congrArg Subtype.val hxy)
    let ψe : B ≃ A := Equiv.ofBijective ψ0 hψ0
    obtain ⟨σ, path, hp, hcov, hdj, hcyc⟩ := h5 ψe.symm
    classical
    let s : V → V := fun v => if h : v ∈ A then (σ ⟨v, h⟩ : V) else v
    let P : V → List V := fun v => if h : v ∈ A then path ⟨v, h⟩ else []
    have hs : ∀ (v : V) (h : v ∈ A), s v = σ ⟨v, h⟩ := fun v h => by simp [s, h]
    have hP : ∀ (v : V) (h : v ∈ A), P v = path ⟨v, h⟩ := fun v h => by simp [P, h]
    refine ⟨s, P, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha; rw [hs a ha]; exact (σ ⟨a, ha⟩).2
    · intro x hx y hy hxy
      rw [hs x hx, hs y hy] at hxy
      have := σ.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
    · intro a ha; rw [hs a ha, hP a ha]; exact hp ⟨a, ha⟩
    · intro v
      rw [hcov v]
      constructor
      · rintro ⟨a, ha⟩; exact ⟨a, a.2, by rw [hP a a.2]; exact ha⟩
      · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, by rw [hP a ha] at h; exact h⟩
    · intro a ha a' ha' hne
      rw [hP a ha, hP a' ha']
      exact hdj _ _ (fun h => hne (congrArg Subtype.val h))
    · intro x hx y hy
      have hcyc' := hcyc
      obtain ⟨n, hn⟩ := hcyc'.exists_pow_eq' Set.finite_univ (Set.mem_univ ⟨x, hx⟩)
        (Set.mem_univ ⟨y, hy⟩)
      refine ⟨n, ?_⟩
      have key : ∀ m : ℕ, ∀ (z : V) (hz : z ∈ A),
          (((σ.trans ψe.symm.symm) ^ m) ⟨z, hz⟩ : V) = (ψ ∘ s)^[m] z := by
        intro m
        induction m with
        | zero => intro z hz; simp
        | succ m ih =>
          intro z hz
          rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih z hz]
          set w := ((σ.trans ψe.symm.symm) ^ m) ⟨z, hz⟩
          simp only [Equiv.symm_symm, Equiv.trans_apply, Function.comp_apply]
          rw [hs w w.2]
          rfl
      rw [← key n x hx, hn]
  · rintro ⟨h1, h2, h3, h4, h5⟩
    refine ⟨h1, h2, h3, h4, ?_⟩
    intro ϕ
    classical
    let ψ : V → V := fun v => if h : v ∈ B then (ϕ.symm ⟨v, h⟩ : V) else v
    have hψ : ∀ (v : V) (h : v ∈ B), ψ v = ϕ.symm ⟨v, h⟩ := fun v h => by simp [ψ, h]
    have hψm : ∀ b ∈ B, ψ b ∈ A := fun b hb => by rw [hψ b hb]; exact (ϕ.symm _).2
    have hψi : Set.InjOn ψ B := by
      intro x hx y hy hxy
      rw [hψ x hx, hψ y hy] at hxy
      have := ϕ.symm.injective (Subtype.ext hxy)
      exact congrArg Subtype.val this
    obtain ⟨s, P, hsB, hsi, hP, hcov, hdj, hcyc⟩ := h5 ψ hψm hψi
    let s0 : A → B := fun a => ⟨s a, hsB a a.2⟩
    have hs0 : Function.Bijective s0 := by
      rw [Fintype.bijective_iff_injective_and_card]
      refine ⟨?_, by simp [h4]⟩
      intro x y hxy
      apply Subtype.ext
      exact hsi x.2 y.2 (congrArg Subtype.val hxy)
    let σ : A ≃ B := Equiv.ofBijective s0 hs0
    refine ⟨σ, fun a => P a, fun a => hP a a.2, ?_, ?_, ?_⟩
    · intro v
      rw [hcov v]
      constructor
      · rintro ⟨a, ha, h⟩; exact ⟨⟨a, ha⟩, h⟩
      · rintro ⟨a, h⟩; exact ⟨a, a.2, h⟩
    · intro a a' hne
      exact hdj a a.2 a' a'.2 (fun h => hne (Subtype.ext h))
    · refine ⟨Set.bijOn_univ.2 (Equiv.bijective _), ?_⟩
      intro x _ y _
      obtain ⟨n, hn⟩ := hcyc x x.2 y y.2
      refine ⟨n, ?_⟩
      have key : ∀ m : ℕ, ∀ (z : A),
          (((σ.trans ϕ.symm) ^ m) z : V) = (ψ ∘ s)^[m] z := by
        intro m
        induction m with
        | zero => intro z; simp
        | succ m ih =>
          intro z
          rw [pow_succ', Equiv.Perm.mul_apply, Function.iterate_succ_apply', ← ih z]
          set w := ((σ.trans ϕ.symm) ^ m) z
          simp only [Equiv.trans_apply, Function.comp_apply]
          rw [hψ _ (hsB w w.2)]
          rfl
      rw [zpow_natCast]
      apply Subtype.ext
      rw [key n x, hn]

theorem iter_step {V : Type*} (F G : V → V) (A : Finset V) (j : V → V) (hF : ∀ c ∈ A, F c ∈ A)
    (hstep : ∀ c ∈ A, ∃ m, G^[m] (j c) = j (F c)) :
    ∀ n, ∀ c ∈ A, ∃ m, G^[m] (j c) = j (F^[n] c) := by
  intro n
  induction n with
  | zero => intro c _; exact ⟨0, rfl⟩
  | succ n ih =>
    intro c hc
    obtain ⟨m1, h1⟩ := ih c hc
    obtain ⟨m2, h2⟩ := hstep _ (iter_mem F A hF n c hc)
    refine ⟨m2 + m1, ?_⟩
    rw [Function.iterate_add_apply, h1, h2, Function.iterate_succ_apply']

theorem cyc_relabel {V : Type*} (F G : V → V) (A A' : Finset V) (j : V → V)
    (hF : ∀ c ∈ A, F c ∈ A)
    (hcyc : ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, F^[n] x = y)
    (hj : ∀ y ∈ A', ∃ c ∈ A, j c = y)
    (hstep : ∀ c ∈ A, ∃ m, G^[m] (j c) = j (F c)) :
    ∀ x ∈ A', ∀ y ∈ A', ∃ n : ℕ, G^[n] x = y := by
  intro x hx y hy
  obtain ⟨c, hc, rfl⟩ := hj x hx
  obtain ⟨c', hc', rfl⟩ := hj y hy
  obtain ⟨n, hn⟩ := hcyc c hc c' hc'
  obtain ⟨m, hm⟩ := iter_step F G A j hF hstep n c hc
  exact ⟨m, by rw [hm, hn]⟩

theorem cyc_splice {V : Type*} (F G : V → V) (A A' : Finset V) (j : V → V) (y0 c0 : V)
    (hc0 : c0 ∈ A) (hF : ∀ c ∈ A, F c ∈ A)
    (hcyc : ∀ x ∈ A, ∀ y ∈ A, ∃ n : ℕ, F^[n] x = y)
    (hj : ∀ y ∈ A', y = y0 ∨ ∃ c ∈ A, j c = y)
    (h1 : G (j c0) = y0) (h2 : G y0 = j (F c0))
    (h3 : ∀ c ∈ A, c ≠ c0 → G (j c) = j (F c)) :
    ∀ x ∈ A', ∀ y ∈ A', ∃ n : ℕ, G^[n] x = y := by
  have hstep : ∀ c ∈ A, ∃ m, G^[m] (j c) = j (F c) := by
    intro c hc
    by_cases hcc : c = c0
    · subst hcc
      exact ⟨2, by simp [h1, h2]⟩
    · exact ⟨1, by simp [h3 c hc hcc]⟩
  have reach : ∀ c ∈ A, ∀ c' ∈ A, ∃ m, G^[m] (j c) = j c' := by
    intro c hc c' hc'
    obtain ⟨n, hn⟩ := hcyc c hc c' hc'
    obtain ⟨m, hm⟩ := iter_step F G A j hF hstep n c hc
    exact ⟨m, by rw [hm, hn]⟩
  intro x hx y hy
  rcases hj x hx with rfl | ⟨c, hc, rfl⟩ <;> rcases hj y hy with rfl | ⟨c', hc', rfl⟩
  · exact ⟨0, rfl⟩
  · obtain ⟨m, hm⟩ := reach (F c0) (hF c0 hc0) c' hc'
    exact ⟨m + 1, by rw [Function.iterate_succ_apply, h2, hm]⟩
  · obtain ⟨m, hm⟩ := reach c hc c0 hc0
    exact ⟨m + 1, by rw [Function.iterate_succ_apply', hm, h1]⟩
  · exact reach c hc c' hc'

end MHx_RT


open MildHamilton.Main

namespace MHx_RT

theorem ext_A {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B : Finset V)
    (hR : IsHamiltonRouter r W A B) (a a' : V) (l : List V) (ha : a ∈ A)
    (hl : IsRPath r a' a l) (hlW : ∀ x ∈ l, x ≠ a → x ∉ W) :
    IsHamiltonRouter r (W ∪ l.toFinset) (insert a' (A.erase a)) B := by
  rw [router_iff] at hR ⊢
  obtain ⟨hAW, hBW, hAB, hcard, hmain⟩ := hR
  have ha'l : a' ∈ l := rpath_head_mem hl
  have hal : a ∈ l := rpath_last_mem hl
  have ha'n : a' ∉ A.erase a := by
    intro h
    rw [Finset.mem_erase] at h
    exact hlW a' ha'l h.1 (hAW h.2)
  have memA' : ∀ x, x ∈ insert a' (A.erase a) ↔ x = a' ∨ (x ≠ a ∧ x ∈ A) := by
    intro x; simp [Finset.mem_insert, Finset.mem_erase]
  have hne_of : ∀ c ∈ A, c ≠ a → c ≠ a' := by
    intro c hc hca h; subst h; exact ha'n (Finset.mem_erase.2 ⟨hca, hc⟩)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    rcases (memA' x).1 hx with rfl | ⟨_, hx⟩
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 ha'l)
    · exact Finset.mem_union_left _ (hAW hx)
  · exact fun x hx => Finset.mem_union_left _ (hBW hx)
  · rw [Finset.disjoint_left]
    intro x hx hxB
    rcases (memA' x).1 hx with rfl | ⟨_, hx⟩
    · by_cases h : x = a
      · subst h; exact Finset.disjoint_left.1 hAB ha hxB
      · exact hlW x ha'l h (hBW hxB)
    · exact Finset.disjoint_left.1 hAB hx hxB
  · rw [Finset.card_insert_of_notMem ha'n, Finset.card_erase_of_mem ha, ← hcard]
    have := Finset.card_pos.2 ⟨a, ha⟩
    omega
  intro ψ' hψm hψi
  let ψ : V → V := fun v => if ψ' v = a' then a else ψ' v
  have hψ'mem : ∀ v ∈ B, ψ' v ≠ a' → ψ' v ≠ a ∧ ψ' v ∈ A := by
    intro v hv hne
    rcases (memA' _).1 (hψm v hv) with h | h
    · exact absurd h hne
    · exact h
  have hψm2 : ∀ b ∈ B, ψ b ∈ A := by
    intro b hb
    simp only [ψ]
    split_ifs with h
    · exact ha
    · exact (hψ'mem b hb h).2
  have hψi2 : Set.InjOn ψ B := by
    intro x hx y hy hxy
    simp only [ψ] at hxy
    split_ifs at hxy with h1 h2 h2
    · exact hψi hx hy (h1.trans h2.symm)
    · exact absurd hxy.symm (hψ'mem y hy h2).1
    · exact absurd hxy (hψ'mem x hx h1).1
    · exact hψi hx hy hxy
  obtain ⟨s, P, hsB, hsi, hP, hcov, hdj, hcyc⟩ := hmain ψ hψm2 hψi2
  have hPa := hP a ha
  have hPW : ∀ c ∈ A, ∀ x ∈ P c, x ∈ W := fun c hc x hx => (hcov x).2 ⟨c, hc, hx⟩
  let s' : V → V := fun v => if v = a' then s a else s v
  let P' : V → List V := fun v => if v = a' then l ++ (P a).tail else P v
  have hs'a : s' a' = s a := by simp [s']
  have hP'a : P' a' = l ++ (P a).tail := by simp [P']
  have hs'c : ∀ c, c ≠ a' → s' c = s c := fun c h => by simp [s', h]
  have hP'c : ∀ c, c ≠ a' → P' c = P c := fun c h => by simp [P', h]
  have hlP : ∀ x ∈ l, x ∈ P a → x = a := by
    intro x hx hxP
    by_contra h
    exact hlW x hx h (hPW a ha x hxP)
  have hdisjA : ∀ c ∈ A, c ≠ a → List.Disjoint (l ++ (P a).tail) (P c) := by
    intro c hc hca
    rw [List.disjoint_append_left]
    constructor
    · intro x hx hxc
      have hxW := hPW c hc x hxc
      have : x = a := by by_contra h; exact hlW x hx h hxW
      subst this
      exact hdj x ha c hc (Ne.symm hca) (rpath_head_mem hPa) hxc
    · intro x hx hxc
      exact hdj a ha c hc (Ne.symm hca) (List.mem_of_mem_tail hx) hxc
  refine ⟨s', P', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    rcases (memA' v).1 hv with rfl | ⟨hva, hvA⟩
    · rw [hs'a]; exact hsB a ha
    · rw [hs'c v (hne_of v hvA hva)]; exact hsB v hvA
  · intro x hx y hy hxy
    rcases (memA' x).1 hx with rfl | ⟨hxa, hxA⟩ <;> rcases (memA' y).1 hy with rfl | ⟨hya, hyA⟩
    · rfl
    · rw [hs'a, hs'c y (hne_of y hyA hya)] at hxy
      exact absurd (hsi ha hyA hxy).symm hya
    · rw [hs'a, hs'c x (hne_of x hxA hxa)] at hxy
      exact absurd (hsi hxA ha hxy) hxa
    · rw [hs'c x (hne_of x hxA hxa), hs'c y (hne_of y hyA hya)] at hxy
      exact hsi hxA hyA hxy
  · intro v hv
    rcases (memA' v).1 hv with rfl | ⟨hva, hvA⟩
    · rw [hs'a, hP'a]; exact rpath_join hl hPa hlP
    · rw [hs'c v (hne_of v hvA hva), hP'c v (hne_of v hvA hva)]; exact hP v hvA
  · intro v
    rw [Finset.mem_union, hcov v, List.mem_toFinset]
    constructor
    · rintro (⟨c, hc, hvc⟩ | hvl)
      · by_cases hca : c = a
        · subst hca
          refine ⟨a', Finset.mem_insert_self _ _, ?_⟩
          rw [hP'a, List.mem_append]
          rcases mem_head_tail hPa.2.2.1 hvc with rfl | h
          · exact Or.inl hal
          · exact Or.inr h
        · refine ⟨c, Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hca, hc⟩), ?_⟩
          rw [hP'c c (hne_of c hc hca)]; exact hvc
      · exact ⟨a', Finset.mem_insert_self _ _, by rw [hP'a]; exact List.mem_append_left _ hvl⟩
    · rintro ⟨z, hz, hvz⟩
      rcases (memA' z).1 hz with rfl | ⟨hza, hzA⟩
      · rw [hP'a, List.mem_append] at hvz
        rcases hvz with h | h
        · exact Or.inr h
        · exact Or.inl ⟨a, ha, List.mem_of_mem_tail h⟩
      · rw [hP'c z (hne_of z hzA hza)] at hvz
        exact Or.inl ⟨z, hzA, hvz⟩
  · intro x hx y hy hxy
    rcases (memA' x).1 hx with rfl | ⟨hxa, hxA⟩ <;> rcases (memA' y).1 hy with rfl | ⟨hya, hyA⟩
    · exact absurd rfl hxy
    · rw [hP'a, hP'c y (hne_of y hyA hya)]; exact hdisjA y hyA hya
    · rw [hP'a, hP'c x (hne_of x hxA hxa)]; exact (hdisjA x hxA hxa).symm
    · rw [hP'c x (hne_of x hxA hxa), hP'c y (hne_of y hyA hya)]; exact hdj x hxA y hyA hxy
  · let j : V → V := fun c => if c = a then a' else c
    apply cyc_relabel (ψ ∘ s) (ψ' ∘ s') A _ j
    · intro c hc; exact hψm2 _ (hsB c hc)
    · exact hcyc
    · intro y hy
      rcases (memA' y).1 hy with rfl | ⟨hya, hyA⟩
      · exact ⟨a, ha, by simp [j]⟩
      · exact ⟨y, hyA, by simp [j, hya]⟩
    · intro c hc
      refine ⟨1, ?_⟩
      have hG : (ψ' ∘ s') (j c) = ψ' (s c) := by
        by_cases hca : c = a
        · subst hca; simp only [j, if_true, Function.comp_apply]; rw [hs'a]
        · simp only [j, hca, if_false, Function.comp_apply]; rw [hs'c c (hne_of c hc hca)]
      rw [Function.iterate_one, hG]
      simp only [Function.comp_apply, ψ]
      by_cases h : ψ' (s c) = a'
      · rw [if_pos h, h]; simp [j]
      · rw [if_neg h]
        have := (hψ'mem _ (hsB c hc) h).1
        simp [j, this]

theorem ext_B {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B : Finset V)
    (hR : IsHamiltonRouter r W A B) (b b' : V) (l : List V) (hb : b ∈ B)
    (hl : IsRPath r b b' l) (hlW : ∀ x ∈ l, x ≠ b → x ∉ W) :
    IsHamiltonRouter r (W ∪ l.toFinset) A (insert b' (B.erase b)) := by
  rw [router_iff] at hR ⊢
  obtain ⟨hAW, hBW, hAB, hcard, hmain⟩ := hR
  have hb'l : b' ∈ l := rpath_last_mem hl
  have hbl : b ∈ l := rpath_head_mem hl
  have hb'n : b' ∉ B.erase b := by
    intro h
    rw [Finset.mem_erase] at h
    exact hlW b' hb'l h.1 (hBW h.2)
  have memB' : ∀ x, x ∈ insert b' (B.erase b) ↔ x = b' ∨ (x ≠ b ∧ x ∈ B) := by
    intro x; simp [Finset.mem_insert, Finset.mem_erase]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact fun x hx => Finset.mem_union_left _ (hAW hx)
  · intro x hx
    rcases (memB' x).1 hx with rfl | ⟨_, hx⟩
    · exact Finset.mem_union_right _ (List.mem_toFinset.2 hb'l)
    · exact Finset.mem_union_left _ (hBW hx)
  · rw [Finset.disjoint_left]
    intro x hxA hx
    rcases (memB' x).1 hx with rfl | ⟨_, hx⟩
    · by_cases h : x = b
      · subst h; exact Finset.disjoint_left.1 hAB hxA hb
      · exact hlW x hb'l h (hAW hxA)
    · exact Finset.disjoint_left.1 hAB hxA hx
  · rw [Finset.card_insert_of_notMem hb'n, Finset.card_erase_of_mem hb, hcard]
    have := Finset.card_pos.2 ⟨b, hb⟩
    omega
  intro ψ' hψm hψi
  let ψ : V → V := fun v => if v = b then ψ' b' else ψ' v
  have hψb : ψ b = ψ' b' := by simp [ψ]
  have hψc : ∀ v, v ≠ b → ψ v = ψ' v := fun v h => by simp [ψ, h]
  have hψm2 : ∀ x ∈ B, ψ x ∈ A := by
    intro x hx
    by_cases h : x = b
    · subst h; rw [hψb]; exact hψm _ (Finset.mem_insert_self _ _)
    · rw [hψc x h]; exact hψm _ (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hx⟩))
  have hψi2 : Set.InjOn ψ B := by
    have key : ∀ y ∈ B, y ≠ b → ψ b ≠ ψ y := by
      intro y hy hyb h
      rw [hψb, hψc y hyb] at h
      have := hψi (Finset.mem_insert_self _ _)
        (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyb, hy⟩)) h
      subst this
      exact hb'n (Finset.mem_erase.2 ⟨hyb, hy⟩)
    intro x hx y hy hxy
    by_cases hxb : x = b <;> by_cases hyb : y = b
    · rw [hxb, hyb]
    · subst hxb; exact absurd hxy (key y hy hyb)
    · subst hyb; exact absurd hxy.symm (key x hx hxb)
    · rw [hψc x hxb, hψc y hyb] at hxy
      exact hψi (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hxb, hx⟩))
        (Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨hyb, hy⟩)) hxy
  obtain ⟨s, P, hsB, hsi, hP, hcov, hdj, hcyc⟩ := hmain ψ hψm2 hψi2
  have hPW : ∀ c ∈ A, ∀ x ∈ P c, x ∈ W := fun c hc x hx => (hcov x).2 ⟨c, hc, hx⟩
  have hsurj : ∃ z ∈ A, s z = b := by
    obtain ⟨z, hz, h⟩ := Finset.surj_on_of_inj_on_of_card_le (fun x _ => s x) hsB
      (fun x y hx hy h => hsi hx hy h) (le_of_eq hcard.symm) b hb
    exact ⟨z, hz, h.symm⟩
  let s' : V → V := fun v => if s v = b then b' else s v
  let P' : V → List V := fun v => if s v = b then P v ++ l.tail else P v
  have hs'1 : ∀ v, s v = b → s' v = b' := fun v h => by simp [s', h]
  have hs'2 : ∀ v, s v ≠ b → s' v = s v := fun v h => by simp [s', h]
  have hP'1 : ∀ v, s v = b → P' v = P v ++ l.tail := fun v h => by simp [P', h]
  have hP'2 : ∀ v, s v ≠ b → P' v = P v := fun v h => by simp [P', h]
  have hdisjB : ∀ c ∈ A, ∀ c' ∈ A, c ≠ c' → s c = b → List.Disjoint (P c ++ l.tail) (P c') := by
    intro c hc c' hc' hcc' _
    rw [List.disjoint_append_left]
    refine ⟨hdj c hc c' hc' hcc', ?_⟩
    intro x hx hxc
    have : x = b := by by_contra h; exact hlW x (List.mem_of_mem_tail hx) h (hPW c' hc' x hxc)
    subst this
    exact rpath_head_not_mem_tail hl hx
  refine ⟨s', P', ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro v hv
    by_cases h : s v = b
    · rw [hs'1 v h]; exact Finset.mem_insert_self _ _
    · rw [hs'2 v h]; exact Finset.mem_insert_of_mem (Finset.mem_erase.2 ⟨h, hsB v hv⟩)
  · intro x hx y hy hxy
    by_cases h1 : s x = b <;> by_cases h2 : s y = b
    · exact hsi hx hy (h1.trans h2.symm)
    · rw [hs'1 x h1, hs'2 y h2] at hxy
      exact absurd (Finset.mem_erase.2 ⟨h2, hsB y hy⟩) (hxy ▸ hb'n)
    · rw [hs'2 x h1, hs'1 y h2] at hxy
      exact absurd (Finset.mem_erase.2 ⟨h1, hsB x hx⟩) (hxy ▸ hb'n)
    · rw [hs'2 x h1, hs'2 y h2] at hxy
      exact hsi hx hy hxy
  · intro v hv
    by_cases h : s v = b
    · rw [hs'1 v h, hP'1 v h]
      have hPv := hP v hv
      rw [h] at hPv
      refine rpath_join hPv hl ?_
      intro x hx hxl
      by_contra hne
      exact hlW x hxl hne (hPW v hv x hx)
    · rw [hs'2 v h, hP'2 v h]; exact hP v hv
  · intro v
    rw [Finset.mem_union, hcov v, List.mem_toFinset]
    constructor
    · rintro (⟨c, hc, hvc⟩ | hvl)
      · refine ⟨c, hc, ?_⟩
        by_cases h : s c = b
        · rw [hP'1 c h]; exact List.mem_append_left _ hvc
        · rw [hP'2 c h]; exact hvc
      · obtain ⟨z, hz, hzb⟩ := hsurj
        refine ⟨z, hz, ?_⟩
        rw [hP'1 z hzb, List.mem_append]
        rcases mem_head_tail hl.2.2.1 hvl with rfl | h
        · left
          have := rpath_last_mem (hP z hz)
          rw [hzb] at this
          exact this
        · exact Or.inr h
    · rintro ⟨z, hz, hvz⟩
      by_cases h : s z = b
      · rw [hP'1 z h, List.mem_append] at hvz
        rcases hvz with h' | h'
        · exact Or.inl ⟨z, hz, h'⟩
        · exact Or.inr (List.mem_of_mem_tail h')
      · rw [hP'2 z h] at hvz
        exact Or.inl ⟨z, hz, hvz⟩
  · intro x hx y hy hxy
    by_cases h1 : s x = b <;> by_cases h2 : s y = b
    · exact absurd (hsi hx hy (h1.trans h2.symm)) hxy
    · rw [hP'1 x h1, hP'2 y h2]; exact hdisjB x hx y hy hxy h1
    · rw [hP'2 x h1, hP'1 y h2]; exact (hdisjB y hy x hx (Ne.symm hxy) h2).symm
    · rw [hP'2 x h1, hP'2 y h2]; exact hdj x hx y hy hxy
  · apply cyc_relabel (ψ ∘ s) (ψ' ∘ s') A A (fun x => x)
    · intro c hc; exact hψm2 _ (hsB c hc)
    · exact hcyc
    · intro y hy; exact ⟨y, hy, rfl⟩
    · intro c hc
      refine ⟨1, ?_⟩
      simp only [Function.iterate_one, Function.comp_apply]
      by_cases h : s c = b
      · rw [hs'1 c h, h, hψb]
      · rw [hs'2 c h, hψc _ h]

end MHx_RT

open MHx_RT in
theorem solution {V : Type*} [DecidableEq V] (r : V → V → Prop) (W A B : Finset V)
    (hR : IsHamiltonRouter r W A B) :
    (∀ (a a' : V) (l : List V), a ∈ A → IsRPath r a' a l → (∀ x ∈ l, x ≠ a → x ∉ W) →
      IsHamiltonRouter r (W ∪ l.toFinset) (insert a' (A.erase a)) B) ∧
    (∀ (b b' : V) (l : List V), b ∈ B → IsRPath r b b' l → (∀ x ∈ l, x ≠ b → x ∉ W) →
      IsHamiltonRouter r (W ∪ l.toFinset) A (insert b' (B.erase b))) :=
  ⟨fun a a' l ha hl hlW => ext_A r W A B hR a a' l ha hl hlW,
   fun b b' l hb hl hlW => ext_B r W A B hR b b' l hb hl hlW⟩
