-- Prove2me | solution 1 for ConsModCount.uniform_fibres
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T12:19:00.369109+00:00
-- url     : https://prove2.me/submissions/acfaf757-d865-4b78-bb8a-8d0985588b8d

import Definitions.hex_aa.hex_80.Def_ConsModCount_Balance
import Definitions.hex_40.hex_68.Def_ConsModCount_Polymorphism

set_option autoImplicit false

open ConsModCount

namespace P2M_654d8a61

/-- A minority term built from a Mal'tsev operation. -/
def mterm {D : Type} (h : D → D → D → D) (x y z : D) : D :=
  h x (h x y (h y x y)) (h (h x y z) z (h y x z))

lemma mterm_id {D : Type} (h : D → D → D → D) (hM : IsMaltsev h)
    (hc : ∀ x y : D, h x y x = x ∨ h x y x = y) (x y : D) :
    mterm h x x y = y ∧ mterm h x y y = x ∧ mterm h x y x = y := by
  have h1 : ∀ a b : D, h a b b = a := fun a b => (hM a b).1
  have h2 : ∀ a b : D, h b b a = a := fun a b => (hM a b).2
  rcases hc x y with hxy | hxy <;> rcases hc y x with hyx | hyx <;>
    simp [mterm, h1, h2, hxy, hyx]

lemma sat_h {D : Type} {H : Template D} (h : D → D → D → D) (hpol : IsPolymorphism H (ternary h))
    (I : Instance H) (σ₁ σ₂ σ₃ : Fin I.n → D) (h1 : I.Sat σ₁) (h2 : I.Sat σ₂) (h3 : I.Sat σ₃) :
    I.Sat (fun v => h (σ₁ v) (σ₂ v) (σ₃ v)) := by
  intro c hc
  have := hpol c.1 ![σ₁ ∘ c.2, σ₂ ∘ c.2, σ₃ ∘ c.2] (by
    intro l; fin_cases l
    · exact h1 c hc
    · exact h2 c hc
    · exact h3 c hc)
  exact this

lemma sat_mterm {D : Type} {H : Template D} (h : D → D → D → D)
    (hpol : IsPolymorphism H (ternary h))
    (I : Instance H) (σ₁ σ₂ σ₃ : Fin I.n → D) (h1 : I.Sat σ₁) (h2 : I.Sat σ₂) (h3 : I.Sat σ₃) :
    I.Sat (fun v => mterm h (σ₁ v) (σ₂ v) (σ₃ v)) := by
  have hA := sat_h h hpol I σ₂ σ₁ σ₂ h2 h1 h2
  have hB := sat_h h hpol I σ₁ σ₂ _ h1 h2 hA
  have hC := sat_h h hpol I σ₁ σ₂ σ₃ h1 h2 h3
  have hD := sat_h h hpol I σ₂ σ₁ σ₃ h2 h1 h3
  have hE := sat_h h hpol I _ σ₃ _ hC h3 hD
  exact sat_h h hpol I σ₁ _ _ h1 hB hE

lemma cons_h {D : Type} {H : Template D} (hH : Conservative H) (h : D → D → D → D)
    (hpol : IsPolymorphism H (ternary h)) (x y z : D) :
    h x y z = x ∨ h x y z = y ∨ h x y z = z := by
  obtain ⟨i, hi1, hi⟩ := hH {x, y, z}
  have hmem : ∀ w ∈ ({x, y, z} : Set D), (fun _ : Fin (H.arity i) => w) ∈ H.rel i := by
    intro w hw; exact (hi _).mpr (fun _ => hw)
  have := hpol i ![fun _ => x, fun _ => y, fun _ => z] (by
    intro l; fin_cases l
    · exact hmem x (by simp)
    · exact hmem y (by simp)
    · exact hmem z (by simp))
  have h2 := (hi _).mp this ⟨0, by omega⟩
  simpa [ternary] using h2

lemma two_eq {D : Type} [DecidableEq D] {U : Finset D} (hU : U.card ≤ 2) {a b c : D}
    (ha : a ∈ U) (hb : b ∈ U) (hc : c ∈ U) : a = b ∨ b = c ∨ a = c := by
  by_contra hne
  push Not at hne
  obtain ⟨hab, hbc, hac⟩ := hne
  have hsub : ({a, b, c} : Finset D) ⊆ U := by
    intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl <;> assumption
  have hcard : ({a, b, c} : Finset D).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have := Finset.card_le_card hsub
  omega

lemma zmod2_a : ∀ u w : ZMod 2, u + u + w = w := by decide
lemma zmod2_b : ∀ u w : ZMod 2, u + w + w = u := by decide
lemma zmod2_c : ∀ u w : ZMod 2, u + w + u = w := by decide
lemma zmod2_e : ∀ c : ZMod 2, c = 0 ∨ c = 1 := by decide
lemma zmod2_d : ∀ u w e : ZMod 2, (u + e) + e + (w + e) = (u + w) + e := by decide

lemma blockRankOne_of {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (M : α → β → ℕ)
    (hrect : ∀ a a' b b', 0 < M a b → 0 < M a b' → 0 < M a' b → 0 < M a' b')
    (heq : ∀ a b a' b', 0 < M a b → 0 < M a' b' → M a b = M a' b') : BlockRankOne M := by
  classical
  let N : α → Finset β := fun a => Finset.univ.filter (fun b => 0 < M a b)
  have hN : ∀ a b, b ∈ N a ↔ 0 < M a b := by intro a b; simp [N]
  let 𝒩 : Finset (Finset β) := (Finset.univ.filter (fun a => (N a).Nonempty)).image N
  have hmem𝒩 : ∀ X, X ∈ 𝒩 ↔ ∃ a, (N a).Nonempty ∧ N a = X := by intro X; simp [𝒩]
  have hNeq : ∀ a a' b, 0 < M a b → 0 < M a' b → N a = N a' := by
    intro a a' b h1 h2
    ext b'
    rw [hN, hN]
    constructor
    · intro h3; exact hrect a a' b b' h1 h3 h2
    · intro h3; exact hrect a' a b b' h2 h3 h1
  let e : Fin 𝒩.card ≃ 𝒩 := 𝒩.equivFin.symm
  have hpos : ∀ i, ∀ a₀ ∈ {a | N a = (e i).1}, ∀ b₀ ∈ ((e i).1 : Set β), 0 < M a₀ b₀ := by
    intro i a₀ ha₀ b₀ hb₀
    have : b₀ ∈ N a₀ := by rw [show N a₀ = (e i).1 from ha₀]; exact hb₀
    exact (hN _ _).mp this
  refine ⟨𝒩.card, fun i => {a | N a = (e i).1}, fun i => ((e i).1 : Set β), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨a, -, ha⟩ := (hmem𝒩 _).mp (e i).2
    exact ⟨a, ha⟩
  · intro i
    obtain ⟨a, hne, ha⟩ := (hmem𝒩 _).mp (e i).2
    show ((↑(e i) : Finset β) : Set β).Nonempty
    rw [← ha]; exact Finset.coe_nonempty.mpr hne
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro a hai haj
    apply hij
    apply e.injective
    apply Subtype.ext
    exact (show N a = (e i).1 from hai).symm.trans haj
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    intro b hbi hbj
    apply hij
    apply e.injective
    apply Subtype.ext
    obtain ⟨a, -, ha⟩ := (hmem𝒩 _).mp (e i).2
    obtain ⟨a', -, ha'⟩ := (hmem𝒩 _).mp (e j).2
    have hbi' : b ∈ N a := by rw [ha]; exact hbi
    have hbj' : b ∈ N a' := by rw [ha']; exact hbj
    rw [← ha, ← ha']
    exact hNeq a a' b ((hN a b).mp hbi') ((hN a' b).mp hbj')
  · intro a b
    constructor
    · intro hab
      have hne : (N a).Nonempty := ⟨b, (hN a b).mpr hab⟩
      have hin : N a ∈ 𝒩 := (hmem𝒩 _).mpr ⟨a, hne, rfl⟩
      refine ⟨e.symm ⟨N a, hin⟩, ?_, ?_⟩
      · simp
      · simp only [Equiv.apply_symm_apply, Finset.mem_coe]
        exact (hN a b).mpr hab
    · rintro ⟨i, hai, hbi⟩
      exact hpos i a hai b hbi
  · intro i a hai a' ha'i b hbi b' hb'i
    rw [heq a b a b' (hpos i a hai b hbi) (hpos i a hai b' hb'i),
      heq a' b' a' b (hpos i a' ha'i b' hb'i) (hpos i a' ha'i b hbi)]

end P2M_654d8a61

open P2M_654d8a61 in
theorem solution {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] (H : Template D) (hH : Conservative H)
    (hM : HasMaltsev H) (I : Instance H) (U : Fin I.n → Finset D) (hU : ∀ v, (U v).card ≤ 2)
    (hres : ∀ σ, I.Sat σ → ∀ v, σ v ∈ U v) :
    (∀ lab : Fin I.n → D → ZMod 2, (∀ v, Set.InjOn (lab v) (U v)) →
      {x : Fin I.n → ZMod 2 | ∃ σ, I.Sat σ ∧ x = fun v => lab v (σ v)}.Nonempty →
      ∃ (e : Fin I.n → ZMod 2) (V : Submodule (ZMod 2) (Fin I.n → ZMod 2)),
        {x : Fin I.n → ZMod 2 | ∃ σ, I.Sat σ ∧ x = fun v => lab v (σ v)} = {x | x - e ∈ V}) ∧
    (∀ (S : Finset (Fin I.n)) (σ₁ σ₂ : Fin I.n → D), I.Sat σ₁ → I.Sat σ₂ →
      Nat.card {σ : Fin I.n → D // I.Sat σ ∧ ∀ v ∈ S, σ v = σ₁ v} =
        Nat.card {σ : Fin I.n → D // I.Sat σ ∧ ∀ v ∈ S, σ v = σ₂ v}) ∧
    (∀ x y : Fin I.n, x ≠ y →
      BlockRankOne (fun a b : D => Nat.card {σ : Fin I.n → D // I.Sat σ ∧ σ x = a ∧ σ y = b})) := by
  obtain ⟨h, hMal, hpol⟩ := hM
  have hc : ∀ x y : D, h x y x = x ∨ h x y x = y := by
    intro x y
    rcases cons_h hH h hpol x y x with h1 | h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1
    · exact Or.inl h1
  have hxxy : ∀ x y, mterm h x x y = y := fun x y => (mterm_id h hMal hc x y).1
  have hxyy : ∀ x y, mterm h x y y = x := fun x y => (mterm_id h hMal hc x y).2.1
  have hxyx : ∀ x y, mterm h x y x = y := fun x y => (mterm_id h hMal hc x y).2.2
  have hsat : ∀ σ₁ σ₂ σ₃, I.Sat σ₁ → I.Sat σ₂ → I.Sat σ₃ →
      I.Sat (fun v => mterm h (σ₁ v) (σ₂ v) (σ₃ v)) :=
    fun σ₁ σ₂ σ₃ h1 h2 h3 => sat_mterm h hpol I σ₁ σ₂ σ₃ h1 h2 h3
  have hlab : ∀ (lab : Fin I.n → D → ZMod 2) (v : Fin I.n) (a b c : D), a ∈ U v → b ∈ U v →
      c ∈ U v → lab v (mterm h a b c) = lab v a + lab v b + lab v c := by
    intro lab v a b c ha hb hc'
    rcases two_eq (hU v) ha hb hc' with rfl | rfl | rfl
    · rw [hxxy, zmod2_a]
    · rw [hxyy, zmod2_b]
    · rw [hxyx, zmod2_c]
  have hinv : ∀ (v : Fin I.n) (a b c : D), a ∈ U v → b ∈ U v → c ∈ U v →
      mterm h (mterm h a b c) c b = a := by
    intro v a b c ha hb hc'
    rcases two_eq (hU v) ha hb hc' with rfl | rfl | rfl
    · rw [hxxy, hxxy]
    · rw [hxyy, hxyy]
    · rw [hxyx, hxyx]
  have part2 : ∀ (S : Finset (Fin I.n)) (σ₁ σ₂ : Fin I.n → D), I.Sat σ₁ → I.Sat σ₂ →
      Nat.card {σ : Fin I.n → D // I.Sat σ ∧ ∀ v ∈ S, σ v = σ₁ v} =
        Nat.card {σ : Fin I.n → D // I.Sat σ ∧ ∀ v ∈ S, σ v = σ₂ v} := by
    intro S σ₁ σ₂ h1 h2
    apply Nat.card_congr
    exact {
      toFun := fun σ => ⟨fun v => mterm h (σ.1 v) (σ₁ v) (σ₂ v), hsat _ _ _ σ.2.1 h1 h2,
        fun v hv => by simp only; rw [σ.2.2 v hv, hxxy]⟩
      invFun := fun σ => ⟨fun v => mterm h (σ.1 v) (σ₂ v) (σ₁ v), hsat _ _ _ σ.2.1 h2 h1,
        fun v hv => by simp only; rw [σ.2.2 v hv, hxxy]⟩
      left_inv := fun σ => Subtype.ext (funext fun v =>
        hinv v _ _ _ (hres _ σ.2.1 v) (hres _ h1 v) (hres _ h2 v))
      right_inv := fun σ => Subtype.ext (funext fun v =>
        hinv v _ _ _ (hres _ σ.2.1 v) (hres _ h2 v) (hres _ h1 v)) }
  refine ⟨?_, part2, ?_⟩
  · intro lab _ hne
    obtain ⟨e, he⟩ := hne
    set X := {x : Fin I.n → ZMod 2 | ∃ σ, I.Sat σ ∧ x = fun v => lab v (σ v)} with hX
    have hclos : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ∀ x₃ ∈ X, x₁ + x₂ + x₃ ∈ X := by
      rintro _ ⟨σ₁, h1, rfl⟩ _ ⟨σ₂, h2, rfl⟩ _ ⟨σ₃, h3, rfl⟩
      refine ⟨fun v => mterm h (σ₁ v) (σ₂ v) (σ₃ v), hsat _ _ _ h1 h2 h3, ?_⟩
      funext v
      simp only [Pi.add_apply]
      rw [hlab lab v _ _ _ (hres _ h1 v) (hres _ h2 v) (hres _ h3 v)]
    let V : Submodule (ZMod 2) (Fin I.n → ZMod 2) :=
      { carrier := {w | w + e ∈ X}
        add_mem' := by
          intro u w hu hw
          have := hclos _ hu _ he _ hw
          simp only [Set.mem_ofPred_eq]
          convert this using 1
          funext v
          simp only [Pi.add_apply]
          exact (zmod2_d _ _ _).symm
        zero_mem' := by simpa using he
        smul_mem' := by
          intro c w hw
          rcases zmod2_e c with rfl | rfl
          · simpa using he
          · simpa using hw }
    refine ⟨e, V, ?_⟩
    ext x
    show x ∈ X ↔ (x - e) + e ∈ X
    rw [sub_add_cancel]
  · intro x y hxy
    apply blockRankOne_of
    · intro a a' b b' hab hab' ha'b
      obtain ⟨⟨⟨σ1, hs1, hx1, hy1⟩⟩, -⟩ := Nat.card_pos_iff.mp hab
      obtain ⟨⟨⟨σ2, hs2, hx2, hy2⟩⟩, -⟩ := Nat.card_pos_iff.mp hab'
      obtain ⟨⟨⟨σ3, hs3, hx3, hy3⟩⟩, -⟩ := Nat.card_pos_iff.mp ha'b
      refine Nat.card_pos_iff.mpr ⟨⟨⟨fun v => mterm h (σ3 v) (σ1 v) (σ2 v),
        hsat _ _ _ hs3 hs1 hs2, ?_, ?_⟩⟩, inferInstance⟩
      · simp only; rw [hx3, hx1, hx2, hxyy]
      · simp only; rw [hy3, hy1, hy2, hxxy]
    · intro a b a' b' hab ha'b'
      obtain ⟨⟨⟨σ1, hs1, hx1, hy1⟩⟩, -⟩ := Nat.card_pos_iff.mp hab
      obtain ⟨⟨⟨σ2, hs2, hx2, hy2⟩⟩, -⟩ := Nat.card_pos_iff.mp ha'b'
      have e1 : {σ : Fin I.n → D // I.Sat σ ∧ σ x = a ∧ σ y = b} ≃
          {σ : Fin I.n → D // I.Sat σ ∧ ∀ v ∈ ({x, y} : Finset (Fin I.n)), σ v = σ1 v} :=
        Equiv.subtypeEquivRight (fun σ => by simp [hx1, hy1])
      have e2 : {σ : Fin I.n → D // I.Sat σ ∧ σ x = a' ∧ σ y = b'} ≃
          {σ : Fin I.n → D // I.Sat σ ∧ ∀ v ∈ ({x, y} : Finset (Fin I.n)), σ v = σ2 v} :=
        Equiv.subtypeEquivRight (fun σ => by simp [hx2, hy2])
      rw [Nat.card_congr e1, Nat.card_congr e2]
      exact part2 _ σ1 σ2 hs1 hs2
