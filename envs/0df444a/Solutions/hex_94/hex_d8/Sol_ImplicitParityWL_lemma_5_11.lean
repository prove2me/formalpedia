-- Prove2me | solution 1 for ImplicitParityWL.lemma_5_11
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:33:30.05103+00:00
-- url     : https://prove2.me/submissions/6681a1e5-5a5d-4d6a-bf4e-4df475f90388

import Mathlib
import Definitions.hex_85.hex_62.Def_ImplicitParityWL_Exposure

open ImplicitParityWL

namespace IPWL511

variable {k ℓ : ℕ} {W E : Type*}

lemma inj_card {α γ : Type*} (T : Finset α) (A : Finset γ) (R : α → γ → Prop)
    (hex : ∀ t ∈ T, ∃ col ∈ A, R t col)
    (hinj : ∀ t t' col, t ∈ T → t' ∈ T → R t col → R t' col → t = t') : T.card ≤ A.card := by
  classical
  choose f hf using hex
  rw [← Finset.card_attach]
  refine Finset.card_le_card_of_injOn (fun t => f t.1 t.2) (fun t _ => (hf t.1 t.2).1) ?_
  intro t _ t' _ h
  apply Subtype.ext
  have h1 := (hf t.1 t.2).2
  have h2 := (hf t'.1 t'.2).2
  simp only at h
  rw [← h] at h2
  exact hinj _ _ _ t.2 t'.2 h1 h2

/-! ### addresses -/

lemma mem_supp (a : Address k ℓ) (i : Fin k) : (i, a.1 i) ∈ a.supp :=
  Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩

lemma supp_eq {a : Address k ℓ} {c : Coord k ℓ} (h : c ∈ a.supp) : c.2 = a.1 c.1 := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp h
  rfl

lemma supp_card (a : Address k ℓ) : a.supp.card = k := by
  unfold Address.supp
  rw [Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
  simp

lemma block_eq_sum (c : Address k ℓ) (i : Fin k) : c.1 i = ∑ i' ∈ Finset.univ.erase i, c.1 i' := by
  have h2 := c.2
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at h2
  have h3 : c.1 i + c.1 i = 0 := by
    funext r
    exact CharTwo.add_self_eq_zero _
  calc c.1 i = c.1 i + (c.1 i + ∑ i' ∈ Finset.univ.erase i, c.1 i') := by rw [h2, add_zero]
    _ = (c.1 i + c.1 i) + ∑ i' ∈ Finset.univ.erase i, c.1 i' := by rw [add_assoc]
    _ = _ := by rw [h3, zero_add]

lemma addr_union {a a' : Address k ℓ} (hne : a ≠ a') : k + 2 ≤ (a.supp ∪ a'.supp).card := by
  have h1 : ∃ i, a.1 i ≠ a'.1 i := by
    by_contra hc
    push_neg at hc
    exact hne (Subtype.ext (funext hc))
  obtain ⟨i, hi⟩ := h1
  have h2 : ∃ i', i' ≠ i ∧ a.1 i' ≠ a'.1 i' := by
    by_contra hc
    push_neg at hc
    apply hi
    rw [block_eq_sum a i, block_eq_sum a' i]
    exact Finset.sum_congr rfl (fun i' hi' => hc i' (Finset.mem_erase.mp hi').1)
  obtain ⟨i', hii, hi'⟩ := h2
  have hx : (i, a'.1 i) ∉ a.supp := fun h => hi (supp_eq h).symm
  have hy : (i', a'.1 i') ∉ a.supp := fun h => hi' (supp_eq h).symm
  have hxy : (i, a'.1 i) ∉ insert (i', a'.1 i') a.supp := by
    rw [Finset.mem_insert]
    rintro (h | h)
    · exact hii (congrArg Prod.fst h).symm
    · exact hx h
  have hsub : insert (i, a'.1 i) (insert (i', a'.1 i') a.supp) ⊆ a.supp ∪ a'.supp := by
    intro c hc
    rw [Finset.mem_insert, Finset.mem_insert] at hc
    rcases hc with rfl | rfl | hc
    · exact Finset.mem_union_right _ (mem_supp a' i)
    · exact Finset.mem_union_right _ (mem_supp a' i')
    · exact Finset.mem_union_left _ hc
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hxy, Finset.card_insert_of_notMem hy, supp_card] at this
  omega

lemma act_supp (ψ : BlockPerm k ℓ) (a : Address k ℓ) {c : Coord k ℓ} (hc : c ∈ a.supp) :
    ψ.toPerm c ∈ (ψ.act a).supp := by
  obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hc
  have : ψ.toPerm (i, a.1 i) = (ψ.f i, (ψ.act a).1 (ψ.f i)) := by
    show (ψ.f i, a.1 i + ψ.δ i) = (ψ.f i, a.1 (ψ.f.symm (ψ.f i)) + ψ.δ (ψ.f.symm (ψ.f i)))
    simp
  rw [this]
  exact mem_supp _ _

/-! ### colours and witnesses -/

variable (I : ImplicitSystem k ℓ W E)

def Int (col : CColor k ℓ W E) (e : E) (c : Coord k ℓ) : Prop :=
  (∃ h, 1 ≤ h ∧ h ≤ k + 1 ∧ col = CColor.trk e h c) ∨
  (∃ h, 1 ≤ h ∧ h ≤ k + 2 ∧ col = CColor.upd e h c) ∨
  ((I.schema e).third.isSome ∧ (col = CColor.sum e c ∨ col = CColor.junc e c))

def Slot (e : E) (j : Fin 3) (x : W) (ψ : BlockPerm k ℓ) : Prop :=
  (j = 0 ∧ x = (I.schema e).u ∧ ψ = (I.schema e).σ) ∨
  (j = 1 ∧ x = (I.schema e).v ∧ ψ = (I.schema e).τ) ∨
  (j = 2 ∧ (I.schema e).third = some (x, ψ))

def Wit3 (col : CColor k ℓ W E) (j : Fin 3) (v : W) (c : Coord k ℓ) : Prop :=
  (j = 0 ∧ col = CColor.crd v c ∧ c ∈ I.dom v) ∨
  ∃ (e : E) (c₀ : Coord k ℓ) (ψ : BlockPerm k ℓ),
    Int I col e c₀ ∧ c₀ ∈ (I.schema e).dom ∧ Slot I e j v ψ ∧ c = ψ.toPerm c₀

variable {I}

lemma Int_inj {col : CColor k ℓ W E} {e e' : E} {c c' : Coord k ℓ}
    (h1 : Int I col e c) (h2 : Int I col e' c') : e = e' ∧ c = c' := by
  rcases h1 with ⟨h, -, -, rfl⟩ | ⟨h, -, -, rfl⟩ | ⟨-, rfl | rfl⟩ <;>
  rcases h2 with ⟨h', -, -, h2⟩ | ⟨h', -, -, h2⟩ | ⟨-, h2 | h2⟩ <;>
  cases h2 <;> exact ⟨rfl, rfl⟩

lemma Int_not_crd {v : W} {c c' : Coord k ℓ} {e : E} (h : Int I (CColor.crd v c) e c') : False := by
  rcases h with ⟨h', -, -, h2⟩ | ⟨h', -, -, h2⟩ | ⟨-, h2 | h2⟩ <;> cases h2

lemma Ie_iff {A : Finset (CColor k ℓ W E)} {e : E} {c : Coord k ℓ} :
    I.InternalAt A e c ↔ c ∈ (I.schema e).dom ∧ ∃ col ∈ A, Int I col e c := by
  constructor
  · rintro ⟨hd, ⟨h, h1, h2, hA⟩ | ⟨h, h1, h2, hA⟩ | ⟨hs, hA | hA⟩⟩
    · exact ⟨hd, _, hA, Or.inl ⟨h, h1, h2, rfl⟩⟩
    · exact ⟨hd, _, hA, Or.inr (Or.inl ⟨h, h1, h2, rfl⟩)⟩
    · exact ⟨hd, _, hA, Or.inr (Or.inr ⟨hs, Or.inl rfl⟩)⟩
    · exact ⟨hd, _, hA, Or.inr (Or.inr ⟨hs, Or.inr rfl⟩)⟩
  · rintro ⟨hd, col, hA, ⟨h, h1, h2, rfl⟩ | ⟨h, h1, h2, rfl⟩ | ⟨hs, rfl | rfl⟩⟩
    · exact ⟨hd, Or.inl ⟨h, h1, h2, hA⟩⟩
    · exact ⟨hd, Or.inr (Or.inl ⟨h, h1, h2, hA⟩)⟩
    · exact ⟨hd, Or.inr (Or.inr ⟨hs, Or.inl hA⟩)⟩
    · exact ⟨hd, Or.inr (Or.inr ⟨hs, Or.inr hA⟩)⟩

lemma Iv_fwd {A : Finset (CColor k ℓ W E)} {v : W} {c : Coord k ℓ} (h : c ∈ I.Iv A v) :
    ∃ col ∈ A, ∃ j, Wit3 I col j v c := by
  rcases h with ⟨hd, hA⟩ | ⟨e, c₀, hint, hrole⟩
  · exact ⟨_, hA, 0, Or.inl ⟨rfl, rfl, hd⟩⟩
  · obtain ⟨hd, col, hcol, hI⟩ := Ie_iff.mp hint
    rcases hrole with ⟨hu, hc⟩ | ⟨hv, hc⟩ | ⟨π, ht, hc⟩
    · exact ⟨col, hcol, 0, Or.inr ⟨e, c₀, _, hI, hd, Or.inl ⟨rfl, hu.symm, rfl⟩, hc⟩⟩
    · exact ⟨col, hcol, 1, Or.inr ⟨e, c₀, _, hI, hd, Or.inr (Or.inl ⟨rfl, hv.symm, rfl⟩), hc⟩⟩
    · exact ⟨col, hcol, 2, Or.inr ⟨e, c₀, π, hI, hd, Or.inr (Or.inr ⟨rfl, ht⟩), hc⟩⟩

lemma slot_fun {e : E} {j : Fin 3} {x x' : W} {ψ ψ' : BlockPerm k ℓ}
    (h1 : Slot I e j x ψ) (h2 : Slot I e j x' ψ') : x = x' ∧ ψ = ψ' := by
  rcases h1 with ⟨hj, hx, hψ⟩ | ⟨hj, hx, hψ⟩ | ⟨hj, ht⟩ <;>
  rcases h2 with ⟨hj', hx', hψ'⟩ | ⟨hj', hx', hψ'⟩ | ⟨hj', ht'⟩ <;> subst hj
  · exact ⟨hx.trans hx'.symm, hψ.trans hψ'.symm⟩
  · exact absurd hj' (by decide)
  · exact absurd hj' (by decide)
  · exact absurd hj' (by decide)
  · exact ⟨hx.trans hx'.symm, hψ.trans hψ'.symm⟩
  · exact absurd hj' (by decide)
  · exact absurd hj' (by decide)
  · exact absurd hj' (by decide)
  · rw [ht] at ht'
    simpa using ht'

lemma slot_role {e : E} {j j' : Fin 3} {x : W} {ψ ψ' : BlockPerm k ℓ}
    (h1 : Slot I e j x ψ) (h2 : Slot I e j' x ψ') : j = j' := by
  have w1 := (I.wf e).u_ne_v
  have w2 := (I.wf e).third_ne
  rcases h1 with ⟨hj, hx, hψ⟩ | ⟨hj, hx, hψ⟩ | ⟨hj, ht⟩ <;>
  rcases h2 with ⟨hj', hx', hψ'⟩ | ⟨hj', hx', hψ'⟩ | ⟨hj', ht'⟩ <;> subst hj <;> subst hj'
  · rfl
  · exact absurd (hx.symm.trans hx') w1
  · exact absurd hx (w2 _ _ ht').1
  · exact absurd (hx'.symm.trans hx) w1
  · rfl
  · exact absurd hx (w2 _ _ ht').2
  · exact absurd hx' (w2 _ _ ht).1
  · exact absurd hx' (w2 _ _ ht).2
  · rfl

lemma slot_locs {e : E} {j : Fin 3} {x : W} {ψ : BlockPerm k ℓ} (h : Slot I e j x ψ) :
    x ∈ (I.schema e).locs := by
  rcases h with ⟨-, hx, -⟩ | ⟨-, hx, -⟩ | ⟨-, ht⟩
  · exact Or.inl hx
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr ⟨_, ht⟩)

lemma wit_fun {col : CColor k ℓ W E} {j : Fin 3} {v v' : W} {c c' : Coord k ℓ}
    (h1 : Wit3 I col j v c) (h2 : Wit3 I col j v' c') : v = v' ∧ c = c' := by
  rcases h1 with ⟨-, rfl, -⟩ | ⟨e, c₀, ψ, hI, -, hs, rfl⟩
  · rcases h2 with ⟨-, h, -⟩ | ⟨e', c₀', ψ', hI', -, hs', rfl⟩
    · cases h; exact ⟨rfl, rfl⟩
    · exact (Int_not_crd hI').elim
  · rcases h2 with ⟨-, rfl, -⟩ | ⟨e', c₀', ψ', hI', -, hs', rfl⟩
    · exact (Int_not_crd hI).elim
    · obtain ⟨rfl, rfl⟩ := Int_inj hI hI'
      obtain ⟨rfl, rfl⟩ := slot_fun hs hs'
      exact ⟨rfl, rfl⟩

lemma wit_at_loc {col : CColor k ℓ W E} {j j' : Fin 3} {v : W} {c c' : Coord k ℓ}
    (h1 : Wit3 I col j v c) (h2 : Wit3 I col j' v c') : c = c' := by
  rcases h1 with ⟨-, rfl, -⟩ | ⟨e, c₀, ψ, hI, -, hs, rfl⟩
  · rcases h2 with ⟨-, h, -⟩ | ⟨e', c₀', ψ', hI', -, hs', rfl⟩
    · cases h; rfl
    · exact (Int_not_crd hI').elim
  · rcases h2 with ⟨-, rfl, -⟩ | ⟨e', c₀', ψ', hI', -, hs', rfl⟩
    · exact (Int_not_crd hI).elim
    · obtain ⟨rfl, rfl⟩ := Int_inj hI hI'
      have := slot_role hs hs'
      subst this
      obtain ⟨-, rfl⟩ := slot_fun hs hs'
      rfl

lemma two_loc {col : CColor k ℓ W E} {j1 j2 j j' : Fin 3} {x x' : W} {cx cx' : Coord k ℓ}
    {e : E} {ψ ψ' : BlockPerm k ℓ}
    (h1 : Wit3 I col j1 x cx) (h2 : Wit3 I col j2 x' cx') (hne : x ≠ x')
    (hs : Slot I e j x ψ) (hs' : Slot I e j' x' ψ') :
    ∃ c₀, Int I col e c₀ ∧ cx = ψ.toPerm c₀ ∧ cx' = ψ'.toPerm c₀ := by
  rcases h1 with ⟨-, rfl, -⟩ | ⟨e₁, c₀, ψ₁, hI, -, hs₁, rfl⟩
  · rcases h2 with ⟨-, h, -⟩ | ⟨e', c₀', ψ₂, hI', -, hs₂, rfl⟩
    · cases h; exact absurd rfl hne
    · exact (Int_not_crd hI').elim
  · rcases h2 with ⟨-, rfl, -⟩ | ⟨e₂, c₀', ψ₂, hI', -, hs₂, rfl⟩
    · exact (Int_not_crd hI).elim
    · obtain ⟨rfl, rfl⟩ := Int_inj hI hI'
      have he : e₁ = e := by
        by_contra hee
        exact hne (I.share e₁ e hee ⟨slot_locs hs₁, slot_locs hs⟩ ⟨slot_locs hs₂, slot_locs hs'⟩)
      subst he
      have r1 := slot_role hs₁ hs
      subst r1
      have r2 := slot_role hs₂ hs'
      subst r2
      obtain ⟨-, rfl⟩ := slot_fun hs₁ hs
      obtain ⟨-, rfl⟩ := slot_fun hs₂ hs'
      exact ⟨c₀, hI, rfl, rfl⟩

lemma mem_equation {e : E} {a : Address k ℓ} {Z : W × Address k ℓ}
    (h : Z ∈ (I.schema e).equation a) : ∃ j x ψ, Slot I e j x ψ ∧ Z = (x, ψ.act a) := by
  unfold EquationSchema.equation at h
  split at h
  · rename_i ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨0, _, _, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨1, _, _, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), rfl⟩
  · rename_i w π ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨0, _, _, Or.inl ⟨rfl, rfl, rfl⟩, rfl⟩
    · exact ⟨1, _, _, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩), rfl⟩
    · exact ⟨2, _, _, Or.inr (Or.inr ⟨rfl, ht⟩), rfl⟩

lemma card_Iv_le {A : Finset (CColor k ℓ W E)} {v : W} (T : Finset (Coord k ℓ))
    (hT : (T : Set (Coord k ℓ)) ⊆ I.Iv A v) : T.card ≤ A.card :=
  inj_card T A (fun c col => ∃ j, Wit3 I col j v c) (fun _ hc => Iv_fwd (hT hc))
    (fun _ _ _ _ _ h h' => by
      obtain ⟨j, h⟩ := h
      obtain ⟨j', h'⟩ := h'
      exact wit_at_loc h h')

lemma one_per_loc (hk : 3 ≤ k) {A : Finset (CColor k ℓ W E)} (hA : A.card ≤ k + 1) (v : W)
    (a a' : Address k ℓ) (h : (v, a) ∈ I.Var A) (h' : (v, a') ∈ I.Var A) : a = a' := by
  by_contra hne
  have h1 := addr_union hne
  have h2 := card_Iv_le (I := I) (A := A) (v := v) (a.supp ∪ a'.supp) (by
    rw [Finset.coe_union]
    exact Set.union_subset h h')
  omega


lemma act_supp_inv (ψ : BlockPerm k ℓ) (a : Address k ℓ) {c : Coord k ℓ}
    (hc : c ∈ (ψ.act a).supp) : ∃ c₀ ∈ a.supp, c = ψ.toPerm c₀ := by
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hc
  refine ⟨(ψ.f.symm j, a.1 (ψ.f.symm j)), mem_supp a _, ?_⟩
  show (j, a.1 (ψ.f.symm j) + ψ.δ (ψ.f.symm j)) =
    (ψ.f (ψ.f.symm j), a.1 (ψ.f.symm j) + ψ.δ (ψ.f.symm j))
  simp

lemma eq_vars_exposed {A : Finset (CColor k ℓ W E)} {e : E} {a : Address k ℓ}
    (hs : (a.supp : Set (Coord k ℓ)) ⊆ I.Ie A e) {Z : W × Address k ℓ}
    (hZ : Z ∈ (I.schema e).equation a) : Z ∈ I.Var A := by
  obtain ⟨j, x, ψ, hsl, rfl⟩ := mem_equation hZ
  intro c hc
  obtain ⟨c₀, hc₀, rfl⟩ := act_supp_inv ψ a (Finset.mem_coe.mp hc)
  refine Or.inr ⟨e, c₀, hs (Finset.mem_coe.mpr hc₀), ?_⟩
  rcases hsl with ⟨-, rfl, rfl⟩ | ⟨-, rfl, rfl⟩ | ⟨-, ht⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact Or.inr (Or.inr ⟨ψ, ht, rfl⟩)

section generic
open scoped Classical
variable {V : Type*} (P : ParitySystem V)

lemma K_mono1 (r : ℕ) : P.K r ⊆ P.K (r + 1) := Set.subset_union_left

lemma K_derive {h : Finset V} (hh : h ∈ P.eqs) {Y : V} (hY : Y ∈ h) (b : V → ZMod 2) (r : ℕ)
    (hall : ∀ Z ∈ h.erase Y, (Z, b Z) ∈ P.K r) : (Y, ∑ Z ∈ h.erase Y, b Z) ∈ P.K (r + 1) :=
  Or.inr ⟨h, hh, hY, b, hall, rfl⟩

lemma zmod2_cases : ∀ b b' : ZMod 2, b ≠ b' → (b = 0 ∧ b' = 1) ∨ (b = 1 ∧ b' = 0) := by decide

lemma zmod2_flip : ∀ x t : ZMod 2, x + t ≠ 0 → x + 1 + t = 0 := by decide

lemma K_unique {r : ℕ} (hcf : P.ConflictFree r) {X : V} {b b' : ZMod 2}
    (h1 : (X, b) ∈ P.K r) (h2 : (X, b') ∈ P.K r) : b = b' := by
  by_contra hne
  rcases zmod2_cases b b' hne with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact hcf ⟨X, h1, h2⟩
  · exact hcf ⟨X, h2, h1⟩

lemma extend (VA : Set V) (EA : Set (Finset V)) (α : V → ZMod 2) (r : ℕ)
    (hcf : P.ConflictFree (r + 1))
    (hagree : ∀ X b, (X, b) ∈ P.K (r + 1) → X ∈ VA → α X = b)
    (hE1 : ∀ h h', h ∈ EA → h' ∈ EA → h = h')
    (hEeq : EA ⊆ P.eqs)
    (hdich : ∀ h ∈ EA, ((∀ Z ∈ h, Z ∈ VA) ∧ ∑ X ∈ h, α X = 0) ∨
      (∀ X Y, X ∈ h → Y ∈ h → X ∈ VA → Y ∈ VA → X = Y)) :
    ∃ α' : V → ZMod 2, (∀ X ∈ VA, α' X = α X) ∧ (∀ h ∈ EA, ∑ X ∈ h, α' X = 0) ∧
      (∀ X b, (X, b) ∈ P.K r → α' X = b) := by
  let β : V → ZMod 2 := fun X => if X ∈ VA then α X else if (X, (1 : ZMod 2)) ∈ P.K r then 1 else 0
  have hβA : ∀ X ∈ VA, β X = α X := fun X hX => if_pos hX
  have hβ : ∀ X b, (X, b) ∈ P.K r → β X = b := by
    intro X b hK
    by_cases hX : X ∈ VA
    · rw [hβA X hX]
      exact hagree X b (K_mono1 P r hK) hX
    · show (if X ∈ VA then α X else if (X, (1 : ZMod 2)) ∈ P.K r then 1 else 0) = b
      rw [if_neg hX]
      by_cases h1 : (X, (1 : ZMod 2)) ∈ P.K r
      · rw [if_pos h1]
        exact K_unique P hcf (K_mono1 P r h1) (K_mono1 P r hK)
      · rw [if_neg h1]
        by_contra hne
        rcases zmod2_cases 0 b hne with ⟨-, rfl⟩ | ⟨h0, -⟩
        · exact h1 hK
        · exact zero_ne_one h0
  by_cases hgood : ∀ h ∈ EA, ∑ X ∈ h, β X = 0
  · exact ⟨β, hβA, hgood, hβ⟩
  · push_neg at hgood
    obtain ⟨h, hh, hsum⟩ := hgood
    have hZ : ∃ Z ∈ h, Z ∉ VA ∧ ∀ b, (Z, b) ∉ P.K r := by
      by_contra hc
      push_neg at hc
      apply hsum
      rcases hdich h hh with ⟨hall, hs⟩ | hone
      · rw [← hs]
        exact Finset.sum_congr rfl (fun X hX => hβA X (hall X hX))
      · have hYex : ∃ Y ∈ h, ∀ Z ∈ h.erase Y, Z ∉ VA := by
          by_cases hex : ∃ Y ∈ h, Y ∈ VA
          · obtain ⟨Y, hY, hYV⟩ := hex
            refine ⟨Y, hY, fun Z hZ hZV => ?_⟩
            rw [Finset.mem_erase] at hZ
            exact hZ.1 (hone Z Y hZ.2 hY hZV hYV)
          · push_neg at hex
            have hne : h.Nonempty := by
              rw [← Finset.card_pos]
              rcases P.eqs_card h (hEeq hh) with h2 | h2 <;> omega
            obtain ⟨Y, hY⟩ := hne
            exact ⟨Y, hY, fun Z hZ => hex Z (Finset.mem_erase.mp hZ).2⟩
        obtain ⟨Y, hY, hrest⟩ := hYex
        have hfacts : ∀ Z ∈ h.erase Y, (Z, β Z) ∈ P.K r := by
          intro Z hZ
          obtain ⟨b, hb⟩ := hc Z (Finset.mem_erase.mp hZ).2 (hrest Z hZ)
          rw [hβ Z b hb]
          exact hb
        have hder := K_derive P (hEeq hh) hY β r hfacts
        have hYs : β Y = ∑ Z ∈ h.erase Y, β Z := by
          by_cases hYV : Y ∈ VA
          · rw [hβA Y hYV]
            exact hagree Y _ hder hYV
          · obtain ⟨b, hb⟩ := hc Y hY hYV
            rw [hβ Y b hb]
            exact K_unique P hcf (K_mono1 P r hb) hder
        rw [← Finset.add_sum_erase h β hY, ← hYs]
        exact CharTwo.add_self_eq_zero _
    obtain ⟨Z, hZh, hZV, hZK⟩ := hZ
    refine ⟨Function.update β Z (β Z + 1), ?_, ?_, ?_⟩
    · intro X hX
      have : X ≠ Z := fun hXZ => hZV (hXZ ▸ hX)
      rw [Function.update_of_ne this]
      exact hβA X hX
    · intro h' hh'
      rw [hE1 h' h hh' hh]
      rw [← Finset.add_sum_erase h β hZh] at hsum
      rw [← Finset.add_sum_erase h _ hZh, Function.update_self]
      have : ∑ X ∈ h.erase Z, Function.update β Z (β Z + 1) X = ∑ X ∈ h.erase Z, β X := by
        apply Finset.sum_congr rfl
        intro X hX
        rw [Function.update_of_ne (Finset.mem_erase.mp hX).1]
      rw [this]
      exact zmod2_flip _ _ hsum
    · intro X b hK
      have : X ≠ Z := fun hXZ => hZK b (hXZ ▸ hK)
      rw [Function.update_of_ne this]
      exact hβ X b hK

end generic

end IPWL511


open IPWL511 in
theorem IPWL511.l59 (k ℓ : ℕ) (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) {W E : Type} [Fintype W] [Fintype E]
    [DecidableEq (CColor k ℓ W E)] (I : ImplicitSystem k ℓ W E) (A : Finset (CColor k ℓ W E)) :
    (A.card ≤ k + 1 →
      (∀ (v : W) (a a' : Address k ℓ), (v, a) ∈ I.Var A → (v, a') ∈ I.Var A → a = a') ∧
      (I.Var A).encard ≤ 4 ∧ (I.Eqs A).encard ≤ 1) ∧
    (A.card ≤ k → ∀ (A₀ : CColor k ℓ W E) (h : Finset (W × Address k ℓ)),
      h ∉ I.Eqs A → h ∈ I.Eqs (insert A₀ A) → ((h : Set (W × Address k ℓ)) ∩ I.Var A).encard ≤ 1) := by
  classical
  refine ⟨fun hA => ⟨one_per_loc hk hA, ?_, ?_⟩, ?_⟩
  · -- at most four exposed variables
    by_contra hc
    rw [not_le] at hc
    have h5 : ((5 : ℕ) : ℕ∞) ≤ (I.Var A).encard := by
      have := Order.add_one_le_of_lt hc
      exact le_trans (by norm_num) this
    obtain ⟨t, hts, htc⟩ := Set.exists_subset_encard_eq h5
    have htfin : t.Finite := Set.finite_of_encard_eq_coe htc
    have hcard : htfin.toFinset.card = 5 := by
      rw [htfin.encard_eq_coe_toFinset_card] at htc
      exact_mod_cast htc
    let eqv := Finset.equivFinOfCardEq hcard
    let g : Fin 5 → W × Address k ℓ := fun i => (eqv.symm i).1
    have hg : ∀ i, g i ∈ I.Var A := fun i => hts (htfin.mem_toFinset.mp (eqv.symm i).2)
    have hginj : Function.Injective g := fun i i' h =>
      eqv.symm.injective (Subtype.ext h)
    have key := inj_card (Finset.univ.sigma (fun i : Fin 5 => (g i).2.supp))
      (A ×ˢ (Finset.univ : Finset (Fin 3)))
      (fun t cj => Wit3 I cj.1 cj.2 (g t.1).1 t.2) ?_ ?_
    · rw [Finset.card_sigma, Finset.card_product] at key
      simp only [supp_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at key
      omega
    · rintro ⟨i, c⟩ hic
      rw [Finset.mem_sigma] at hic
      obtain ⟨col, hcol, j, hW⟩ := Iv_fwd (hg i hic.2)
      exact ⟨(col, j), Finset.mem_product.mpr ⟨hcol, Finset.mem_univ _⟩, hW⟩
    · rintro ⟨i, c⟩ ⟨i', c'⟩ ⟨col, j⟩ _ _ h1 h2
      obtain ⟨hv, hcc⟩ := wit_fun h1 h2
      simp only at hv hcc
      have hi : i = i' := by
        apply hginj
        have e1 := hg i
        have e2 := hg i'
        rcases hgi : g i with ⟨v1, a1⟩
        rcases hgi' : g i' with ⟨v2, a2⟩
        rw [hgi] at e1 hv
        rw [hgi'] at e2 hv
        simp only at hv
        subst hv
        rw [one_per_loc hk hA v1 a1 a2 e1 e2]
      subst hi
      subst hcc
      rfl
  · -- at most one exposed equation
    rw [Set.encard_le_one_iff]
    rintro h h' ⟨e, a, hs, rfl⟩ ⟨e', a', hs', rfl⟩
    have ex : ∀ {e₀ : E} {a₀ : Address k ℓ}, (a₀.supp : Set (Coord k ℓ)) ⊆ I.Ie A e₀ →
        ∀ c ∈ a₀.supp, ∃ col ∈ A, Int I col e₀ c := fun hs₀ c hc => (Ie_iff.mp (hs₀ hc)).2
    by_cases he : e = e'
    · subst he
      by_cases ha : a = a'
      · subst ha; rfl
      · exfalso
        have h1 := addr_union ha
        have h2 := inj_card (a.supp ∪ a'.supp) A (fun c col => Int I col e c)
          (fun c hc => by
            rcases Finset.mem_union.mp hc with hc | hc
            · exact ex hs c hc
            · exact ex hs' c hc)
          (fun _ _ _ _ _ h h' => (Int_inj h h').2)
        omega
    · exfalso
      have h2 := inj_card (a.supp.disjSum a'.supp) A
        (fun t col => Sum.elim (fun c => Int I col e c) (fun c => Int I col e' c) t)
        (fun t ht => by
          rcases Finset.mem_disjSum.mp ht with ⟨c, hc, rfl⟩ | ⟨c, hc, rfl⟩
          · exact ex hs c hc
          · exact ex hs' c hc)
        (fun t t' col _ _ h h' => by
          rcases t with c | c <;> rcases t' with c' | c' <;> simp only [Sum.elim_inl, Sum.elim_inr] at h h'
          · rw [(Int_inj h h').2]
          · exact absurd (Int_inj h h').1 he
          · exact absurd (Int_inj h' h).1 he
          · rw [(Int_inj h h').2])
      rw [Finset.card_disjSum, supp_card, supp_card] at h2
      omega
  · -- newly exposed equations
    rintro hA A₀ h hn ⟨e, a, hsub, rfl⟩
    rw [Set.encard_le_one_iff]
    rintro X Y ⟨hXh, hXV⟩ ⟨hYh, hYV⟩
    by_contra hXY
    apply hn
    refine ⟨e, a, ?_, rfl⟩
    obtain ⟨j, x, ψ, hsl, rfl⟩ := mem_equation (Finset.mem_coe.mp hXh)
    obtain ⟨j', x', ψ', hsl', rfl⟩ := mem_equation (Finset.mem_coe.mp hYh)
    have hxx : x ≠ x' := by
      intro hx
      subst hx
      have hj := slot_role hsl hsl'
      subst hj
      obtain ⟨-, rfl⟩ := slot_fun hsl hsl'
      exact hXY rfl
    have hex : ∀ c ∈ a.supp, ∃ col ∈ A, ∃ j, Wit3 I col j x (ψ.toPerm c) :=
      fun c hc => Iv_fwd (hXV (act_supp ψ a hc))
    choose f hf using hex
    have hFsub : a.supp.attach.image (fun c => f c.1 c.2) ⊆ A := by
      intro col hcol
      obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hcol
      exact (hf c.1 c.2).1
    have hFcard : (a.supp.attach.image (fun c => f c.1 c.2)).card = k := by
      rw [Finset.card_image_of_injective, Finset.card_attach, supp_card]
      intro c c' hcc
      simp only at hcc
      obtain ⟨j1, w1⟩ := (hf c.1 c.2).2
      obtain ⟨j2, w2⟩ := (hf c'.1 c'.2).2
      rw [← hcc] at w2
      exact Subtype.ext (ψ.toPerm.injective (wit_at_loc w1 w2))
    have hFA := Finset.eq_of_subset_of_card_le hFsub (by rw [hFcard]; exact hA)
    intro c' hc'
    have hc'' : c' ∈ a.supp := Finset.mem_coe.mp hc'
    refine Ie_iff.mpr ⟨(Ie_iff.mp (hsub hc')).1, ?_⟩
    obtain ⟨col, hcol, j2, hW'⟩ := Iv_fwd (hYV (act_supp ψ' a hc''))
    rw [← hFA] at hcol
    obtain ⟨c₁, -, rfl⟩ := Finset.mem_image.mp hcol
    obtain ⟨j1, hW⟩ := (hf c₁.1 c₁.2).2
    obtain ⟨c₀, hI, -, h2⟩ := two_loc hW hW' hxx hsl hsl'
    have : c' = c₀ := ψ'.toPerm.injective h2
    subst this
    exact ⟨_, (hf c₁.1 c₁.2).1, hI⟩

open IPWL511 in
theorem solution (k ℓ : ℕ) (hk : 3 ≤ k) (hℓ : 1 ≤ ℓ) {W E : Type} [Fintype W] [Fintype E]
    [DecidableEq (CColor k ℓ W E)] (I : ImplicitSystem k ℓ W E) (A : Finset (CColor k ℓ W E))
    (hA : A.card ≤ k) (A₀ : CColor k ℓ W E) (r : ℕ) (hr : I.toParity.ConflictFree (r + 1))
    (α : W × Address k ℓ → ZMod 2) (hsat : I.SatisfiesExposed A α) (hagree : I.AgreesWith A α (r + 1)) :
    ∃ α' : W × Address k ℓ → ZMod 2, (∀ X ∈ I.Var A, α' X = α X) ∧
      I.SatisfiesExposed (insert A₀ A) α' ∧ I.AgreesWith (insert A₀ A) α' r := by
  have hA' : (insert A₀ A).card ≤ k + 1 := (Finset.card_insert_le _ _).trans (by omega)
  have hE1 : ∀ h h', h ∈ I.Eqs (insert A₀ A) → h' ∈ I.Eqs (insert A₀ A) → h = h' := by
    have := ((l59 k ℓ hk hℓ I (insert A₀ A)).1 hA').2.2
    rw [Set.encard_le_one_iff] at this
    exact this
  have hEeq : I.Eqs (insert A₀ A) ⊆ I.toParity.eqs := by
    rintro h ⟨e, a, hs, rfl⟩
    exact ⟨e, a, fun c hc => (hs (Finset.mem_coe.mpr hc)).1, rfl⟩
  have hdich : ∀ h ∈ I.Eqs (insert A₀ A), ((∀ Z ∈ h, Z ∈ I.Var A) ∧ ∑ X ∈ h, α X = 0) ∨
      (∀ X Y, X ∈ h → Y ∈ h → X ∈ I.Var A → Y ∈ I.Var A → X = Y) := by
    intro h hh
    by_cases hhA : h ∈ I.Eqs A
    · left
      refine ⟨?_, hsat h hhA⟩
      obtain ⟨e, a, hs, rfl⟩ := hhA
      exact fun Z hZ => eq_vars_exposed hs hZ
    · right
      have := (l59 k ℓ hk hℓ I A).2 hA A₀ h hhA hh
      rw [Set.encard_le_one_iff] at this
      exact fun X Y hX hY hXV hYV => this X Y ⟨Finset.mem_coe.mpr hX, hXV⟩ ⟨Finset.mem_coe.mpr hY, hYV⟩
  obtain ⟨α', h1, h2, h3⟩ := extend I.toParity (I.Var A) (I.Eqs (insert A₀ A)) α r hr hagree
    hE1 hEeq hdich
  exact ⟨α', h1, h2, fun X b hK _ => h3 X b hK⟩
