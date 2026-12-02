-- Prove2me | solution 1 for FullRankSmallSetQLTC.IndependentChecks.lemma_2_1
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T03:04:12.042923+00:00
-- url     : https://prove2.me/submissions/cadd42af-1278-4b67-9092-be71380a98cc

import Mathlib
import Definitions.hex_17.hex_8b.Def_FullRankSmallSetQLTC_IndependentChecks_Graph
import Definitions.hex_21.hex_47.Def_FullRankSmallSetQLTC_IndependentChecks_BalancedProduct

section
set_option autoImplicit false

namespace FullRankSmallSetQLTC.IndependentChecks.Dev.L21

open MulAction

theorem out_rel {G X : Type*} [Group G] [MulAction G X] (e : X) :
    ∃ h : G, h • e = (Quotient.mk (orbitRel G X) e).out := by
  have := Quotient.mk_out (s := orbitRel G X) e
  have h2 : (Quotient.mk (orbitRel G X) e).out ∈ orbit G e := orbitRel_apply.1 this
  exact h2.imp fun h hh => hh

theorem mk_eq_iff {G X : Type*} [Group G] [MulAction G X] (a b : X) :
    Quotient.mk (orbitRel G X) a = Quotient.mk (orbitRel G X) b ↔ ∃ h : G, h • b = a := by
  rw [Quotient.eq]
  exact orbitRel_apply.trans mem_orbit_iff

open Classical in
theorem core {G E Z0 Z1 : Type*} [Group G] [MulAction G E] [MulAction G Z0] [MulAction G Z1]
    [Fintype E] (isEdge : E → Prop) (hinv : ∀ (g : G) e, isEdge (g • e) ↔ isEdge e)
    (src : E → Z0) (tgt : E → Z1) (hsrc : ∀ (g : G) e, src (g • e) = g • src e)
    (htgt : ∀ (g : G) e, tgt (g • e) = g • tgt e) (hfree : IsFreeAction G Z0) (z0 : Z0) (z1 : Z1) :
    edgeOrbitMatrix G isEdge src tgt (Quotient.mk (orbitRel G Z1) z1)
        (Quotient.mk (orbitRel G Z0) z0) =
      (Nat.card {e : E // isEdge e ∧ src e = z0 ∧
        Quotient.mk (orbitRel G Z1) (tgt e) = Quotient.mk (orbitRel G Z1) z1} : ZMod 2) := by
  unfold edgeOrbitMatrix
  simp only [Matrix.of_apply]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  symm
  apply Finset.card_bij (fun e _ => Quotient.mk (orbitRel G E) e)
  · intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
    obtain ⟨h, hh⟩ := out_rel (G := G) e
    rw [← hh]
    refine ⟨(hinv h e).2 he.1, ?_, ?_⟩
    · rw [hsrc, mk_eq_iff]
      exact ⟨h, by rw [he.2.1]⟩
    · rw [htgt, mk_eq_iff]
      obtain ⟨h', hh'⟩ := (mk_eq_iff _ _).1 he.2.2
      exact ⟨h * h', by rw [mul_smul, hh']⟩
  · intro a ha b hb hab
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 hab
    have : h • z0 = z0 := by
      have := congrArg src hh
      rw [hsrc, hb.2.1, ha.2.1] at this
      exact this
    have h1 := hfree h z0 this
    subst h1
    simpa using hh.symm
  · intro o ho
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ho
    obtain ⟨hadj, hs, ht⟩ := ho
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 hs
    refine ⟨h⁻¹ • o.out, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨(hinv _ _).2 hadj, ?_, ?_⟩
      · rw [hsrc, ← hh]; simp
      · rw [htgt, mk_eq_iff]
        obtain ⟨h', hh'⟩ := (mk_eq_iff _ _).1 ht
        exact ⟨h⁻¹ * h', by rw [mul_smul, hh']⟩
    · show Quotient.mk (orbitRel G E) (h⁻¹ • o.out) = o
      conv_rhs => rw [← Quotient.out_eq o]
      rw [mk_eq_iff]
      exact ⟨h⁻¹, rfl⟩


section Equiv
variable {G : Type*} [Group G] {X Y : Type*} [MulAction G X] [MulAction G Y]

/-- section `o ↦ o.out`: vertex `(x, o.out)` of the block `(X × Y)/G`. -/
noncomputable def bpFunR (x : X) (o : orbitRel.Quotient G Y) : BPVert G X Y :=
  Quotient.mk _ (x, o.out)

theorem bpFunR_bij (hY : IsFreeAction G Y) :
    Function.Bijective (fun p : X × orbitRel.Quotient G Y => bpFunR (G := G) p.1 p.2) := by
  constructor
  · rintro ⟨x, o⟩ ⟨x', o'⟩ hab
    simp only [bpFunR] at hab
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 hab
    simp only [Prod.smul_def, Prod.mk.injEq] at hh
    obtain ⟨h1, h2⟩ := hh
    have hoo : o = o' := by
      have : Quotient.mk (orbitRel G Y) o.out = Quotient.mk (orbitRel G Y) o'.out :=
        (mk_eq_iff _ _).2 ⟨h, h2⟩
      simpa using this
    subst hoo
    have := hY h _ h2
    subst this
    simp at h1
    rw [h1]
  · intro v
    induction v using Quotient.inductionOn with
    | h v =>
      obtain ⟨x, y⟩ := v
      obtain ⟨h, hh⟩ := out_rel (G := G) y
      refine ⟨(h • x, Quotient.mk _ y), ?_⟩
      simp only [bpFunR]
      rw [mk_eq_iff]
      exact ⟨h, by
        simp only [Prod.smul_def, Prod.mk.injEq]
        exact ⟨trivial, hh⟩⟩

noncomputable def bpEquivR (hY : IsFreeAction G Y) :
    (X × orbitRel.Quotient G Y) ≃ BPVert G X Y :=
  Equiv.ofBijective _ (bpFunR_bij hY)

theorem bpEquivR_apply (hY : IsFreeAction G Y) (x : X) (o : orbitRel.Quotient G Y) :
    bpEquivR hY (x, o) = Quotient.mk _ (x, o.out) := rfl

/-- section on the first coordinate. -/
noncomputable def bpFunL (y : Y) (o : orbitRel.Quotient G X) : BPVert G X Y :=
  Quotient.mk _ (o.out, y)

theorem bpFunL_bij (hX : IsFreeAction G X) :
    Function.Bijective (fun p : Y × orbitRel.Quotient G X => bpFunL (G := G) p.1 p.2) := by
  constructor
  · rintro ⟨x, o⟩ ⟨x', o'⟩ hab
    simp only [bpFunL] at hab
    obtain ⟨h, hh⟩ := (mk_eq_iff _ _).1 hab
    simp only [Prod.smul_def, Prod.mk.injEq] at hh
    obtain ⟨h2, h1⟩ := hh
    have hoo : o = o' := by
      have : Quotient.mk (orbitRel G X) o.out = Quotient.mk (orbitRel G X) o'.out :=
        (mk_eq_iff _ _).2 ⟨h, h2⟩
      simpa using this
    subst hoo
    have := hX h _ h2
    subst this
    simp at h1
    rw [h1]
  · intro v
    induction v using Quotient.inductionOn with
    | h v =>
      obtain ⟨y, x⟩ := v
      obtain ⟨h, hh⟩ := out_rel (G := G) y
      refine ⟨(h • x, Quotient.mk _ y), ?_⟩
      simp only [bpFunL]
      rw [mk_eq_iff]
      exact ⟨h, by
        simp only [Prod.smul_def, Prod.mk.injEq]
        exact ⟨hh, trivial⟩⟩

noncomputable def bpEquivL (hX : IsFreeAction G X) :
    (Y × orbitRel.Quotient G X) ≃ BPVert G X Y :=
  Equiv.ofBijective _ (bpFunL_bij hX)

theorem bpEquivL_apply (hX : IsFreeAction G X) (y : Y) (o : orbitRel.Quotient G X) :
    bpEquivL hX (y, o) = Quotient.mk _ (o.out, y) := rfl

end Equiv


section Blocks
variable (G : Type*) [Group G] {A₀ A₁ B₀ B₁ : Type*}
  [MulAction G A₀] [MulAction G A₁] [MulAction G B₀] [MulAction G B₁]
  [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁]

theorem free_prod_right {X Y : Type*} [MulAction G X] [MulAction G Y] (hY : IsFreeAction G Y) :
    IsFreeAction G (X × Y) := by
  intro g p hp
  exact hY g p.2 (congrArg Prod.snd hp)

theorem free_prod_left {X Y : Type*} [MulAction G X] [MulAction G Y] (hX : IsFreeAction G X) :
    IsFreeAction G (X × Y) := by
  intro g p hp
  exact hX g p.1 (congrArg Prod.fst hp)

open Classical in
theorem S_entry (adjA : A₀ → A₁ → Prop) [DecidableRel adjA] (hA : IsInvariantRel G adjA)
    (B : Type*) [MulAction G B] [Fintype B] (hB : IsFreeAction G B)
    (r : A₁) (o : orbitRel.Quotient G B) (l : A₀) (o' : orbitRel.Quotient G B) :
    Smap G adjA B (bpEquivR hB (r, o)) (bpEquivR hB (l, o')) =
      if o = o' then (if adjA l r then 1 else 0) else 0 := by
  rw [bpEquivR_apply, bpEquivR_apply]
  unfold Smap
  refine (core (G := G) (E := A₀ × A₁ × B) (Z0 := A₀ × B) (Z1 := A₁ × B)
    (fun e => adjA e.1 e.2.1) (fun g e => hA g e.1 e.2.1)
    (fun e => (e.1, e.2.2)) (fun e => (e.2.1, e.2.2)) (fun g e => rfl) (fun g e => rfl)
    (free_prod_right G hB) (l, o'.out) (r, o.out)).trans ?_
  by_cases hc : o = o' ∧ adjA l r
  · obtain ⟨rfl, hadj⟩ := hc
    have : Nat.card {e : A₀ × A₁ × B // adjA e.1 e.2.1 ∧ (e.1, e.2.2) = (l, o.out) ∧
          Quotient.mk (orbitRel G (A₁ × B)) (e.2.1, e.2.2) =
            Quotient.mk (orbitRel G (A₁ × B)) (r, o.out)} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨?_⟩, ⟨⟨(l, r, o.out), hadj, rfl, rfl⟩⟩⟩
      rintro ⟨⟨x0, x1, b⟩, hadj', hx, hq⟩ ⟨⟨y0, y1, c⟩, hadj'', hy, hq'⟩
      simp only [Prod.mk.injEq] at hx hy
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hy
      have h1 := (bpFunR_bij hB).1 (a₁ := (x1, o)) (a₂ := (r, o)) hq
      have h2 := (bpFunR_bij hB).1 (a₁ := (y1, o)) (a₂ := (r, o)) hq'
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      rfl
    rw [this]
    simp [hadj]
  · have : Nat.card {e : A₀ × A₁ × B // adjA e.1 e.2.1 ∧ (e.1, e.2.2) = (l, o'.out) ∧
          Quotient.mk (orbitRel G (A₁ × B)) (e.2.1, e.2.2) =
            Quotient.mk (orbitRel G (A₁ × B)) (r, o.out)} = 0 := by
      rw [Nat.card_eq_zero]
      left
      constructor
      rintro ⟨⟨x0, x1, b⟩, hadj', hx, hq⟩
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have := (bpFunR_bij hB).1 (a₁ := (x1, o')) (a₂ := (r, o)) hq
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact hc ⟨rfl, hadj'⟩
    rw [this]
    by_cases ho : o = o'
    · subst ho
      have : ¬ adjA l r := fun h => hc ⟨rfl, h⟩
      simp [this]
    · simp [ho]

open Classical in
theorem T_entry (adjB : B₀ → B₁ → Prop) [DecidableRel adjB] (hB : IsInvariantRel G adjB)
    (A : Type*) [MulAction G A] [Fintype A] (hA : IsFreeAction G A)
    (r : B₁) (o : orbitRel.Quotient G A) (l : B₀) (o' : orbitRel.Quotient G A) :
    Tmap G adjB A (bpEquivL hA (r, o)) (bpEquivL hA (l, o')) =
      if o = o' then (if adjB l r then 1 else 0) else 0 := by
  rw [bpEquivL_apply, bpEquivL_apply]
  unfold Tmap
  refine (core (G := G) (E := A × B₀ × B₁) (Z0 := A × B₀) (Z1 := A × B₁)
    (fun e => adjB e.2.1 e.2.2) (fun g e => hB g e.2.1 e.2.2)
    (fun e => (e.1, e.2.1)) (fun e => (e.1, e.2.2)) (fun g e => rfl) (fun g e => rfl)
    (free_prod_left G hA) (o'.out, l) (o.out, r)).trans ?_
  by_cases hc : o = o' ∧ adjB l r
  · obtain ⟨rfl, hadj⟩ := hc
    have : Nat.card {e : A × B₀ × B₁ // adjB e.2.1 e.2.2 ∧ (e.1, e.2.1) = (o.out, l) ∧
          Quotient.mk (orbitRel G (A × B₁)) (e.1, e.2.2) =
            Quotient.mk (orbitRel G (A × B₁)) (o.out, r)} = 1 := by
      rw [Nat.card_eq_one_iff_unique]
      refine ⟨⟨?_⟩, ⟨⟨(o.out, l, r), hadj, rfl, rfl⟩⟩⟩
      rintro ⟨⟨a, x0, x1⟩, hadj', hx, hq⟩ ⟨⟨c, y0, y1⟩, hadj'', hy, hq'⟩
      simp only [Prod.mk.injEq] at hx hy
      obtain ⟨rfl, rfl⟩ := hx
      obtain ⟨rfl, rfl⟩ := hy
      have h1 := (bpFunL_bij hA).1 (a₁ := (x1, o)) (a₂ := (r, o)) hq
      have h2 := (bpFunL_bij hA).1 (a₁ := (y1, o)) (a₂ := (r, o)) hq'
      simp only [Prod.mk.injEq] at h1 h2
      obtain ⟨rfl, -⟩ := h1
      obtain ⟨rfl, -⟩ := h2
      rfl
    rw [this]
    simp [hadj]
  · have : Nat.card {e : A × B₀ × B₁ // adjB e.2.1 e.2.2 ∧ (e.1, e.2.1) = (o'.out, l) ∧
          Quotient.mk (orbitRel G (A × B₁)) (e.1, e.2.2) =
            Quotient.mk (orbitRel G (A × B₁)) (o.out, r)} = 0 := by
      rw [Nat.card_eq_zero]
      left
      constructor
      rintro ⟨⟨a, x0, x1⟩, hadj', hx, hq⟩
      simp only [Prod.mk.injEq] at hx
      obtain ⟨rfl, rfl⟩ := hx
      have := (bpFunL_bij hA).1 (a₁ := (x1, o')) (a₂ := (r, o)) hq
      simp only [Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      exact hc ⟨rfl, hadj'⟩
    rw [this]
    by_cases ho : o = o'
    · subst ho
      have : ¬ adjB l r := fun h => hc ⟨rfl, h⟩
      simp [this]
    · simp [ho]

end Blocks

end FullRankSmallSetQLTC.IndependentChecks.Dev.L21

namespace FullRankSmallSetQLTC.IndependentChecks

open MulAction Matrix
open Classical in
theorem chk_lemma_2_1 (G : Type*) [Group G] {A₀ A₁ B₀ B₁ : Type*}
    [MulAction G A₀] [MulAction G A₁] [MulAction G B₀] [MulAction G B₁]
    [Fintype A₀] [Fintype A₁] [Fintype B₀] [Fintype B₁]
    [DecidableEq A₀] [DecidableEq A₁] [DecidableEq B₀] [DecidableEq B₁]
    (adjA : A₀ → A₁ → Prop) [DecidableRel adjA] (adjB : B₀ → B₁ → Prop) [DecidableRel adjB]
    (hA₀ : IsFreeAction G A₀) (hA₁ : IsFreeAction G A₁)
    (hB₀ : IsFreeAction G B₀) (hB₁ : IsFreeAction G B₁)
    (hA : IsInvariantRel G adjA) (hB : IsInvariantRel G adjB) :
    (∃ (e₀ : BPVert G A₀ B₀ ≃ A₀ × orbitRel.Quotient G B₀)
        (e₁ : BPVert G A₁ B₀ ≃ A₁ × orbitRel.Quotient G B₀),
        (Smap G adjA B₀).submatrix e₁.symm e₀.symm = blockDiagonal fun _ => adjMatrix adjA) ∧
    (∃ (e₀ : BPVert G A₀ B₁ ≃ A₀ × orbitRel.Quotient G B₁)
        (e₁ : BPVert G A₁ B₁ ≃ A₁ × orbitRel.Quotient G B₁),
        (Smap G adjA B₁).submatrix e₁.symm e₀.symm = blockDiagonal fun _ => adjMatrix adjA) ∧
    (∃ (e₀ : BPVert G A₀ B₀ ≃ B₀ × orbitRel.Quotient G A₀)
        (e₁ : BPVert G A₀ B₁ ≃ B₁ × orbitRel.Quotient G A₀),
        (Tmap G adjB A₀).submatrix e₁.symm e₀.symm = blockDiagonal fun _ => adjMatrix adjB) ∧
    (∃ (e₀ : BPVert G A₁ B₀ ≃ B₀ × orbitRel.Quotient G A₁)
        (e₁ : BPVert G A₁ B₁ ≃ B₁ × orbitRel.Quotient G A₁),
        (Tmap G adjB A₁).submatrix e₁.symm e₀.symm = blockDiagonal fun _ => adjMatrix adjB) := by
  refine ⟨⟨(Dev.L21.bpEquivR hB₀).symm, (Dev.L21.bpEquivR hB₀).symm, ?_⟩,
    ⟨(Dev.L21.bpEquivR hB₁).symm, (Dev.L21.bpEquivR hB₁).symm, ?_⟩,
    ⟨(Dev.L21.bpEquivL hA₀).symm, (Dev.L21.bpEquivL hA₀).symm, ?_⟩,
    ⟨(Dev.L21.bpEquivL hA₁).symm, (Dev.L21.bpEquivL hA₁).symm, ?_⟩⟩
  · ext ⟨r, o⟩ ⟨l, o'⟩
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Matrix.blockDiagonal_apply, adjMatrix,
      Matrix.of_apply]
    exact Dev.L21.S_entry G adjA hA B₀ hB₀ r o l o'
  · ext ⟨r, o⟩ ⟨l, o'⟩
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Matrix.blockDiagonal_apply, adjMatrix,
      Matrix.of_apply]
    exact Dev.L21.S_entry G adjA hA B₁ hB₁ r o l o'
  · ext ⟨r, o⟩ ⟨l, o'⟩
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Matrix.blockDiagonal_apply, adjMatrix,
      Matrix.of_apply]
    exact Dev.L21.T_entry G adjB hB A₀ hA₀ r o l o'
  · ext ⟨r, o⟩ ⟨l, o'⟩
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, Matrix.blockDiagonal_apply, adjMatrix,
      Matrix.of_apply]
    exact Dev.L21.T_entry G adjB hB A₁ hA₁ r o l o'

end FullRankSmallSetQLTC.IndependentChecks
end

theorem solution : type_of% @FullRankSmallSetQLTC.IndependentChecks.chk_lemma_2_1 := @FullRankSmallSetQLTC.IndependentChecks.chk_lemma_2_1
