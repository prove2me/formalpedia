-- Prove2me | solution 1 for WeldedTreeHard.observation_4_4
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:37:59.800915+00:00
-- url     : https://prove2.me/submissions/bbf0ad16-ccd8-4657-b1a9-43c449f6ebd1

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace BG89

open WeldedTreeHard

variable {n : ℕ}

/-! ### Support of a vector on a set of basis states -/

/-- `v` is supported on the basis states satisfying `P`. -/
def Supp {X : Type*} (P : X → Prop) (v : Hil X) : Prop := ∀ x, ¬ P x → v x = 0

lemma Supp_zero {X : Type*} (P : X → Prop) : Supp P (0 : Hil X) := by
  intro x _; rfl

lemma Supp_add {X : Type*} {P : X → Prop} {v w : Hil X} (hv : Supp P v) (hw : Supp P w) :
    Supp P (v + w) := by
  intro x hx
  rw [PiLp.add_apply, hv x hx, hw x hx, add_zero]

lemma Supp_smul {X : Type*} {P : X → Prop} (c : ℂ) {v : Hil X} (hv : Supp P v) :
    Supp P (c • v) := by
  intro x hx
  rw [PiLp.smul_apply, hv x hx, smul_zero]

lemma Supp_sum {X ι : Type*} {P : X → Prop} (s : Finset ι) (f : ι → Hil X)
    (h : ∀ i ∈ s, Supp P (f i)) : Supp P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Supp_zero P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Supp_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Supp_ket {X : Type*} [DecidableEq X] {P : X → Prop} (x : X) (hx : P x) :
    Supp P (WeldedPath.ket x) := by
  intro y hy
  have : y ≠ x := fun h => hy (h ▸ hx)
  simp [WeldedPath.ket, PiLp.single_apply, this]

lemma Supp_mono {X : Type*} {P P' : X → Prop} (h : ∀ x, P x → P' x) {v : Hil X} (hv : Supp P v) :
    Supp P' v := fun x hx => hv x (fun hp => hx (h x hp))

lemma diagProj_of_Supp {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (v : Hil X) (hv : Supp P v) : diagProj P v = v := by
  ext y
  unfold diagProj
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WeldedPath.ket,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  by_cases hy : P y
  · rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) h
  · rw [hv y hy]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b ≠ y := by
      rintro rfl; exact hy (Finset.mem_filter.mp hb).2
    simp [Ne.symm hb']

lemma ketTensor_Supp {A X : Type*} {Q : X → Prop} (u : Hil A) (w : Hil X) (hw : Supp Q w) :
    Supp (fun p : A × X => Q p.2) (ketTensor u w) := by
  intro p hp
  show u p.1 * w p.2 = 0
  rw [hw p.2 hp, mul_zero]

lemma inner_ket_left {X : Type*} [Fintype X] [DecidableEq X] (a : X) (v : Hil X) :
    inner ℂ (WeldedPath.ket a) v = v a := by
  simp [WeldedPath.ket, EuclideanSpace.inner_single_left]

lemma partImg_Supp {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {P : X → Prop} (T : Hil A →L[ℂ] Hil A) (a : A) (set : A → X)
    (h : ∀ a', inner ℂ (WeldedPath.ket a') (T (WeldedPath.ket a)) ≠ 0 → P (set a')) :
    Supp P (partImg T a set) := by
  unfold partImg
  apply Supp_sum
  intro a' _
  by_cases ha : inner ℂ (WeldedPath.ket a') (T (WeldedPath.ket a)) = 0
  · rw [ha, zero_smul]; exact Supp_zero P
  · exact Supp_smul _ (Supp_ket _ (h a' ha))

lemma ofBasis_ket {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] (f : X → Hil Y) (p : X) :
    ofBasis f (WeldedPath.ket p) = f p := by
  unfold ofBasis
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_single p]
  · rw [inner_ket_left]; simp [WeldedPath.ket]
  · intro b _ hb
    rw [inner_ket_left]
    simp [WeldedPath.ket, PiLp.single_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ p) h

lemma vec_expand {X : Type*} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ x : X, (v x) • WeldedPath.ket x := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WeldedPath.ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma pCF_sub_apply {X : Type*} [Fintype X] (ψ₁ ψ₂ x : Hil X) :
    (pCF ψ₁ ψ₂ - 1) x = (inner ℂ ψ₂ x - inner ℂ ψ₁ x) • ψ₁ + (inner ℂ ψ₁ x - inner ℂ ψ₂ x) • ψ₂ := by
  unfold pCF
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [sub_smul, sub_smul]
  abel

/-! ### Basis relations of operators -/

/-- `T` maps every basis state `|p⟩` into the span of the `|p'⟩` with `R p p'`. -/
def HasRel {X : Type*} [Fintype X] [DecidableEq X] (T : Hil X →L[ℂ] Hil X)
    (R : X → X → Prop) : Prop :=
  ∀ p, Supp (R p) (T (WeldedPath.ket p))

lemma Supp_apply {X : Type*} [Fintype X] [DecidableEq X] {T : Hil X →L[ℂ] Hil X}
    {R : X → X → Prop} (hT : HasRel T R) {P : X → Prop} {v : Hil X} (hv : Supp P v) :
    Supp (fun y => ∃ x, P x ∧ R x y) (T v) := by
  rw [vec_expand v, map_sum]
  apply Supp_sum
  intro x _
  rw [map_smul]
  by_cases hx : P x
  · exact Supp_smul _ (Supp_mono (fun y hy => ⟨x, hx, hy⟩) (hT x))
  · rw [hv x hx, zero_smul]; exact Supp_zero _

lemma HasRel_comp {X : Type*} [Fintype X] [DecidableEq X] {S T : Hil X →L[ℂ] Hil X}
    {R1 R2 : X → X → Prop} (hT : HasRel T R1) (hS : HasRel S R2) :
    HasRel (S.comp T) (fun p p'' => ∃ p', R1 p p' ∧ R2 p' p'') := by
  intro p
  rw [ContinuousLinearMap.comp_apply]
  exact Supp_apply hS (hT p)

lemma HasRel_mono {X : Type*} [Fintype X] [DecidableEq X] {T : Hil X →L[ℂ] Hil X}
    {R R' : X → X → Prop} (h : ∀ p p', R p p' → R' p p') (hT : HasRel T R) : HasRel T R' :=
  fun p => Supp_mono (h p) (hT p)

lemma HasRel_adjoint {X : Type*} [Fintype X] [DecidableEq X] {T : Hil X →L[ℂ] Hil X}
    {R : X → X → Prop} (hT : HasRel T R) :
    HasRel (ContinuousLinearMap.adjoint T) (fun p p' => R p' p) := by
  intro p p' hp'
  have h1 : (ContinuousLinearMap.adjoint T (WeldedPath.ket p)) p' =
      inner ℂ (WeldedPath.ket p') (ContinuousLinearMap.adjoint T (WeldedPath.ket p)) := by
    rw [inner_ket_left]
  rw [h1, ContinuousLinearMap.adjoint_inner_right, ← inner_conj_symm, inner_ket_left,
    hT p' p hp', map_zero]

/-- A block operator `1 + Σ_{I ∈ S} (pCF(ψ_I, |I⟩) − 1)` stays inside the classes of an equivalence
relation `E` when each `ψ_I` lies in the class of `I`. -/
lemma blockOp_Supp {X : Type*} [Fintype X] [DecidableEq X] (S : Finset X) (ψ : X → Hil X)
    (E : X → X → Prop) (hrefl : ∀ x, E x x) (hsymm : ∀ x y, E x y → E y x)
    (htrans : ∀ x y z, E x y → E y z → E x z)
    (hψ : ∀ I ∈ S, Supp (E I) (ψ I)) (L : X) :
    Supp (E L) ((1 + ∑ I ∈ S, (pCF (ψ I) (WeldedPath.ket I) - 1)) (WeldedPath.ket L)) := by
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply, ContinuousLinearMap.sum_apply]
  refine Supp_add (Supp_ket _ (hrefl L)) (Supp_sum _ _ ?_)
  intro I hI
  rw [pCF_sub_apply]
  by_cases h2 : I = L
  · subst h2
    exact Supp_add (Supp_smul _ (hψ I hI)) (Supp_smul _ (Supp_ket _ (hrefl I)))
  · have hin2 : inner ℂ (WeldedPath.ket I) (WeldedPath.ket L) = 0 := by
      rw [inner_ket_left]; simp [WeldedPath.ket, PiLp.single_apply, Ne.symm h2]
    by_cases h1 : inner ℂ (ψ I) (WeldedPath.ket L) = 0
    · rw [h1, hin2]; simp only [sub_zero, zero_smul, add_zero]; exact Supp_zero _
    · have hIL : E I L := by
        by_contra hn
        apply h1
        rw [← inner_conj_symm, inner_ket_left, hψ I hI L hn, map_zero]
      have hLI : E L I := hsymm _ _ hIL
      exact Supp_add (Supp_smul _ (Supp_mono (fun y hy => htrans _ _ _ hLI hy) (hψ I hI)))
        (Supp_smul _ (Supp_ket _ hLI))

/-! ### Injective databases: agreeing off one record -/

/-- `A` and `B` agree at every point other than `i`. -/
def EqOffDom {s : ℕ} (i : Fin s) (A B : InjDb s) : Prop := ∀ u, u ≠ i → A u = B u

/-- The value `o` with the image value `x` removed. -/
def offIm {s : ℕ} (x : Fin s) (o : Option (Fin s)) : Option (Fin s) := if o = some x then none else o

/-- `A` and `B` agree once the record with image `x` is removed from each. -/
def EqOffIm {s : ℕ} (x : Fin s) (A B : InjDb s) : Prop := ∀ u, offIm x (A u) = offIm x (B u)

lemma EqOffDom.refl {s : ℕ} (i : Fin s) (A : InjDb s) : EqOffDom i A A := fun _ _ => rfl
lemma EqOffDom.symm {s : ℕ} {i : Fin s} {A B : InjDb s} (h : EqOffDom i A B) : EqOffDom i B A :=
  fun u hu => (h u hu).symm
lemma EqOffDom.trans {s : ℕ} {i : Fin s} {A B C : InjDb s} (h1 : EqOffDom i A B)
    (h2 : EqOffDom i B C) : EqOffDom i A C := fun u hu => (h1 u hu).trans (h2 u hu)

lemma EqOffIm.refl {s : ℕ} (x : Fin s) (A : InjDb s) : EqOffIm x A A := fun _ => rfl
lemma EqOffIm.symm {s : ℕ} {x : Fin s} {A B : InjDb s} (h : EqOffIm x A B) : EqOffIm x B A :=
  fun u => (h u).symm
lemma EqOffIm.trans {s : ℕ} {x : Fin s} {A B C : InjDb s} (h1 : EqOffIm x A B)
    (h2 : EqOffIm x B C) : EqOffIm x A C := fun u => (h1 u).trans (h2 u)

lemma size_eq_card {s : ℕ} (A : InjDb s) :
    A.size = (Finset.univ.filter fun u => (A u).isSome).card := rfl

lemma card_eq_x_le {s : ℕ} (A : InjDb s) (x : Fin s) :
    (Finset.univ.filter fun u => A u = some x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro a ha b hb
  rw [Finset.mem_filter] at ha hb
  have h1 := (A.eq_some_iff).2 ha.2
  have h2 := (A.eq_some_iff).2 hb.2
  rw [h1] at h2
  exact Option.some_injective _ h2

lemma EqOffDom.size_le {s : ℕ} {i : Fin s} {A B : InjDb s} (h : EqOffDom i A B) :
    A.size ≤ B.size + 1 := by
  rw [size_eq_card, size_eq_card]
  calc (Finset.univ.filter fun u => (A u).isSome).card
      ≤ (insert i (Finset.univ.filter fun u => (B u).isSome)).card := by
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_insert, Finset.mem_filter]
        by_cases hui : u = i
        · left; exact hui
        · right; exact ⟨Finset.mem_univ _, by rw [← h u hui]; exact hu.2⟩
    _ ≤ _ := Finset.card_insert_le _ _

lemma offIm_isSome {s : ℕ} {x : Fin s} {o : Option (Fin s)} (h : (offIm x o).isSome) :
    o.isSome ∧ offIm x o = o := by
  unfold offIm at h ⊢
  split_ifs at h ⊢ with h1
  · simp at h
  · exact ⟨h, rfl⟩

lemma size_le_offIm {s : ℕ} (x : Fin s) (A : InjDb s) :
    A.size ≤ (Finset.univ.filter fun u => (offIm x (A u)).isSome).card + 1 := by
  rw [size_eq_card]
  calc (Finset.univ.filter fun u => (A u).isSome).card
      ≤ ((Finset.univ.filter fun u => (offIm x (A u)).isSome) ∪
          (Finset.univ.filter fun u => A u = some x)).card := by
        apply Finset.card_le_card
        intro u hu
        rw [Finset.mem_filter] at hu
        rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
        by_cases hux : A u = some x
        · right; exact ⟨Finset.mem_univ _, hux⟩
        · left; refine ⟨Finset.mem_univ _, ?_⟩
          unfold offIm; rw [if_neg hux]; exact hu.2
    _ ≤ _ := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add_left (card_eq_x_le A x) _

lemma offIm_card_le {s : ℕ} (x : Fin s) (A : InjDb s) :
    (Finset.univ.filter fun u => (offIm x (A u)).isSome).card ≤ A.size := by
  rw [size_eq_card]
  apply Finset.card_le_card
  intro u hu
  rw [Finset.mem_filter] at hu ⊢
  exact ⟨hu.1, (offIm_isSome hu.2).1⟩

lemma EqOffIm.size_le {s : ℕ} {x : Fin s} {A B : InjDb s} (h : EqOffIm x A B) :
    A.size ≤ B.size + 1 := by
  have h1 := size_le_offIm x A
  have h2 : (Finset.univ.filter fun u => (offIm x (A u)).isSome) =
      (Finset.univ.filter fun u => (offIm x (B u)).isSome) := by
    ext u; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h u]
  rw [h2] at h1
  have h3 := offIm_card_le x B
  omega

/-- The key count of the label database: an inverse-label change, a forward-label change at
`i`, and another inverse-label change add at most two records. -/
lemma size_chain {s : ℕ} {x i : Fin s} {P Q R S : InjDb s} (h1 : EqOffIm x P Q)
    (h2 : EqOffDom i Q R) (h3 : EqOffIm x R S) : P.size ≤ S.size + 2 := by
  have hP := size_le_offIm x P
  have hsub : (Finset.univ.filter fun u => (offIm x (P u)).isSome) ⊆
      insert i (Finset.univ.filter fun u => (offIm x (S u)).isSome) := by
    intro u hu
    rw [Finset.mem_filter] at hu
    rw [Finset.mem_insert, Finset.mem_filter]
    by_cases hui : u = i
    · left; exact hui
    · right
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← h3 u, ← h2 u hui, ← h1 u]
      exact hu.2
  have h4 := Finset.card_le_card hsub
  have h5 := Finset.card_insert_le i (Finset.univ.filter fun u => (offIm x (S u)).isSome)
  have h6 := offIm_card_le x S
  omega

/-! ### `addPair` keeps the other records -/

lemma addPair_apply {s : ℕ} (I : InjDb s) (x y : Fin s) (hx : I x = none)
    (hy : I.symm y = none) (u : Fin s) :
    (I.addPair x y) u = if u = x then some y else I u := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_of_not {s : ℕ} (I : InjDb s) (x y : Fin s) (h : ¬ (I x = none ∧ I.symm y = none)) :
    I.addPair x y = I := by
  unfold InjDb.addPair
  rw [dif_neg h]

lemma EqOffDom_addPair {s : ℕ} (I : InjDb s) (x y : Fin s) : EqOffDom x I (I.addPair x y) := by
  intro u hu
  by_cases h : I x = none ∧ I.symm y = none
  · rw [addPair_apply I x y h.1 h.2, if_neg hu]
  · rw [addPair_of_not I x y h]

lemma EqOffIm_addPair {s : ℕ} (I : InjDb s) (v x : Fin s) : EqOffIm x I (I.addPair v x) := by
  intro u
  by_cases h : I v = none ∧ I.symm x = none
  · rw [addPair_apply I v x h.1 h.2]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl, h.1]
      simp [offIm]
    · rw [if_neg huv]
  · rw [addPair_of_not I v x h]

/-! ### The compression operators on one injective database -/

lemma plusState_Supp {s : ℕ} (I : InjDb s) (x : Fin s) :
    Supp (EqOffDom x I) (plusState I x) := by
  unfold plusState
  apply Supp_smul
  apply Supp_sum
  intro y _
  exact Supp_ket _ (EqOffDom_addPair I x y)

lemma plusInv_Supp {s : ℕ} (I : InjDb s) (x : Fin s) :
    Supp (EqOffIm x I) (plusInv I x) := by
  unfold plusInv
  apply Supp_smul
  apply Supp_sum
  intro v _
  exact Supp_ket _ (EqOffIm_addPair I v x)

lemma pC_rel {s : ℕ} (x : Fin s) (L : InjDb s) :
    Supp (EqOffDom x L) (pC s x (WeldedPath.ket L)) := by
  unfold pC
  exact blockOp_Supp _ _ (EqOffDom x) (EqOffDom.refl x) (fun _ _ h => h.symm)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun I _ => plusState_Supp I x) L

lemma pCinv_rel {s : ℕ} (x : Fin s) (L : InjDb s) :
    Supp (EqOffIm x L) (pCinv s x (WeldedPath.ket L)) := by
  unfold pCinv
  exact blockOp_Supp _ _ (EqOffIm x) (EqOffIm.refl x) (fun _ _ h => h.symm)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun I _ => plusInv_Supp I x) L

/-! ### Edge databases: agreeing off one record -/

/-- `C'` agrees with `C` outside the record of `e` in the class `b` (the record at `e` if `dir`, the
record onto `e` otherwise). -/
def EdgeEq {l : ℕ} {G : WeldedInstance n} (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (C C' : EdgeDb l G) : Prop :=
  (∀ b', b' ≠ b → C b' = C' b') ∧
    (if dir then EqOffDom (edgeIdx l G b e) (C b) (C' b) else EqOffIm (edgeIdx l G b e) (C b) (C' b))

lemma EdgeEq.refl {l : ℕ} {G : WeldedInstance n} (b : PClass n l) (e : ↥(G.classEdges l b.1))
    (dir : Bool) (C : EdgeDb l G) : EdgeEq b e dir C C := by
  refine ⟨fun _ _ => rfl, ?_⟩
  cases dir
  · exact EqOffIm.refl _ _
  · exact EqOffDom.refl _ _

lemma EdgeEq.symm {l : ℕ} {G : WeldedInstance n} {b : PClass n l} {e : ↥(G.classEdges l b.1)}
    {dir : Bool} {C C' : EdgeDb l G} (h : EdgeEq b e dir C C') : EdgeEq b e dir C' C := by
  refine ⟨fun b' hb' => (h.1 b' hb').symm, ?_⟩
  have h2 := h.2
  cases dir
  · exact EqOffIm.symm h2
  · exact EqOffDom.symm h2

lemma EdgeEq.trans {l : ℕ} {G : WeldedInstance n} {b : PClass n l} {e : ↥(G.classEdges l b.1)}
    {dir : Bool} {C C' C'' : EdgeDb l G} (h : EdgeEq b e dir C C') (h' : EdgeEq b e dir C' C'') :
    EdgeEq b e dir C C'' := by
  refine ⟨fun b' hb' => (h.1 b' hb').trans (h'.1 b' hb'), ?_⟩
  have h2 := h.2
  have h2' := h'.2
  cases dir
  · exact EqOffIm.trans h2 h2'
  · exact EqOffDom.trans h2 h2'

lemma EdgeEq_update {l : ℕ} {G : WeldedInstance n} (b : PClass n l) (e : ↥(G.classEdges l b.1))
    (dir : Bool) (C : EdgeDb l G) (D : InjDb (classSize l G b))
    (hD : if dir then EqOffDom (edgeIdx l G b e) (C b) D else EqOffIm (edgeIdx l G b e) (C b) D) :
    EdgeEq b e dir C (Function.update C b D) := by
  refine ⟨fun b' hb' => (Function.update_of_ne hb' _ _).symm, ?_⟩
  rw [Function.update_self]
  exact hD

lemma EdgeEq.size_le {l : ℕ} {G : WeldedInstance n} {b : PClass n l} {e : ↥(G.classEdges l b.1)}
    {dir : Bool} {C C' : EdgeDb l G} (h : EdgeEq b e dir C C') :
    edgeSize C' ≤ edgeSize C + 1 := by
  unfold edgeSize
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  have hrest : ∑ x ∈ Finset.univ.erase b, (C' x).size = ∑ x ∈ Finset.univ.erase b, (C x).size := by
    apply Finset.sum_congr rfl
    intro b' hb'
    rw [h.1 b' (Finset.ne_of_mem_erase hb')]
  have hb : (C' b).size ≤ (C b).size + 1 := by
    have h2 := h.2
    cases dir
    · exact EqOffIm.size_le (EqOffIm.symm h2)
    · exact EqOffDom.size_le (EqOffDom.symm h2)
  omega

lemma plusFresh_Supp' {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool) :
    Supp (EdgeEq b e dir C) (plusFresh (L, C) b e dir) := by
  unfold plusFresh
  apply Supp_smul
  apply Supp_sum
  intro f _
  apply Supp_ket
  cases dir
  · simp only [Bool.false_eq_true, if_false]
    unfold addRec
    exact EdgeEq_update b e false C _
      (by simp only [Bool.false_eq_true, if_false]; exact EqOffIm_addPair _ _ _)
  · simp only [if_true]
    unfold addRec
    exact EdgeEq_update b e true C _ (by simp only [if_true]; exact EqOffDom_addPair _ _ _)

lemma pCfreshOp_rel {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G) :
    Supp (EdgeEq b e dir C) (pCfreshOp L b e dir (WeldedPath.ket C)) := by
  classical
  unfold pCfreshOp
  exact blockOp_Supp _ _ (EdgeEq b e dir) (EdgeEq.refl b e dir) (fun _ _ h => h.symm)
    (fun _ _ _ h1 h2 => h1.trans h2) (fun C0 _ => plusFresh_Supp' L C0 b e dir) C

/-! ### The relations of the seven primitives on `X ⊗ Y ⊗ L ⊗ C` -/

/-- The label relation of an inverse-label step at the queried label `x`. -/
def LabRel (x : ℕ) (L L' : LabelDb n) : Prop :=
  match toIdx n x with
  | some i => EqOffIm i L L'
  | none => L = L'

lemma LabRel.symm {x : ℕ} {L L' : LabelDb n} (h : LabRel x L L') : LabRel x L' L := by
  cases hx : toIdx n x with
  | none => simp only [LabRel, hx] at h ⊢; exact h.symm
  | some i => simp only [LabRel, hx] at h ⊢; exact h.symm

/-- The relation of `pC^{inv}_lab`. -/
def Rinv {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) : Prop :=
  p'.1 = p.1 ∧ p'.2.2 = p.2.2 ∧ LabRel (bitsToNat p.1.1.1) p.2.1 p'.2.1

/-- The edge slot `(b, e, dir)` queried by the edge compression at `(q, L)`. -/
noncomputable def eSlot (l : ℕ) (G : WeldedInstance n) (q : QReg n) (L : LabelDb n) :
    Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool) :=
  if bitsToNat q.1.1 = 0 then none else (invL L (bitsToNat q.1.1)).bind fun v => permData l G v q.1.2

/-- The edge relation of an edge compression at the slot `s`. -/
def EdgeRel {l : ℕ} {G : WeldedInstance n}
    (s : Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool)) (C C' : EdgeDb l G) : Prop :=
  match s with
  | none => C = C'
  | some ⟨b, e, dir⟩ => EdgeEq b e dir C C'

lemma EdgeRel.symm {l : ℕ} {G : WeldedInstance n}
    {s : Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool)} {C C' : EdgeDb l G}
    (h : EdgeRel s C C') : EdgeRel s C' C := by
  rcases s with _ | ⟨b, e, dir⟩
  · exact (show C = C' from h).symm
  · exact (show EdgeEq b e dir C C' from h).symm

lemma EdgeRel.trans {l : ℕ} {G : WeldedInstance n}
    {s : Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool)} {C C' C'' : EdgeDb l G}
    (h : EdgeRel s C C') (h' : EdgeRel s C' C'') : EdgeRel s C C'' := by
  rcases s with _ | ⟨b, e, dir⟩
  · exact (show C = C' from h).trans h'
  · exact (show EdgeEq b e dir C C' from h).trans h'

lemma EdgeRel.size_le {l : ℕ} {G : WeldedInstance n}
    {s : Option ((b : PClass n l) × ↥(G.classEdges l b.1) × Bool)} {C C' : EdgeDb l G}
    (h : EdgeRel s C C') : edgeSize C' ≤ edgeSize C + 1 := by
  rcases s with _ | ⟨b, e, dir⟩
  · rw [(show C = C' from h)]; omega
  · exact (show EdgeEq b e dir C C' from h).size_le

/-- The relation of `pC_edg` and `p̃C_edg`. -/
def Redge {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) : Prop :=
  p'.1 = p.1 ∧ p'.2.1 = p.2.1 ∧ EdgeRel (eSlot l G p.1 p.2.1) p.2.2 p'.2.2

/-- The label slot written by the forward-label compression at `p`. -/
noncomputable def fSlot (l : ℕ) (G : WeldedInstance n) (p : QReg n × Db l G) :
    Option (Fin (labelBound n)) :=
  match sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2 with
  | none => none
  | some w => if some w = invL p.2.1 (bitsToNat p.1.1.1) ∨ w = 0 then none else toIdx n w

/-- The label relation of a forward-label compression at the slot `s`. -/
def ForRel (s : Option (Fin (labelBound n))) (L L' : LabelDb n) : Prop :=
  match s with
  | none => L = L'
  | some i => EqOffDom i L L'

lemma ForRel.symm {s : Option (Fin (labelBound n))} {L L' : LabelDb n} (h : ForRel s L L') :
    ForRel s L' L := by
  rcases s with _ | i
  · exact (show L = L' from h).symm
  · exact (show EqOffDom i L L' from h).symm

/-- The relation of `pC^{for}_lab`. -/
def Rfor {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) : Prop :=
  p'.1 = p.1 ∧ p'.2.2 = p.2.2 ∧ ForRel (fSlot l G p) p.2.1 p'.2.1

/-- The relation of the XOR operator `P`. -/
def Rxor {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) : Prop :=
  p'.1.1 = p.1.1 ∧ p'.2 = p.2

lemma pCinvLab_rel {l : ℕ} {G : WeldedInstance n} : HasRel (pCinvLab l G) Rinv := by
  intro p
  unfold pCinvLab
  rw [ofBasis_ket]
  rcases h : toIdx n (bitsToNat p.1.1.1) with _ | x
  · exact Supp_ket _ ⟨rfl, rfl, by simp only [LabRel, h]⟩
  · apply partImg_Supp
    intro L' hL'
    refine ⟨rfl, rfl, ?_⟩
    simp only [LabRel, h]
    by_contra hn
    apply hL'
    rw [inner_ket_left]
    exact pCinv_rel x p.2.1 L' hn

lemma pCedge_rel {l : ℕ} {G : WeldedInstance n} : HasRel (pCedge l G) Redge := by
  intro p
  unfold pCedge
  rw [ofBasis_ket]
  simp only
  by_cases hx : bitsToNat p.1.1.1 = 0
  · rw [if_pos hx]
    exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx]⟩
  · rw [if_neg hx]
    rcases h1 : invL p.2.1 (bitsToNat p.1.1.1) with _ | v
    · exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx, h1]⟩
    · simp only
      unfold pCprimeImg
      rcases h2 : permData l G v p.1.1.2 with _ | ⟨b, e, t⟩
      · exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx, h1, h2]⟩
      · simp only
        have hs : eSlot l G p.1 p.2.1 = some ⟨b, e, t⟩ := by simp [eSlot, hx, h1, h2]
        apply partImg_Supp
        intro D hD
        refine ⟨rfl, rfl, ?_⟩
        rw [hs]
        show EdgeEq b e t p.2.2 (Function.update p.2.2 b D)
        apply EdgeEq_update
        cases t
        · simp only [Bool.false_eq_true, if_false] at hD ⊢
          by_contra hn
          apply hD
          rw [inner_ket_left]
          exact pCinv_rel _ _ D hn
        · simp only [if_true] at hD ⊢
          by_contra hn
          apply hD
          rw [inner_ket_left]
          exact pC_rel _ _ D hn

lemma pCedgFresh_rel' {l : ℕ} {G : WeldedInstance n} : HasRel (pCedgFresh l G) Redge := by
  intro p
  unfold pCedgFresh
  rw [ofBasis_ket]
  simp only
  by_cases hx : bitsToNat p.1.1.1 = 0
  · rw [if_pos hx]
    exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx]⟩
  · rw [if_neg hx]
    rcases h1 : invL p.2.1 (bitsToNat p.1.1.1) with _ | v
    · exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx, h1]⟩
    · simp only
      rcases h2 : permData l G v p.1.1.2 with _ | ⟨b, e, t⟩
      · exact Supp_ket _ ⟨rfl, rfl, by simp [EdgeRel, eSlot, hx, h1, h2]⟩
      · simp only
        have hs : eSlot l G p.1 p.2.1 = some ⟨b, e, t⟩ := by simp [eSlot, hx, h1, h2]
        apply partImg_Supp
        intro C' hC'
        refine ⟨rfl, rfl, ?_⟩
        rw [hs]
        show EdgeEq b e t p.2.2 C'
        by_contra hn
        apply hC'
        rw [inner_ket_left]
        exact pCfreshOp_rel p.2.1 b e t p.2.2 C' hn

lemma pCforLab_rel {l : ℕ} {G : WeldedInstance n} : HasRel (pCforLab l G) Rfor := by
  intro p
  unfold pCforLab
  rw [ofBasis_ket]
  simp only
  rcases h1 : sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2 with _ | w
  · have hs : fSlot l G p = none := by unfold fSlot; rw [h1]
    exact Supp_ket _ ⟨rfl, rfl, by rw [hs]; rfl⟩
  · simp only
    by_cases hc : some w = invL p.2.1 (bitsToNat p.1.1.1) ∨ w = 0
    · rw [if_pos hc]
      have hs : fSlot l G p = none := by unfold fSlot; rw [h1]; dsimp only; exact if_pos hc
      exact Supp_ket _ ⟨rfl, rfl, by rw [hs]; rfl⟩
    · rw [if_neg hc]
      rcases h2 : toIdx n w with _ | i
      · have hs : fSlot l G p = none := by unfold fSlot; rw [h1]; dsimp only; rw [if_neg hc]; exact h2
        exact Supp_ket _ ⟨rfl, rfl, by rw [hs]; rfl⟩
      · have hs : fSlot l G p = some i := by unfold fSlot; rw [h1]; dsimp only; rw [if_neg hc]; exact h2
        apply partImg_Supp
        intro L' hL'
        refine ⟨rfl, rfl, ?_⟩
        rw [hs]
        show EqOffDom i p.2.1 L'
        by_contra hn
        apply hL'
        rw [inner_ket_left]
        exact pC_rel i p.2.1 L' hn

lemma xorP_rel {l : ℕ} {G : WeldedInstance n} : HasRel (xorP l G) Rxor := by
  intro p
  unfold xorP
  rw [ofBasis_ket]
  split
  · exact Supp_ket _ ⟨rfl, rfl⟩
  · exact Supp_ket _ ⟨rfl, rfl⟩

/-! ### Symmetry of the relations and the invariance of the queried slots -/

lemma toIdx_val {w : ℕ} {i : Fin (labelBound n)} (h : toIdx n w = some i) : i.1 + 1 = w := by
  unfold toIdx at h
  split_ifs at h with hw
  obtain rfl := Option.some.inj h
  show w - 1 + 1 = w
  omega

lemma invL_eqOffDom {L L' : LabelDb n} {i : Fin (labelBound n)} (h : EqOffDom i L L') (x v : ℕ)
    (hv : invL L x = some v) (hvi : v ≠ i.1 + 1) : invL L' x = some v := by
  unfold invL at hv ⊢
  by_cases hx : x = 0
  · rw [if_pos hx] at hv ⊢; exact hv
  · rw [if_neg hx] at hv ⊢
    rcases hj : toIdx n x with _ | j
    · rw [hj] at hv; exact absurd hv (by simp)
    · rw [hj, Option.bind_some] at hv
      rw [Option.bind_some]
      rcases hu : L.symm j with _ | u
      · rw [hu] at hv; exact absurd hv (by simp)
      · rw [hu, Option.map_some, Option.some.injEq] at hv
        have hLu : L u = some j := (L.eq_some_iff).1 hu
        have hui : u ≠ i := by
          intro hui; apply hvi; rw [← hv, hui]
        have hL'u : L' u = some j := by rw [← h u hui]; exact hLu
        rw [(L'.eq_some_iff).2 hL'u, Option.map_some, hv]

lemma fSlot_some {l : ℕ} {G : WeldedInstance n} {p : QReg n × Db l G} {i : Fin (labelBound n)}
    (hs : fSlot l G p = some i) :
    ∃ v, invL p.2.1 (bitsToNat p.1.1.1) = some v ∧ v ≠ i.1 + 1 := by
  unfold fSlot at hs
  rcases hw : sF l G (bitsToNat p.1.1.1) p.1.1.2 p.2.1 p.2.2 with _ | w
  · rw [hw] at hs; exact absurd hs (by simp)
  · rw [hw] at hs
    dsimp only at hs
    by_cases hc : some w = invL p.2.1 (bitsToNat p.1.1.1) ∨ w = 0
    · rw [if_pos hc] at hs; exact absurd hs (by simp)
    · rw [if_neg hc] at hs
      have hw' := hw
      unfold sF at hw'
      rcases hv : invL p.2.1 (bitsToNat p.1.1.1) with _ | v
      · rw [hv] at hw'; exact absurd hw' (by simp)
      · refine ⟨v, rfl, ?_⟩
        have hiw := toIdx_val hs
        intro hvi
        apply hc
        left
        rw [hv]
        congr 1
        omega

lemma fSlot_congr' {l : ℕ} {G : WeldedInstance n} {p p' : QReg n × Db l G} (h1 : p'.1.1 = p.1.1)
    (h2 : p'.2.2 = p.2.2)
    (h3 : invL p'.2.1 (bitsToNat p.1.1.1) = invL p.2.1 (bitsToNat p.1.1.1)) :
    fSlot l G p' = fSlot l G p := by
  unfold fSlot sF
  rw [h1, h2, h3]

lemma Rfor_fSlot {l : ℕ} {G : WeldedInstance n} {p p' : QReg n × Db l G} (h : Rfor p p') :
    fSlot l G p' = fSlot l G p := by
  obtain ⟨h1, h2, h3⟩ := h
  apply fSlot_congr' (by rw [h1]) h2
  rcases hs : fSlot l G p with _ | i
  · rw [hs] at h3
    have e : p.2.1 = p'.2.1 := h3
    rw [e]
  · rw [hs] at h3
    have e : EqOffDom i p.2.1 p'.2.1 := h3
    obtain ⟨v, hv, hvi⟩ := fSlot_some hs
    rw [hv, invL_eqOffDom e _ v hv hvi]

lemma Rfor_symm {l : ℕ} {G : WeldedInstance n} {p p' : QReg n × Db l G} (h : Rfor p' p) :
    Rfor p p' := by
  have hs := Rfor_fSlot h
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, h2.symm, ?_⟩
  rw [hs]
  exact h3.symm

lemma Rinv_symm {l : ℕ} {G : WeldedInstance n} {p p' : QReg n × Db l G} (h : Rinv p' p) :
    Rinv p p' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, h2.symm, ?_⟩
  have : bitsToNat p.1.1.1 = bitsToNat p'.1.1.1 := by rw [h1]
  rw [this]
  exact h3.symm

lemma Redge_symm {l : ℕ} {G : WeldedInstance n} {p p' : QReg n × Db l G} (h : Redge p' p) :
    Redge p p' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h1.symm, h2.symm, ?_⟩
  rw [h1, h2]
  exact h3.symm

lemma eSlot_congr {l : ℕ} {G : WeldedInstance n} {q q' : QReg n} {L L' : LabelDb n}
    (h1 : q'.1 = q.1) (h2 : invL L' (bitsToNat q.1.1) = invL L (bitsToNat q.1.1)) :
    eSlot l G q' L' = eSlot l G q L := by
  unfold eSlot
  rw [h1, h2]

/-! ### One oracle call adds at most two label records and one edge record -/

lemma chain_bound {l : ℕ} {G : WeldedInstance n} (p0 p1 p2 p3 p4 p5 p6 p7 : QReg n × Db l G)
    (h1 : Rinv p0 p1) (h2 : Redge p1 p2) (h3 : Rfor p2 p3) (h4 : Rxor p3 p4) (h5 : Rfor p4 p5)
    (h6 : Redge p5 p6) (h7 : Rinv p6 p7) :
    p7.2.1.size ≤ p0.2.1.size + 2 ∧ edgeSize p7.2.2 ≤ edgeSize p0.2.2 + 1 := by
  obtain ⟨a1, b1, c1⟩ := h1
  obtain ⟨a2, b2, c2⟩ := h2
  have hf3 := Rfor_fSlot h3
  obtain ⟨a3, b3, c3⟩ := h3
  obtain ⟨a4, b4⟩ := h4
  have hL4 : p4.2.1 = p3.2.1 := by rw [b4]
  have hC4 : p4.2.2 = p3.2.2 := by rw [b4]
  have hf4 : fSlot l G p4 = fSlot l G p2 :=
    (fSlot_congr' a4 hC4 (by rw [hL4])).trans hf3
  obtain ⟨a5, b5, c5⟩ := h5
  obtain ⟨a6, b6, c6⟩ := h6
  obtain ⟨a7, b7, c7⟩ := h7
  rw [hf4] at c5
  have hmid : ForRel (fSlot l G p2) p2.2.1 p5.2.1 := by
    rcases hs : fSlot l G p2 with _ | i
    · rw [hs] at c3 c5
      have e3 : p2.2.1 = p3.2.1 := c3
      have e5 : p4.2.1 = p5.2.1 := c5
      show p2.2.1 = p5.2.1
      rw [e3, ← hL4, e5]
    · rw [hs] at c3 c5
      have e3 : EqOffDom i p2.2.1 p3.2.1 := c3
      have e5 : EqOffDom i p4.2.1 p5.2.1 := c5
      show EqOffDom i p2.2.1 p5.2.1
      rw [hL4] at e5
      exact e3.trans e5
  have hq5 : p5.1.1 = p1.1.1 := by rw [a5, a4, a3, a2]
  have hx21 : bitsToNat p2.1.1.1 = bitsToNat p1.1.1.1 := by rw [a2]
  have hinv : invL p5.2.1 (bitsToNat p1.1.1.1) = invL p1.2.1 (bitsToNat p1.1.1.1) := by
    rcases hs : fSlot l G p2 with _ | i
    · rw [hs] at hmid
      have e : p2.2.1 = p5.2.1 := hmid
      rw [← e, b2]
    · rw [hs] at hmid
      have e : EqOffDom i p2.2.1 p5.2.1 := hmid
      obtain ⟨v, hv, hvi⟩ := fSlot_some hs
      have hv5 := invL_eqOffDom e _ v hv hvi
      rw [hx21] at hv hv5
      rw [hv5, ← hv, b2]
  have heS : eSlot l G p5.1 p5.2.1 = eSlot l G p1.1 p1.2.1 := eSlot_congr hq5 hinv
  rw [heS] at c6
  have hC52 : p5.2.2 = p2.2.2 := by rw [b5, hC4, b3]
  rw [hC52] at c6
  have hE := (EdgeRel.trans c2 c6).size_le
  have hx60 : bitsToNat p6.1.1.1 = bitsToNat p0.1.1.1 := by
    have : p6.1.1 = p0.1.1 := by rw [a6, hq5, a1]
    rw [this]
  rw [hx60] at c7
  refine ⟨?_, ?_⟩
  · rw [b6] at c7
    rw [b2] at hmid
    rcases hx : toIdx n (bitsToNat p0.1.1.1) with _ | j
    · simp only [LabRel, hx] at c1 c7
      rw [← c7]
      rcases hs : fSlot l G p2 with _ | i
      · rw [hs] at hmid
        have e : p1.2.1 = p5.2.1 := hmid
        rw [← e, ← c1]; omega
      · rw [hs] at hmid
        have e : EqOffDom i p1.2.1 p5.2.1 := hmid
        have := e.symm.size_le
        rw [← c1] at this; omega
    · simp only [LabRel, hx] at c1 c7
      rcases hs : fSlot l G p2 with _ | i
      · rw [hs] at hmid
        have e : p1.2.1 = p5.2.1 := hmid
        rw [← e] at c7
        have := (c1.trans c7).symm.size_le
        omega
      · rw [hs] at hmid
        have e : EqOffDom i p1.2.1 p5.2.1 := hmid
        exact size_chain c7.symm e.symm c1.symm
  · rw [b7, ← b1]; exact hE

/-- The size relation of one oracle call. -/
def Rsize {l : ℕ} {G : WeldedInstance n} (p p' : QReg n × Db l G) : Prop :=
  p'.2.1.size ≤ p.2.1.size + 2 ∧ edgeSize p'.2.2 ≤ edgeSize p.2.2 + 1

lemma cpWT_rel {l : ℕ} {G : WeldedInstance n} : HasRel (cpWT l G) Rsize := by
  unfold cpWT
  have h1 := HasRel_mono (fun p p' h => Rinv_symm h)
    (HasRel_adjoint (pCinvLab_rel (l := l) (G := G)))
  have h2 := HasRel_mono (fun p p' h => Redge_symm h)
    (HasRel_adjoint (pCedge_rel (l := l) (G := G)))
  have h3 := HasRel_mono (fun p p' h => Rfor_symm h)
    (HasRel_adjoint (pCforLab_rel (l := l) (G := G)))
  have h := HasRel_comp (HasRel_comp (HasRel_comp (HasRel_comp (HasRel_comp (HasRel_comp h1 h2) h3)
    (xorP_rel (l := l) (G := G))) (pCforLab_rel (l := l) (G := G))) (pCedge_rel (l := l) (G := G)))
    (pCinvLab_rel (l := l) (G := G))
  refine HasRel_mono ?_ h
  rintro p0 p7 ⟨p6, ⟨p5, ⟨p4, ⟨p3, ⟨p2, ⟨p1, r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩
  exact chain_bound p0 p1 p2 p3 p4 p5 p6 p7 r1 r2 r3 r4 r5 r6 r7

lemma freshCpWT_rel {l : ℕ} {G : WeldedInstance n} : HasRel (freshCpWT l G) Rsize := by
  unfold freshCpWT
  have h := HasRel_comp (HasRel_comp (HasRel_comp (HasRel_comp (HasRel_comp (HasRel_comp
    (pCinvLab_rel (l := l) (G := G)) (pCedgFresh_rel' (l := l) (G := G)))
    (pCforLab_rel (l := l) (G := G)))
    (xorP_rel (l := l) (G := G))) (pCforLab_rel (l := l) (G := G)))
    (pCedgFresh_rel' (l := l) (G := G))) (pCinvLab_rel (l := l) (G := G))
  refine HasRel_mono ?_ h
  rintro p0 p7 ⟨p6, ⟨p5, ⟨p4, ⟨p3, ⟨p2, ⟨p1, r1, r2⟩, r3⟩, r4⟩, r5⟩, r6⟩, r7⟩
  exact chain_bound p0 p1 p2 p3 p4 p5 p6 p7 r1 r2 r3 r4 r5 r6 r7

/-! ### Runs of an algorithm -/

lemma liftOracle_rel {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G)) (hO : HasRel O Rsize) :
    HasRel (liftOracle (W := W) O) (fun x y =>
      y.2.1.size ≤ x.2.1.size + 2 ∧ edgeSize y.2.2 ≤ edgeSize x.2.2 + 1) := by
  intro x
  unfold liftOracle
  rw [ofBasis_ket]
  apply partImg_Supp
  intro a' ha'
  by_contra hn
  apply ha'
  rw [inner_ket_left]
  exact hO (x.1.1, x.2) a' hn

lemma liftAlgU_rel {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (U : Matrix (QReg n × W) (QReg n × W) ℂ) :
    HasRel (liftAlgU (D := Db l G) U) (fun x y => y.2 = x.2) := by
  intro x
  unfold liftAlgU
  rw [ofBasis_ket]
  exact ketTensor_Supp (Q := fun I : Db l G => I = x.2) _ _ (Supp_ket _ rfl)

lemma size_bot {s : ℕ} : (⊥ : InjDb s).size = 0 := by
  unfold InjDb.size
  simp

lemma edgeSize_bot {l : ℕ} {G : WeldedInstance n} : edgeSize (fun _ => ⊥ : EdgeDb l G) = 0 := by
  unfold edgeSize
  simp [size_bot]

lemma stateSeqDb_zero {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (O : Fin q → (Hil (QReg n × D) →L[ℂ] Hil (QReg n × D))) (d₀ : D) :
    stateSeqDb A O d₀ 0 =
      liftAlgU (A.U 0 : Matrix _ _ ℂ) (ketTensor A.start (WeldedPath.ket d₀)) := by
  rfl

lemma stateSeqDb_succ {W D : Type} [Fintype W] [DecidableEq W] [Fintype D] [DecidableEq D] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (O : Fin q → (Hil (QReg n × D) →L[ℂ] Hil (QReg n × D))) (d₀ : D) (i : Fin q) :
    stateSeqDb A O d₀ i.succ =
      liftAlgU (A.U i.succ : Matrix _ _ ℂ) (liftOracle (O i) (stateSeqDb A O d₀ i.castSucc)) := by
  unfold stateSeqDb
  rw [Fin.induction_succ]

lemma state_bound {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G)) (hO : HasRel O Rsize)
    (i : Fin (q + 1)) :
    Supp (fun y : (QReg n × W) × Db l G => y.2.1.size ≤ 2 * (i : ℕ) ∧ edgeSize y.2.2 ≤ (i : ℕ))
      (stateSeqDb A (fun _ => O) (emptyDb l G) i) := by
  induction i using Fin.induction with
  | zero =>
    rw [stateSeqDb_zero]
    have h0 : Supp (fun y : (QReg n × W) × Db l G => y.2 = emptyDb l G)
        (ketTensor A.start (WeldedPath.ket (emptyDb l G))) :=
      ketTensor_Supp (Q := fun I : Db l G => I = emptyDb l G) _ _ (Supp_ket _ rfl)
    refine Supp_mono ?_ (Supp_apply (liftAlgU_rel _) h0)
    rintro y ⟨x, hx, hxy⟩
    rw [hxy, hx]
    simp [emptyDb, size_bot, edgeSize_bot]
  | succ i ih =>
    rw [stateSeqDb_succ]
    have h1 := Supp_apply (liftOracle_rel (W := W) O hO) ih
    have h2 := Supp_apply (liftAlgU_rel (l := l) (G := G) (A.U i.succ : Matrix _ _ ℂ)) h1
    refine Supp_mono ?_ h2
    rintro y ⟨x, ⟨x', hx', hxx'⟩, hyx⟩
    rw [hyx]
    simp only [Fin.val_succ, Fin.coe_castSucc] at hx' ⊢
    omega

/-! ### The support of a database -/

lemma card_domL_le (L : LabelDb n) : (domL L).card ≤ L.size := by
  unfold domL
  exact Finset.card_image_le

lemma card_filter_eq_le {s : ℕ} (A : InjDb s) :
    ((Finset.univ ×ˢ Finset.univ).filter fun jj : Fin s × Fin s => A jj.1 = some jj.2).card ≤
      A.size := by
  rw [size_eq_card]
  apply Finset.card_le_card_of_injOn Prod.fst
  · intro jj hjj
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at hjj ⊢
    simp [hjj]
  · intro a ha b hb hab
    simp only [Finset.coe_filter, Finset.mem_product, Finset.mem_univ, true_and,
      Set.mem_setOf_eq] at ha hb
    apply Prod.ext hab
    rw [hab] at ha
    rw [ha] at hb
    exact Option.some_injective _ hb

lemma card_recs_le {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) :
    (recs C).card ≤ edgeSize C := by
  unfold recs edgeSize
  refine (Finset.card_biUnion_le).trans ?_
  apply Finset.sum_le_sum
  intro b _
  exact Finset.card_image_le.trans (card_filter_eq_le (C b))

lemma supp_card_le {l : ℕ} {G : WeldedInstance n} (I : Db l G) :
    (supp I).card ≤ I.1.size + 4 * edgeSize I.2 := by
  unfold supp suppOf
  refine (Finset.card_union_le _ _).trans ?_
  have h1 : ((domL I.1).filter (· ∈ Vperm l G)).card ≤ I.1.size :=
    (Finset.card_filter_le _ _).trans (card_domL_le I.1)
  have h2 : ((recs I.2).biUnion fun θ =>
      ({θ.1.tail, θ.1.head n, θ.2.tail, θ.2.head n} : Finset ℕ)).card ≤ (recs I.2).card * 4 := by
    apply Finset.card_biUnion_le_card_mul
    intro θ _
    have e1 := Finset.card_insert_le θ.1.tail ({θ.1.head n, θ.2.tail, θ.2.head n} : Finset ℕ)
    have e2 := Finset.card_insert_le (θ.1.head n) ({θ.2.tail, θ.2.head n} : Finset ℕ)
    have e3 := Finset.card_insert_le θ.2.tail ({θ.2.head n} : Finset ℕ)
    have e4 := Finset.card_singleton (θ.2.head n)
    omega
  have h3 := card_recs_le I.2
  omega

end BG89

open WeldedTreeHard

/-- **Observation 4.4** (Miloschewsky–Podder, arXiv:2609.20651v1, Observation 4.4, p. 25). After `q` applications
of `c̃pWT`, every database in the support of the state `|ψ_q⟩` satisfies `|L| ≤ 2q` and `|C| ≤ q`. Hence,
`|Supp(I)| ≤ |L| + 4|C| ≤ 6q`. -/
theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) :
    ∀ p, psiFresh (n / 2) G A p ≠ 0 →
      p.2.1.size ≤ 2 * q ∧ edgeSize p.2.2 ≤ q ∧
        (supp p.2).card ≤ p.2.1.size + 4 * edgeSize p.2.2 ∧ (supp p.2).card ≤ 6 * q := by
  intro p hp
  have hS := BG89.state_bound A (freshCpWT (n / 2) G) BG89.freshCpWT_rel (Fin.last q)
  rw [Fin.val_last] at hS
  have hb : p.2.1.size ≤ 2 * q ∧ edgeSize p.2.2 ≤ q := by
    by_contra hc
    exact hp (hS p hc)
  have hc := BG89.supp_card_le p.2
  refine ⟨hb.1, hb.2, hc, ?_⟩
  omega
