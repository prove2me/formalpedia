-- Prove2me | solution 1 for WeldedTreeHard.observation_4_27
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:43.570053+00:00
-- url     : https://prove2.me/submissions/94cfcb20-a14d-4972-aeb4-b8bfd082752b

import Mathlib
import Definitions.hex_a8.hex_42.Def_WeldedTreeHard_Escape

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WTH427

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

lemma Supp_sub {X : Type*} {P : X → Prop} {v w : Hil X} (hv : Supp P v) (hw : Supp P w) :
    Supp P (v - w) := by
  intro x hx
  rw [PiLp.sub_apply, hv x hx, hw x hx, sub_zero]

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

/-! ### Records of edge databases -/

lemma addPair_apply {s : ℕ} (I : InjDb s) (x y : Fin s) (hx : I x = none)
    (hy : I.symm y = none) (u : Fin s) :
    (I.addPair x y) u = if u = x then some y else I u := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_symm_apply {s : ℕ} (I : InjDb s) (x y : Fin s) (hx : I x = none)
    (hy : I.symm y = none) (v : Fin s) :
    (I.addPair x y).symm v = if v = y then some x else I.symm v := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_of_not {s : ℕ} (I : InjDb s) (x y : Fin s) (h : ¬ (I x = none ∧ I.symm y = none)) :
    I.addPair x y = I := by
  unfold InjDb.addPair
  rw [dif_neg h]

lemma recs_addRec {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1))
    (h1 : C b (edgeIdx l G b e) = none) (h2 : (C b).symm (edgeIdx l G b f) = none) :
    recs (addRec C b e f) = insert (e.1, f.1) (recs C) := by
  ext ⟨a, c⟩
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq, Finset.mem_product]
  constructor
  · rintro ⟨b', ⟨i, j⟩, hij, hac⟩
    by_cases hb : b' = b
    · subst hb
      rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2] at hij
      split_ifs at hij with hi
      · left
        simp only [Option.some.injEq] at hij
        subst hi; subst hij
        simp only [Equiv.symm_apply_apply] at hac
        exact ⟨hac.1.symm, hac.2.symm⟩
      · right
        exact ⟨b', (i, j), hij, hac⟩
    · rw [addRec, Function.update_of_ne hb] at hij
      right
      exact ⟨b', (i, j), hij, hac⟩
  · rintro (⟨rfl, rfl⟩ | ⟨b', ⟨i, j⟩, hij, hac⟩)
    · refine ⟨b, (edgeIdx l G b e, edgeIdx l G b f), ?_, ?_⟩
      · rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2, if_pos rfl]
      · simp
    · refine ⟨b', (i, j), ?_, hac⟩
      by_cases hb : b' = b
      · subst hb
        rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2]
        have hi : i ≠ edgeIdx l G b' e := by
          rintro rfl
          rw [h1] at hij
          exact absurd hij (by simp)
        rw [if_neg hi]
        exact hij
      · rw [addRec, Function.update_of_ne hb]
        exact hij

lemma recs_sub_addRec {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) : recs C ⊆ recs (addRec C b e f) := by
  by_cases h : C b (edgeIdx l G b e) = none ∧ (C b).symm (edgeIdx l G b f) = none
  · rw [recs_addRec C b e f h.1 h.2]; exact Finset.subset_insert _ _
  · have : addRec C b e f = C := by
      unfold addRec
      rw [addPair_of_not _ _ _ h, Function.update_eq_self]
    rw [this]

lemma mem_recs_of {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) (h : C b (edgeIdx l G b e) = some (edgeIdx l G b f)) :
    (e.1, f.1) ∈ recs C := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq, Finset.mem_product]
  exact ⟨b, (edgeIdx l G b e, edgeIdx l G b f), h, by simp⟩

/-! ### The fresh edge-compression operator keeps an untouched record -/

lemma pCF_sub_apply {X : Type*} [Fintype X] (ψ₁ ψ₂ x : Hil X) :
    (pCF ψ₁ ψ₂ - 1) x = (inner ℂ ψ₂ x - inner ℂ ψ₁ x) • ψ₁ + (inner ℂ ψ₁ x - inner ℂ ψ₂ x) • ψ₂ := by
  unfold pCF
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [sub_smul, sub_smul]
  abel

lemma plusFresh_Supp {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool) (θ : Edge × Edge)
    (hθ : θ ∈ recs C) : Supp (fun C' : EdgeDb l G => θ ∈ recs C') (plusFresh (L, C) b e dir) := by
  unfold plusFresh
  apply Supp_smul
  apply Supp_sum
  intro f _
  apply Supp_ket
  split_ifs
  · exact recs_sub_addRec C b e f hθ
  · exact recs_sub_addRec C b f e hθ

lemma pCfreshOp_Supp {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G) (θ : Edge × Edge)
    (hθ : θ ∈ recs C) (hne : if dir then θ.1 ≠ e.1 else θ.2 ≠ e.1) :
    Supp (fun C' : EdgeDb l G => θ ∈ recs C') (pCfreshOp L b e dir (WeldedPath.ket C)) := by
  classical
  unfold pCfreshOp
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  refine Supp_add (Supp_ket _ hθ) (Supp_sum _ _ ?_)
  intro C0 hC0
  rw [Finset.mem_filter] at hC0
  rw [pCF_sub_apply]
  by_cases h2 : C0 = C
  · subst h2
    exact Supp_add (Supp_smul _ (plusFresh_Supp L C0 b e dir θ hθ)) (Supp_smul _ (Supp_ket _ hθ))
  · have hin2 : inner ℂ (WeldedPath.ket C0) (WeldedPath.ket C) = 0 := by
      rw [inner_ket_left]; simp [WeldedPath.ket, PiLp.single_apply, h2]
    by_cases h1 : inner ℂ (plusFresh (L, C0) b e dir) (WeldedPath.ket C) = 0
    · rw [h1, hin2]; simp only [sub_zero, zero_smul, add_zero]; exact Supp_zero _
    · -- `C` is an extension of `C0` by one record at `e`
      have hex : ∃ f ∈ avail (L, C0) b dir,
          (if dir then addRec C0 b e f else addRec C0 b f e) = C := by
        by_contra hno
        push_neg at hno
        apply h1
        unfold plusFresh
        rw [inner_smul_left, sum_inner]
        apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro f hf
        have hne' := hno f hf
        rw [inner_ket_left]
        simp only [WeldedPath.ket, PiLp.single_apply]
        rw [if_neg hne']
      obtain ⟨f, hf, hfC⟩ := hex
      simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hθ0 : θ ∈ recs C0 := by
        cases dir
        · simp only [Bool.false_eq_true, if_false] at hfC hne hC0
          rw [← hfC, recs_addRec C0 b f e hf.1 hC0.2.1, Finset.mem_insert] at hθ
          rcases hθ with h | h
          · exact absurd (by rw [h]) hne
          · exact h
        · simp only [if_true] at hfC hne hC0
          rw [← hfC, recs_addRec C0 b e f hC0.2.1 hf.2.1, Finset.mem_insert] at hθ
          rcases hθ with h | h
          · exact absurd (by rw [h]) hne
          · exact h
      exact Supp_add (Supp_smul _ (plusFresh_Supp L C0 b e dir θ hθ0))
        (Supp_smul _ (Supp_ket _ hθ0))

/-! ### Records of `labelDbOf` and `edgeDbOf` -/

lemma toIdx_some (x : ℕ) (a : Fin (labelBound n)) (h : toIdx n x = some a) : a.1 + 1 = x := by
  unfold toIdx at h
  split_ifs at h with h1
  cases h
  simp only
  omega

lemma labelDbOf_rec (S : Finset (ℕ × ℕ)) (i j : Fin (labelBound n))
    (h : (labelDbOf (n := n) S) i = some j) : (i.1 + 1, j.1 + 1) ∈ S := by
  unfold labelDbOf at h
  have key : ∀ (lst : List (ℕ × ℕ)) (L0 : LabelDb n), (∀ p ∈ lst, p ∈ S) →
      (∀ i j, L0 i = some j → (i.1 + 1, j.1 + 1) ∈ S) →
      ∀ i j, (lst.foldl (fun L p => match toIdx n p.1, toIdx n p.2 with
        | some i, some j => L.addPair i j
        | _, _ => L) L0) i = some j → (i.1 + 1, j.1 + 1) ∈ S := by
    intro lst
    induction lst with
    | nil => intro L0 _ h0 i j h; exact h0 i j h
    | cons p rest ih =>
      intro L0 hmem h0
      simp only [List.foldl_cons]
      apply ih _ (fun q hq => hmem q (List.mem_cons_of_mem _ hq))
      intro i j hij
      rcases ha : toIdx n p.1 with _ | a <;> rcases hc : toIdx n p.2 with _ | c <;>
        simp only [ha, hc] at hij
      · exact h0 i j hij
      · exact h0 i j hij
      · exact h0 i j hij
      · by_cases hcond : L0 a = none ∧ L0.symm c = none
        · rw [addPair_apply _ _ _ hcond.1 hcond.2] at hij
          split_ifs at hij with hia
          · simp only [Option.some.injEq] at hij
            have e1 : i.1 + 1 = p.1 := by rw [hia]; exact toIdx_some _ _ ha
            have e2 : j.1 + 1 = p.2 := by rw [← hij]; exact toIdx_some _ _ hc
            have hp : p = (i.1 + 1, j.1 + 1) := Prod.ext e1.symm e2.symm
            rw [← hp]
            exact hmem p List.mem_cons_self
          · exact h0 i j hij
        · rw [addPair_of_not _ _ _ hcond] at hij
          exact h0 i j hij
  exact key _ ⊥ (fun p hp => Finset.mem_toList.mp hp) (fun i j h => by simp at h) i j h

lemma invL_rec (S : Finset (ℕ × ℕ)) (x v : ℕ) (hx : x ≠ 0)
    (h : invL (labelDbOf (n := n) S) x = some v) : (v, x) ∈ S := by
  unfold invL at h
  rw [if_neg hx] at h
  rcases hj : toIdx n x with _ | j
  · rw [hj] at h; simp at h
  · rw [hj] at h
    simp only [Option.bind_some, Option.map_eq_some_iff] at h
    obtain ⟨i, hi, rfl⟩ := h
    have hij : (labelDbOf (n := n) S) i = some j := (PEquiv.eq_some_iff _).mp hi
    have := labelDbOf_rec S i j hij
    rw [toIdx_some _ _ hj] at this
    exact this

lemma edgeDbOf_mem {l : ℕ} {G : WeldedInstance n} (S : Finset (Edge × Edge)) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) (hS : (e.1, f.1) ∈ S)
    (havoid : ∀ θ ∈ S, θ ≠ (e.1, f.1) → θ.1 ≠ e.1 ∧ θ.2 ≠ f.1) :
    (e.1, f.1) ∈ recs (edgeDbOf l G S) := by
  apply mem_recs_of _ b e f
  set F : InjDb (classSize l G b) → Edge × Edge → InjDb (classSize l G b) := fun I p =>
    if h : p.1 ∈ G.classEdges l b.1 ∧ p.2 ∈ G.classEdges l b.1 then
      I.addPair (edgeIdx l G b ⟨p.1, h.1⟩) (edgeIdx l G b ⟨p.2, h.2⟩)
    else I with hF
  have hdef : edgeDbOf l G S b = S.toList.foldl F ⊥ := rfl
  rw [hdef]
  set ie := edgeIdx l G b e
  set jf := edgeIdx l G b f
  have hA : ∀ I p, I ie = some jf → (F I p) ie = some jf := by
    intro I p hI
    simp only [hF]
    split_ifs with h
    · by_cases hc : I (edgeIdx l G b ⟨p.1, h.1⟩) = none ∧
          I.symm (edgeIdx l G b ⟨p.2, h.2⟩) = none
      · rw [addPair_apply _ _ _ hc.1 hc.2, if_neg]
        · exact hI
        · intro hx; rw [hx, hc.1] at hI; exact absurd hI (by simp)
      · rw [addPair_of_not _ _ _ hc]; exact hI
    · exact hI
  have hB : ∀ I (p : Edge × Edge), I ie = none → I.symm jf = none → p.1 ≠ e.1 → p.2 ≠ f.1 →
      (F I p) ie = none ∧ (F I p).symm jf = none := by
    intro I p h1 h2 hp1 hp2
    simp only [hF]
    split_ifs with h
    · have hx : ie ≠ edgeIdx l G b ⟨p.1, h.1⟩ := by
        intro hx
        have := (edgeIdx l G b).injective hx
        exact hp1 (congrArg Subtype.val this).symm
      have hy : jf ≠ edgeIdx l G b ⟨p.2, h.2⟩ := by
        intro hy
        have := (edgeIdx l G b).injective hy
        exact hp2 (congrArg Subtype.val this).symm
      by_cases hc : I (edgeIdx l G b ⟨p.1, h.1⟩) = none ∧
          I.symm (edgeIdx l G b ⟨p.2, h.2⟩) = none
      · rw [addPair_apply _ _ _ hc.1 hc.2, addPair_symm_apply _ _ _ hc.1 hc.2, if_neg hx,
          if_neg hy]
        exact ⟨h1, h2⟩
      · rw [addPair_of_not _ _ _ hc]; exact ⟨h1, h2⟩
    · exact ⟨h1, h2⟩
  have hC : ∀ I, I ie = none → I.symm jf = none → (F I (e.1, f.1)) ie = some jf := by
    intro I h1 h2
    simp only [hF]
    rw [dif_pos ⟨e.2, f.2⟩]
    rw [addPair_apply _ _ _ h1 h2]
    simp [ie]
  have hkeep : ∀ (lst : List (Edge × Edge)) I, I ie = some jf → (lst.foldl F I) ie = some jf := by
    intro lst
    induction lst with
    | nil => intro I h; exact h
    | cons p rest ih => intro I h; exact ih _ (hA I p h)
  have hadd : ∀ (lst : List (Edge × Edge)) I, (e.1, f.1) ∈ lst → I ie = none → I.symm jf = none →
      (∀ p ∈ lst, p ≠ (e.1, f.1) → p.1 ≠ e.1 ∧ p.2 ≠ f.1) → (lst.foldl F I) ie = some jf := by
    intro lst
    induction lst with
    | nil => intro I h; simp at h
    | cons p rest ih =>
      intro I hmem h1 h2 hav
      simp only [List.foldl_cons]
      by_cases hp : p = (e.1, f.1)
      · subst hp
        exact hkeep rest _ (hC I h1 h2)
      · have hmem' : (e.1, f.1) ∈ rest := by
          rcases List.mem_cons.mp hmem with h | h
          · exact absurd h.symm hp
          · exact h
        obtain ⟨hp1, hp2⟩ := hav p List.mem_cons_self hp
        obtain ⟨h1', h2'⟩ := hB I p h1 h2 hp1 hp2
        exact ih _ hmem' h1' h2' (fun q hq => hav q (List.mem_cons_of_mem _ hq))
  exact hadd _ ⊥ (Finset.mem_toList.mpr hS) (by simp) (by simp)
    (fun p hp => havoid p (Finset.mem_toList.mp hp))

/-! ### Welded-graph facts used for the record `ρ` -/

lemma eAlpha_spec (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (e : Edge)
    (h : G.eAlpha v α = some e) : e ∈ G.edges ∧ G.color e = α ∧ e.Incident n v := by
  unfold eAlpha at h
  split_ifs at h with h'
  cases h
  exact Classical.choose_spec h'

lemma color_of_wld {l : ℕ} (G : WeldedInstance n) (α : Fin 3) (e : Edge)
    (he : e ∈ G.classEdges l (.wld α)) : G.color e = α := by
  unfold classEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨_, hb⟩ := he
  cases e with
  | tree v =>
    simp only [bEdge] at hb
    split_ifs at hb <;> simp at hb
  | weld u w =>
    simp only [bEdge, Option.some.injEq, EdgeClass.wld.injEq] at hb
    exact hb

lemma permData_edge {l : ℕ} (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (t : Bool) (h : permData l G v α = some ⟨b, e, t⟩) :
    G.eAlpha v α = some e.1 := by
  unfold permData at h
  split_ifs at h with hv
  rcases he : G.eAlpha v α with _ | e0
  · rw [he] at h; simp at h
  · rw [he] at h
    simp only at h
    split_ifs at h with h'
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨hb, hrest⟩ := h
    subst hb
    simp only [heq_eq_eq, Prod.mk.injEq] at hrest
    rw [← hrest.1]

lemma nbhd_mem (G : WeldedInstance n) (w : ℕ) (e : Edge) (he : e ∈ G.edges)
    (hinc : e.Incident n w) : e.tail ∈ nbhd G w ∧ e.head n ∈ nbhd G w := by
  classical
  unfold nbhd
  constructor <;> apply Finset.mem_insert_of_mem <;> rw [Finset.mem_biUnion] <;>
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hinc⟩, by simp⟩

lemma rho_in_suppOut {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (ρ : Fin 3 × Edge × Edge) :
    ρ.2.1.tail ∈ D.suppOut ρ ∧ ρ.2.2.tail ∈ D.suppOut ρ := by
  unfold Desc.suppOut suppOf Desc.outRecs
  constructor <;> rw [Finset.mem_union] <;> right <;> rw [Finset.mem_biUnion] <;>
    exact ⟨(ρ.2.1, ρ.2.2), Finset.mem_insert_self _ _, by simp⟩

lemma not_rho_edge {l : ℕ} {G : WeldedInstance n} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (D : Desc l G) (ϕ : List (Fin 3) → Option ℕ) (hgood : Good l G ρ σ D ϕ)
    (s : List (Fin 3)) (hs : s ∈ D.H) (hne : s ≠ []) (w : ℕ) (hw : ϕ s = some w) (β : Fin 3)
    (e : Edge) (he : G.eAlpha w β = some e) : e ≠ ρ.2.1 ∧ e ≠ ρ.2.2 := by
  obtain ⟨hmem, _, hinc⟩ := eAlpha_spec G w β e he
  have hdis := hgood.2.2.1 s hs hne
  rw [hw] at hdis
  simp only [nbhdO] at hdis
  obtain ⟨ht, _⟩ := nbhd_mem G w e hmem hinc
  obtain ⟨h1, h2⟩ := rho_in_suppOut D ρ
  constructor
  · rintro rfl
    exact Finset.disjoint_left.mp hdis ht h1
  · rintro rfl
    exact Finset.disjoint_left.mp hdis ht h2

lemma rho_mem_Iphi {l : ℕ} {G : WeldedInstance n} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (hρ : ρ ∈ weldRecords l G) (D : Desc l G) (ϕ : List (Fin 3) → Option ℕ)
    (hgood : Good l G ρ σ D ϕ)
    (hCout : ∀ θ ∈ recs D.Cout, θ.1 ≠ ρ.2.1 ∧ θ.2 ≠ ρ.2.2)
    (hpre : ∀ s ∈ D.H, s ≠ [] → s.dropLast ≠ [] → s.dropLast ∈ D.H)
    (hroot : ∀ s ∈ D.H, s ≠ [] → s.dropLast = [] → s.getLast?.getD 0 ≠ ρ.1) :
    (ρ.2.1, ρ.2.2) ∈ recs (Iphi D ρ ϕ).2 := by
  classical
  have hρ' := hρ
  unfold weldRecords at hρ'
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product] at hρ'
  obtain ⟨α, ⟨e₀, f₀⟩, ⟨he₀, hf₀⟩, hρeq⟩ := hρ'
  have hα : ρ.1 = α := by rw [← hρeq]
  have he : ρ.2.1 ∈ G.classEdges l (.wld ρ.1) := by rw [← hρeq]; exact he₀
  have hf : ρ.2.2 ∈ G.classEdges l (.wld ρ.1) := by rw [← hρeq]; exact hf₀
  have hce := color_of_wld G ρ.1 ρ.2.1 he
  have hcf := color_of_wld G ρ.1 ρ.2.2 hf
  let b0 : PClass n l := ⟨.wld ρ.1, by unfold BEdge; simp⟩
  show (ρ.2.1, ρ.2.2) ∈ recs (edgeDbOf l G (Cpairs D ρ ϕ))
  apply edgeDbOf_mem (Cpairs D ρ ϕ) b0 ⟨ρ.2.1, he⟩ ⟨ρ.2.2, hf⟩
  · unfold Cpairs Desc.outRecs
    exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
  · intro θ hθ hθne
    unfold Cpairs Desc.outRecs at hθ
    rw [Finset.mem_union, Finset.mem_insert] at hθ
    rcases hθ with (h | h) | h
    · exact absurd h hθne
    · exact hCout θ h
    · rw [Finset.mem_biUnion] at h
      obtain ⟨s, hs, hθs⟩ := h
      rw [Finset.mem_filter] at hs
      set β := s.getLast?.getD 0
      rcases hu : ϕ s.dropLast with _ | u
      · simp [thetaRec, hu] at hθs
      rcases hw : ϕ s with _ | w
      · simp [thetaRec, hu, hw] at hθs
      rcases h1 : G.eAlpha u β with _ | e₁
      · simp [thetaRec, hu, hw, h1] at hθs
      rcases h2 : G.eAlpha w β with _ | e₂
      · simp [thetaRec, hu, hw, h1, h2] at hθs
      simp only [thetaRec, hu, hw, h1, h2, Option.mem_toFinset, Option.mem_def,
        Option.some.injEq] at hθs
      have hE2 := not_rho_edge ρ σ D ϕ hgood s hs.1 hs.2 w hw β e₂ h2
      have hE1 : e₁ ≠ ρ.2.1 ∧ e₁ ≠ ρ.2.2 := by
        by_cases hdl : s.dropLast = []
        · have hβ := hroot s hs.1 hs.2 hdl
          have hc1 := (eAlpha_spec G u β e₁ h1).2.1
          constructor
          · rintro rfl; exact hβ (hc1.symm.trans hce)
          · rintro rfl; exact hβ (hc1.symm.trans hcf)
        · exact not_rho_edge ρ σ D ϕ hgood s.dropLast (hpre s hs.1 hs.2 hdl) hdl u hu β e₁ h1
      rw [← hθs]
      split_ifs
      · exact ⟨hE1.1, hE2.2⟩
      · exact ⟨hE2.1, hE1.2⟩

lemma gVec_Supp {l : ℕ} {G : WeldedInstance n} (ρ : Fin 3 × Edge × Edge) (σ : Bool)
    (D : Desc l G) (R : Db l G → Prop)
    (h : ∀ ϕ, Good l G ρ σ D ϕ → R (Iphi D ρ ϕ)) : Supp R (gVec l G ρ σ D) := by
  unfold gVec
  apply Supp_sum
  intro ϕ _
  split_ifs with hg
  · exact Supp_smul _ (Supp_ket _ (h _ hg))
  · exact Supp_zero _

/-! ### The compression primitives keep `ρ` -/

lemma pCinvLab_Supp {l : ℕ} {G : WeldedInstance n} (θ : Edge × Edge) (q : QReg n) (I : Db l G)
    (hI : θ ∈ recs I.2) :
    Supp (fun p : QReg n × Db l G => θ ∈ recs p.2.2) (pCinvLab l G (WeldedPath.ket (q, I))) := by
  unfold pCinvLab
  rw [ofBasis_ket]
  simp only
  split
  · exact partImg_Supp _ _ _ (fun a' _ => hI)
  · exact Supp_ket _ hI

lemma pCforLab_Supp {l : ℕ} {G : WeldedInstance n} (θ : Edge × Edge) (q : QReg n) (I : Db l G)
    (hI : θ ∈ recs I.2) :
    Supp (fun p : QReg n × Db l G => θ ∈ recs p.2.2) (pCforLab l G (WeldedPath.ket (q, I))) := by
  unfold pCforLab
  rw [ofBasis_ket]
  simp only
  split
  · exact Supp_ket _ hI
  · split_ifs
    · exact Supp_ket _ hI
    · split
      · exact partImg_Supp _ _ _ (fun a' _ => hI)
      · exact Supp_ket _ hI

lemma pCedgFresh_Supp {l : ℕ} {G : WeldedInstance n} (θ : Edge × Edge) (q : QReg n) (I : Db l G)
    (hI : θ ∈ recs I.2)
    (hq : ∀ v (b : PClass n l) (e : ↥(G.classEdges l b.1)) (t : Bool), bitsToNat q.1.1 ≠ 0 →
      invL I.1 (bitsToNat q.1.1) = some v → permData l G v q.1.2 = some ⟨b, e, t⟩ →
      (if t then θ.1 ≠ e.1 else θ.2 ≠ e.1)) :
    Supp (fun p : QReg n × Db l G => θ ∈ recs p.2.2) (pCedgFresh l G (WeldedPath.ket (q, I))) := by
  unfold pCedgFresh
  rw [ofBasis_ket]
  simp only
  split_ifs with hx
  · exact Supp_ket _ hI
  · rcases h1 : invL I.1 (bitsToNat q.1.1) with _ | v
    · simp only [h1]; exact Supp_ket _ hI
    · simp only [h1]
      rcases h2 : permData l G v q.1.2 with _ | ⟨b, e, t⟩
      · simp only [h2]; exact Supp_ket _ hI
      · simp only [h2]
        apply partImg_Supp
        intro C' hC'
        by_contra hn
        apply hC'
        rw [inner_ket_left]
        exact pCfreshOp_Supp I.1 b e t I.2 θ hI (hq v b e t hx h1 h2) C' hn

lemma primOpA_Supp {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (θ : Edge × Edge) (V : Prim) (p : (QReg n × W) × Db l G) (hI : θ ∈ recs p.2.2)
    (hq : V = .edge → ∀ v (b : PClass n l) (e : ↥(G.classEdges l b.1)) (t : Bool),
      bitsToNat p.1.1.1.1 ≠ 0 → invL p.2.1 (bitsToNat p.1.1.1.1) = some v →
      permData l G v p.1.1.1.2 = some ⟨b, e, t⟩ → (if t then θ.1 ≠ e.1 else θ.2 ≠ e.1)) :
    Supp (fun p : (QReg n × W) × Db l G => θ ∈ recs p.2.2)
      (primOpA l G W V (WeldedPath.ket p)) := by
  unfold primOpA liftOracle
  rw [ofBasis_ket]
  apply partImg_Supp
  intro a' ha'
  by_contra hn
  apply ha'
  rw [inner_ket_left]
  have key : Supp (fun p : QReg n × Db l G => θ ∈ recs p.2.2)
      (primOp l G V (WeldedPath.ket (p.1.1, p.2))) := by
    cases V with
    | invLab => exact pCinvLab_Supp θ p.1.1 p.2 hI
    | forLab => exact pCforLab_Supp θ p.1.1 p.2 hI
    | edge => exact pCedgFresh_Supp θ p.1.1 p.2 hI (hq rfl)
  exact key a' hn

lemma ketTensor_expand {A X : Type*} [Fintype X] [DecidableEq A] [DecidableEq X] (a : A)
    (w : Hil X) : ketTensor (WeldedPath.ket a) w = ∑ I : X, (w I) • WeldedPath.ket (a, I) := by
  ext ⟨a', I'⟩
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [ketTensor, WeldedPath.ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    PiLp.single_apply]
  by_cases ha : a' = a
  · subst ha
    rw [Finset.sum_eq_single I']
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · simp [ha]

lemma op_ketTensor_Supp {X Y A : Type*} [Fintype X] [DecidableEq A] [DecidableEq X]
    (T : Hil (A × X) →L[ℂ] Hil Y) (Q : Y → Prop) (R : X → Prop) (a : A) (w : Hil X)
    (hw : Supp R w) (hT : ∀ I, R I → Supp Q (T (WeldedPath.ket (a, I)))) :
    Supp Q (T (ketTensor (WeldedPath.ket a) w)) := by
  rw [ketTensor_expand, map_sum]
  apply Supp_sum
  intro I _
  rw [map_smul]
  by_cases hI : R I
  · exact Supp_smul _ (hT I hI)
  · rw [hw I hI, zero_smul]; exact Supp_zero Q

lemma Supp_mono {X : Type*} {P P' : X → Prop} (h : ∀ x, P x → P' x) {v : Hil X} (hv : Supp P v) :
    Supp P' v := fun x hx => hv x (fun hp => hx (h x hp))

/-! ### Color trees and label records -/

lemma hpre_of_CT (α : Fin 3) (H : Finset (List (Fin 3))) (hCT : IsColorTree α H) :
    ∀ s ∈ H, s ≠ [] → s.dropLast ≠ [] → s.dropLast ∈ H := by
  intro s hs _ _
  rw [List.dropLast_eq_take]
  exact hCT.2.1 s hs _

lemma single_of_dropLast (s : List (Fin 3)) (hne : s ≠ []) (hdl : s.dropLast = []) :
    s = [s.getLast?.getD 0] := by
  have hlen : s.length = 1 := by
    have : s.dropLast.length = s.length - 1 := List.length_dropLast
    rw [hdl] at this
    have hpos : 0 < s.length := List.length_pos_iff.mpr hne
    simp at this
    omega
  match s, hlen with
  | [x], _ => simp

lemma hroot_of_CT (α : Fin 3) (H : Finset (List (Fin 3))) (hCT : IsColorTree α H) :
    ∀ s ∈ H, s ≠ [] → s.dropLast = [] → s.getLast?.getD 0 ≠ α := by
  intro s hs hne hdl
  have hval := (hCT.2.2 s hs).1
  have hs1 := single_of_dropLast s hne hdl
  apply hval
  rw [hs1]
  simp

lemma Lpairs_mem {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (ϕ : List (Fin 3) → Option ℕ)
    (v x : ℕ) (h : (v, x) ∈ Lpairs D ϕ) :
    ∃ p ∈ D.P, p.1 ≠ Sum.inl 0 ∧ jphi ϕ p.1 = some v ∧ p.2 = x := by
  unfold Lpairs at h
  rw [Finset.mem_biUnion] at h
  obtain ⟨p, hp, hmem⟩ := h
  rw [Finset.mem_filter] at hp
  rcases hj : jphi ϕ p.1 with _ | j
  · rw [hj] at hmem; simp at hmem
  · rw [hj] at hmem
    simp only [Finset.mem_singleton, Prod.mk.injEq] at hmem
    exact ⟨p, hp.1, hp.2, by rw [hj, hmem.1], hmem.2.symm⟩

lemma invL_Iphi {l : ℕ} {G : WeldedInstance n} (D : Desc l G) (ρ : Fin 3 × Edge × Edge)
    (ϕ : List (Fin 3) → Option ℕ) (x v : ℕ) (hx : x ≠ 0)
    (h : invL (Iphi D ρ ϕ).1 x = some v) :
    ∃ p ∈ D.P, p.1 ≠ Sum.inl 0 ∧ jphi ϕ p.1 = some v ∧ p.2 = x :=
  Lpairs_mem D ϕ v x (invL_rec (Lpairs D ϕ) x v hx h)

lemma outSrc_eq {l : ℕ} {G : WeldedInstance n} (D : Desc l G)
    (hinj : ∀ p ∈ D.P, ∀ p' ∈ D.P, p.2 = p'.2 → p = p') (u x : ℕ) (h : (Sum.inl u, x) ∈ D.P) :
    D.outSrc x = some u := by
  have : D.outPre x = {u} := by
    ext w
    simp only [Desc.outPre, Finset.mem_biUnion, Finset.mem_singleton]
    constructor
    · rintro ⟨p, hp, hw⟩
      split_ifs at hw with hpx
      · have := hinj p hp _ h hpx
        subst this
        simpa using hw
      · simp at hw
    · rintro rfl
      exact ⟨_, h, by simp⟩
  unfold Desc.outSrc
  rw [this]
  simp

/-! ### Final assembly from the support facts -/

lemma final_of_KC {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (ρ : Fin 3 × Edge × Edge) (σ : Bool) (a : QReg n × W) (V : Prim) (g : AGroup l G)
    (c₀ : ℂ) (c : AVal → ℂ) (R : Db l G → Prop)
    (hR1 : ∀ I, R I → (ρ.2.1, ρ.2.2) ∈ recs I.2)
    (hR2 : ∀ I, R I → (V = .edge → ∀ v (b : PClass n l) (e : ↥(G.classEdges l b.1)) (t : Bool),
      bitsToNat a.1.1.1 ≠ 0 → invL I.1 (bitsToNat a.1.1.1) = some v →
      permData l G v a.1.1.2 = some ⟨b, e, t⟩ → (if t then ρ.2.1 ≠ e.1 else ρ.2.2 ≠ e.1)))
    (hbase : ∀ ϕ, Good l G ρ σ g.base ϕ → R (Iphi g.base ρ ϕ))
    (hext : ∀ z ∈ g.Zset l G ρ σ a, ∀ ϕ, Good l G ρ σ (g.ext l G a z) ϕ →
      R (Iphi (g.ext l G a z) ρ ϕ)) :
    projRho l G W ρ (zeta l G ρ σ a g c₀ c) = zeta l G ρ σ a g c₀ c ∧
      projRho l G W ρ (primOpA l G W V (zeta l G ρ σ a g c₀ c)) =
        primOpA l G W V (zeta l G ρ σ a g c₀ c) ∧
      projRho l G W ρ (zetaP l G ρ σ a g c₀ c) = zetaP l G ρ σ a g c₀ c := by
  have hw : ∀ (d₀ : ℂ) (d : AVal → ℂ), Supp R (d₀ • gVec l G ρ σ g.base +
      ∑ z ∈ g.Zset l G ρ σ a, d z • gVec l G ρ σ (g.ext l G a z)) := by
    intro d₀ d
    refine Supp_add (Supp_smul _ (gVec_Supp ρ σ _ R hbase)) (Supp_sum _ _ ?_)
    intro z hz
    exact Supp_smul _ (gVec_Supp ρ σ _ R (hext z hz))
  refine ⟨?_, ?_, ?_⟩
  · unfold projRho zeta
    apply diagProj_of_Supp
    exact ketTensor_Supp (Q := fun I : Db l G => (ρ.2.1, ρ.2.2) ∈ recs I.2) _ _
      (Supp_mono hR1 (hw c₀ c))
  · unfold projRho
    apply diagProj_of_Supp
    unfold zeta
    apply op_ketTensor_Supp _ _ R _ _ (hw c₀ c)
    intro I hI
    exact primOpA_Supp _ V (a, I) (hR1 I hI) (hR2 I hI)
  · unfold projRho zetaP
    apply diagProj_of_Supp
    exact ketTensor_Supp (Q := fun I : Db l G => (ρ.2.1, ρ.2.2) ∈ recs I.2) _ _
      (Supp_mono hR1 (hw _ _))

lemma recs_addRec_sub {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) : recs (addRec C b e f) ⊆ insert (e.1, f.1) (recs C) := by
  by_cases h : C b (edgeIdx l G b e) = none ∧ (C b).symm (edgeIdx l G b f) = none
  · rw [recs_addRec C b e f h.1 h.2]
  · have : addRec C b e f = C := by
      unfold addRec
      rw [addPair_of_not _ _ _ h, Function.update_eq_self]
    rw [this]; exact Finset.subset_insert _ _

lemma rho_classes {l : ℕ} {G : WeldedInstance n} (ρ : Fin 3 × Edge × Edge)
    (hρ : ρ ∈ weldRecords l G) :
    ρ.2.1 ∈ G.classEdges l (.wld ρ.1) ∧ ρ.2.2 ∈ G.classEdges l (.wld ρ.1) := by
  unfold weldRecords at hρ
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product] at hρ
  obtain ⟨α, ⟨e₀, f₀⟩, ⟨he₀, hf₀⟩, hρeq⟩ := hρ
  rw [← hρeq]
  exact ⟨he₀, hf₀⟩

/-- The query condition: the queried edge is not the relevant edge of `ρ`. -/
def QC {l : ℕ} {G : WeldedInstance n} {W : Type} (ρ : Fin 3 × Edge × Edge) (a : QReg n × W)
    (V : Prim) (I : Db l G) : Prop :=
  V = .edge → ∀ v (b : PClass n l) (e : ↥(G.classEdges l b.1)) (t : Bool),
    bitsToNat a.1.1.1 ≠ 0 → invL I.1 (bitsToNat a.1.1.1) = some v →
    permData l G v a.1.1.2 = some ⟨b, e, t⟩ → (if t then ρ.2.1 ≠ e.1 else ρ.2.2 ≠ e.1)

/-- The support predicate of the basis databases occurring in `ζ_b` and `ζ'_b`. -/
def RR {l : ℕ} {G : WeldedInstance n} {W : Type} (ρ : Fin 3 × Edge × Edge) (a : QReg n × W)
    (V : Prim) (I : Db l G) : Prop :=
  (ρ.2.1, ρ.2.2) ∈ recs I.2 ∧ QC ρ a V I

end WTH427

open WeldedTreeHard

open WTH427 in
/-- **Observation 4.27** (Miloschewsky–Podder, arXiv:2609.20651v1, Observation 4.27, p. 42). Fix some type
{(i), (ii), (iii), (iv)} and a group `b`. Then `Π_ρ ζ_b = ζ_b`, `Π_ρ V ζ_b = V ζ_b`, `Π_ρ ζ'_b = ζ'_b` (102).

**Formalization Note.** For `b ∈ B_{V,a,j}`, `j ∈ [0, T]`, and any coefficients. Standing assumptions of Section 4.3 (p. 30): `n ≥ 16` even, any valid welded tree (`l = n/2`), a fixed weld record `ρ` and direction `σ`, `T = 8q + 1` for a number of queries `q ≥ 1`, and Eq. (61) `2^{14}(T + 1)^4/√N < 1`. -/
theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) (σ : Bool) (q : ℕ) (hq : 1 ≤ q)
    (h61 : (2 : ℝ) ^ 14 * ((numSteps q : ℝ) + 1) ^ 4 / Real.sqrt (2 ^ n) < 1) (W : Type) [Fintype W] [DecidableEq W] (a : QReg n × W) (V : Prim) (j : ℕ) (hj : j ≤ (numSteps q))
    (g : AGroup (n / 2) G) (hg : IsGroup (n / 2) G ρ σ (numSteps q) V a j g) (c₀ : ℂ) (c : AVal → ℂ) :
    projRho (n / 2) G W ρ (zeta (n / 2) G ρ σ a g c₀ c) = zeta (n / 2) G ρ σ a g c₀ c ∧
      projRho (n / 2) G W ρ (primOpA (n / 2) G W V (zeta (n / 2) G ρ σ a g c₀ c)) =
        primOpA (n / 2) G W V (zeta (n / 2) G ρ σ a g c₀ c) ∧
      projRho (n / 2) G W ρ (zetaP (n / 2) G ρ σ a g c₀ c) = zetaP (n / 2) G ρ σ a g c₀ c := by
  classical
  have hcl := rho_classes ρ hρ
  have hce := color_of_wld G ρ.1 ρ.2.1 hcl.1
  have hcf := color_of_wld G ρ.1 ρ.2.2 hcl.2
  cases g with
  | inv D =>
    obtain ⟨hVD, _, hprim, _⟩ := hg
    obtain ⟨hCT, _, _, _, _, _, hCout, _, _⟩ := hVD
    have hVne : V ≠ .edge := by rw [← hprim]; simp [AGroup.prim]
    have hD : ∀ z, ((AGroup.inv D).ext (n / 2) G a z).Cout = D.Cout ∧
        ((AGroup.inv D).ext (n / 2) G a z).H = D.H := by
      intro z; cases z <;> simp [AGroup.ext, AGroup.base]
    apply final_of_KC ρ σ a V (AGroup.inv D) c₀ c (RR ρ a V) (fun I hI => hI.1) (fun I hI => hI.2)
    · intro ϕ hgood
      exact ⟨rho_mem_Iphi ρ σ hρ D ϕ hgood hCout (hpre_of_CT _ _ hCT) (hroot_of_CT _ _ hCT),
        fun h => absurd h hVne⟩
    · intro z _ ϕ hgood
      obtain ⟨h1, h2⟩ := hD z
      refine ⟨rho_mem_Iphi ρ σ hρ _ ϕ hgood (by rw [h1]; exact hCout)
        (by rw [h2]; exact hpre_of_CT _ _ hCT) (by rw [h2]; exact hroot_of_CT _ _ hCT),
        fun h => absurd h hVne⟩
  | forw D w =>
    obtain ⟨hVD, _, hprim, _⟩ := hg
    obtain ⟨hCT, _, _, _, _, _, hCout, _, _⟩ := hVD
    have hVne : V ≠ .edge := by rw [← hprim]; simp [AGroup.prim]
    have hD : ∀ z, ((AGroup.forw D w).ext (n / 2) G a z).Cout = D.Cout ∧
        ((AGroup.forw D w).ext (n / 2) G a z).H = D.H := by
      intro z; cases z <;> simp [AGroup.ext, AGroup.base]
    apply final_of_KC ρ σ a V (AGroup.forw D w) c₀ c (RR ρ a V) (fun I hI => hI.1)
      (fun I hI => hI.2)
    · intro ϕ hgood
      exact ⟨rho_mem_Iphi ρ σ hρ D ϕ hgood hCout (hpre_of_CT _ _ hCT) (hroot_of_CT _ _ hCT),
        fun h => absurd h hVne⟩
    · intro z _ ϕ hgood
      obtain ⟨h1, h2⟩ := hD z
      refine ⟨rho_mem_Iphi ρ σ hρ _ ϕ hgood (by rw [h1]; exact hCout)
        (by rw [h2]; exact hpre_of_CT _ _ hCT) (by rw [h2]; exact hroot_of_CT _ _ hCT),
        fun h => absurd h hVne⟩
  | outE D =>
    obtain ⟨hVD, _, hprim, hm⟩ := hg
    obtain ⟨hCT, _, hPinj2, _, _, _, hCout, _, _⟩ := hVD
    obtain ⟨u, _, huP, hx0, b, h, isTail, hperm, hθ⟩ := hm
    have hθρ : if isTail then ρ.2.1 ≠ h.1 else ρ.2.2 ≠ h.1 :=
      hθ (ρ.2.1, ρ.2.2) (Finset.mem_insert_self _ _)
    have hsrc : D.outSrc (qLab a) = some u := outSrc_eq D hPinj2 u _ huP
    -- the query condition for any description with the same `P`
    have hQC : ∀ (D' : Desc (n / 2) G), D'.P = D.P → ∀ ϕ, QC ρ a V (Iphi D' ρ ϕ) := by
      intro D' hP ϕ _ v b' e' t' hx hinv hperm'
      obtain ⟨p, hp, _, hjp, hp2⟩ := invL_Iphi D' ρ ϕ _ v hx hinv
      rw [hP] at hp
      have hpu := hPinj2 p hp _ huP hp2
      rw [hpu] at hjp
      simp only [jphi, Option.some.injEq] at hjp
      subst hjp
      have hq' : permData (n / 2) G u (qCol a) = some ⟨b', e', t'⟩ := hperm'
      rw [hperm] at hq'
      simp only [Option.some.injEq, Sigma.mk.injEq] at hq'
      obtain ⟨rfl, hh⟩ := hq'
      rw [heq_eq_eq, Prod.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      exact hθρ
    apply final_of_KC ρ σ a V (AGroup.outE D) c₀ c (RR ρ a V) (fun I hI => hI.1)
      (fun I hI => hI.2)
    · intro ϕ hgood
      exact ⟨rho_mem_Iphi ρ σ hρ D ϕ hgood hCout (hpre_of_CT _ _ hCT) (hroot_of_CT _ _ hCT),
        hQC D rfl ϕ⟩
    · intro z hz ϕ hgood
      simp only [AGroup.Zset, hsrc, hperm] at hz
      rw [Finset.mem_image] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      rw [Finset.mem_filter] at hz'
      obtain ⟨hzc, hzθ, _, _⟩ := hz'
      have hzρ := hzθ (ρ.2.1, ρ.2.2) (Finset.mem_insert_self _ _)
      have hext : (AGroup.outE D).ext (n / 2) G a (AVal.edge z') =
          { D with Cout := if isTail then addRec D.Cout b h ⟨z', hzc⟩
            else addRec D.Cout b ⟨z', hzc⟩ h } := by
        simp only [AGroup.ext, hsrc, hperm, dif_pos hzc]
      rw [hext] at hgood ⊢
      set D' : Desc (n / 2) G := { D with Cout := (if isTail then addRec D.Cout b h ⟨z', hzc⟩
            else addRec D.Cout b ⟨z', hzc⟩ h) } with hD'
      have hP' : D'.P = D.P := rfl
      have hH' : D'.H = D.H := rfl
      have hC' : D'.Cout = (if isTail then addRec D.Cout b h ⟨z', hzc⟩
            else addRec D.Cout b ⟨z', hzc⟩ h) := rfl
      refine ⟨rho_mem_Iphi ρ σ hρ D' ϕ hgood ?_ (by rw [hH']; exact hpre_of_CT _ _ hCT)
        (by rw [hH']; exact hroot_of_CT _ _ hCT), hQC D' hP' ϕ⟩
      intro θ hθ'
      rw [hC'] at hθ'
      split_ifs at hθ' with ht
      · have := recs_addRec_sub D.Cout b h ⟨z', hzc⟩ hθ'
        rw [Finset.mem_insert] at this
        rcases this with rfl | hm
        · simp only [ht, if_true] at hθρ
          exact ⟨fun e => hθρ e.symm, fun e => hzρ.2 e.symm⟩
        · exact hCout θ hm
      · have := recs_addRec_sub D.Cout b ⟨z', hzc⟩ h hθ'
        rw [Finset.mem_insert] at this
        rcases this with rfl | hm
        · simp only [ht, Bool.false_eq_true, if_false] at hθρ
          exact ⟨fun e => hzρ.1 e.symm, fun e => hθρ e.symm⟩
        · exact hCout θ hm
  | inE D τ =>
    obtain ⟨hVD, _, hprim, hm⟩ := hg
    obtain ⟨hCT, _, hPinj2, _, _, _, hCout, _, _⟩ := hVD
    obtain ⟨hτH, hτP, _, hτ0, _, _⟩ := hm
    have hQC : ∀ (D' : Desc (n / 2) G), D'.P = D.P → τ ∈ D'.H → ∀ ϕ, Good (n / 2) G ρ σ D' ϕ →
        QC ρ a V (Iphi D' ρ ϕ) := by
      intro D' hP hτ' ϕ hgood _ v b' e' t' hx hinv hperm'
      obtain ⟨p, hp, _, hjp, hp2⟩ := invL_Iphi D' ρ ϕ _ v hx hinv
      rw [hP] at hp
      have hpu := hPinj2 p hp _ hτP hp2
      rw [hpu] at hjp
      simp only [jphi] at hjp
      have he' := permData_edge G v _ b' e' t' hperm'
      have hne : e'.1 ≠ ρ.2.1 ∧ e'.1 ≠ ρ.2.2 := by
        by_cases hτe : τ = []
        · have hβ := hτ0 hτe
          have hc := (eAlpha_spec G v _ e'.1 he').2.1
          constructor
          · intro h; rw [h, hce] at hc; exact hβ hc.symm
          · intro h; rw [h, hcf] at hc; exact hβ hc.symm
        · exact not_rho_edge ρ σ D' ϕ hgood τ hτ' hτe v hjp _ e'.1 he'
      split_ifs
      · exact fun h => hne.1 h.symm
      · exact fun h => hne.2 h.symm
    apply final_of_KC ρ σ a V (AGroup.inE D τ) c₀ c (RR ρ a V) (fun I hI => hI.1)
      (fun I hI => hI.2)
    · intro ϕ hgood
      exact ⟨rho_mem_Iphi ρ σ hρ D ϕ hgood hCout (hpre_of_CT _ _ hCT) (hroot_of_CT _ _ hCT),
        hQC D rfl hτH ϕ hgood⟩
    · intro z hz ϕ hgood
      simp only [AGroup.Zset, Finset.mem_singleton] at hz
      subst hz
      have hext : (AGroup.inE D τ).ext (n / 2) G a AVal.one =
          { D with H := insert (τ ++ [qCol a]) D.H } := by
        simp only [AGroup.ext]
      rw [hext] at hgood ⊢
      set D' : Desc (n / 2) G := { D with H := insert (τ ++ [qCol a]) D.H } with hD'
      have hP' : D'.P = D.P := rfl
      have hH' : D'.H = insert (τ ++ [qCol a]) D.H := rfl
      have hC' : D'.Cout = D.Cout := rfl
      refine ⟨rho_mem_Iphi ρ σ hρ D' ϕ hgood (by rw [hC']; exact hCout) ?_ ?_,
        hQC D' hP' (by rw [hH']; exact Finset.mem_insert_of_mem hτH) ϕ hgood⟩
      · intro s hs hne hdl
        rw [hH'] at hs ⊢
        simp only [Finset.mem_insert] at hs ⊢
        rcases hs with rfl | hs
        · right
          rw [List.dropLast_concat]
          exact hτH
        · right; exact hpre_of_CT _ _ hCT s hs hne hdl
      · intro s hs hne hdl
        rw [hH'] at hs
        simp only [Finset.mem_insert] at hs
        rcases hs with rfl | hs
        · rw [List.dropLast_concat] at hdl
          rw [List.getLast?_concat]
          exact hτ0 hdl
        · exact hroot_of_CT _ _ hCT s hs hne hdl
