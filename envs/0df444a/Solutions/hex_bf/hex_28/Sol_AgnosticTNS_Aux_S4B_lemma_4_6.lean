-- Prove2me | solution 1 for AgnosticTNS.Aux.S4B.lemma_4_6
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:25:41.860569+00:00
-- url     : https://prove2.me/submissions/eb379644-5779-431e-a9c1-5ce4f66fe39b

import Mathlib
import Definitions.hex_97.hex_de.Def_AgnosticTNS_TNSchi
import Definitions.hex_b8.hex_1a.Def_AgnosticTNS_schmidtRank
import Definitions.hex_d9.hex_d9.Def_AgnosticTNS_Run_IsValid
import Definitions.hex_2b.hex_c8.Def_AgnosticTNS_Run_Kupto
import Definitions.hex_1c.hex_19.Def_AgnosticTNS_pP
import Definitions.hex_d8.hex_ca.Def_AgnosticTNS_LambdaP
import Definitions.hex_7e.hex_77.Def_AgnosticTNS_embedOp
import Definitions.hex_0e.hex_35.Def_AgnosticTNS_zeroProj
import Definitions.hex_1a.hex_ba.Def_AgnosticTNS_ptrace
import Definitions.hex_67.hex_19.Def_WildeQIT_partialTrace
import Definitions.hex_1a.hex_2d.Def_AgnosticTNS_rr
open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.LamAux

variable {n : ℕ}

def desc (Ls : LearningSequence n) (k i : Fin Ls.L) : Prop :=
  Relation.ReflTransGen (fun a b : Fin Ls.L => a ∈ Ls.I b) k i

theorem desc_le (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) : k ≤ i := by
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => exact le_trans ih (le_of_lt (Ls.I_lt _ _ hbc))

theorem desc_trans (Ls : LearningSequence n) {a b c : Fin Ls.L} (h1 : desc Ls a b)
    (h2 : desc Ls b c) : desc Ls a c := Relation.ReflTransGen.trans h1 h2

theorem mem_S_aux (Ls : LearningSequence n) : ∀ (m : ℕ) (i : Fin Ls.L), i.val = m →
    ∀ v, v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro i hi v
    rw [Ls.S_eq i, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (h | ⟨c, hc, hv⟩)
      · exact ⟨i, Relation.ReflTransGen.refl, h⟩
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        obtain ⟨k, hk, hkv⟩ := (ih c.val hlt c rfl v).1 hv
        exact ⟨k, Relation.ReflTransGen.tail hk hc, hkv⟩
    · rintro ⟨k, hk, hkv⟩
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hk with h | ⟨c, hkc, hc⟩
      · subst h; exact Or.inl hkv
      · have hlt : c.val < m := hi ▸ Ls.I_lt i c hc
        exact Or.inr ⟨c, hc, (ih c.val hlt c rfl v).2 ⟨k, hkc, hkv⟩⟩

theorem mem_S (Ls : LearningSequence n) (i : Fin Ls.L) (v : Fin n) :
    v ∈ Ls.S i ↔ ∃ k, desc Ls k i ∧ v ∈ Ls.F k := mem_S_aux Ls i.val i rfl v

theorem not_root_of_mem (Ls : LearningSequence n) {k c : Fin Ls.L} (h : k ∈ Ls.I c) :
    k.val ≠ Ls.L - 1 := by
  intro hk
  apply Ls.root_no_parent c
  have : k = ⟨Ls.L - 1, by have := Ls.L_pos; omega⟩ := Fin.ext hk
  rw [← this]; exact h

theorem desc_chain (Ls : LearningSequence n) {k i : Fin Ls.L} (h : desc Ls k i) :
    ∀ j, desc Ls k j → desc Ls i j ∨ desc Ls j i := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => intro j hj; exact Or.inl hj
  | head h' hrest ih =>
    rename_i a c
    intro j hj
    rcases Relation.ReflTransGen.cases_head hj with h | ⟨c', hac', hc'j⟩
    · subst h
      exact Or.inr (Relation.ReflTransGen.head h' hrest)
    · have hu := Ls.parent_unique a (not_root_of_mem Ls h')
      have : c = c' := hu.unique h' hac'
      subst this
      exact ih j hc'j

theorem S_sub_of_desc (Ls : LearningSequence n) {i j : Fin Ls.L} (h : desc Ls i j) :
    Ls.S i ⊆ Ls.S j := by
  intro v hv
  obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hv
  exact (mem_S Ls j v).2 ⟨k, desc_trans Ls hk h, hkv⟩

theorem nested_or_disjoint (Ls : LearningSequence n) (i j : Fin Ls.L) :
    Disjoint (Ls.S i) (Ls.S j) ∨ desc Ls i j ∨ desc Ls j i := by
  by_cases hd : Disjoint (Ls.S i) (Ls.S j)
  · exact Or.inl hd
  · right
    obtain ⟨v, hvi, hvj⟩ := Finset.not_disjoint_iff.1 hd
    obtain ⟨k, hk, hkv⟩ := (mem_S Ls i v).1 hvi
    obtain ⟨k', hk', hkv'⟩ := (mem_S Ls j v).1 hvj
    have hkk : k = k' := by
      by_contra hne
      exact Finset.disjoint_left.1 (Ls.F_disjoint k k' hne) hkv hkv'
    subst hkk
    exact desc_chain Ls hk j hk'

end AgnosticTNS.LamAux

namespace AgnosticTNS.RkAux

open Classical Matrix
noncomputable section
set_option linter.unusedSectionVars false

section split
variable {κ : Type} [Fintype κ] [DecidableEq κ] {X : κ → Type} [∀ e, Fintype (X e)]
  [∀ e, DecidableEq (X e)] (P1 P3 : κ → Prop)

def glue (j1 : (e : {e // P1 e}) → X e.1) (j3 : (e : {e // ¬P1 e ∧ P3 e}) → X e.1)
    (j2 : (e : {e // ¬P1 e ∧ ¬P3 e}) → X e.1) : (e : κ) → X e := fun e =>
  if h1 : P1 e then j1 ⟨e, h1⟩ else if h3 : P3 e then j3 ⟨e, ⟨h1, h3⟩⟩ else j2 ⟨e, ⟨h1, h3⟩⟩

theorem glue_bij : Function.Bijective (fun p : ((e : {e // P1 e}) → X e.1) ×
    (((e : {e // ¬P1 e ∧ P3 e}) → X e.1) × ((e : {e // ¬P1 e ∧ ¬P3 e}) → X e.1)) =>
      glue P1 P3 p.1 p.2.1 p.2.2) := by
  rw [Function.bijective_iff_has_inverse]
  refine ⟨fun j => (fun e => j e.1, fun e => j e.1, fun e => j e.1), ?_, ?_⟩
  · rintro ⟨j1, j3, j2⟩
    simp only [glue]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> funext ⟨e, he⟩ <;> simp_all
  · intro j; funext e; simp only [glue]
    split_ifs <;> rfl

theorem sum_split (z : ∀ e, X e) (g h : ((e : κ) → X e) → ℂ)
    (hg : ∀ j j', (∀ e, ¬P3 e → j e = j' e) → g j = g j')
    (hh : ∀ j j', (∀ e, ¬P1 e → j e = j' e) → h j = h j') :
    ∑ j, g j * h j = ∑ t : (e : {e // ¬P1 e ∧ ¬P3 e}) → X e.1,
      (∑ j1 : (e : {e // P1 e}) → X e.1, g (glue P1 P3 j1 (fun e => z e.1) t)) *
      (∑ j3 : (e : {e // ¬P1 e ∧ P3 e}) → X e.1, h (glue P1 P3 (fun e => z e.1) j3 t)) := by
  rw [← (glue_bij (X := X) P1 P3).sum_comp (fun j : ((e : κ) → X e) => g j * h j)]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type]
  have e1 : ∀ j1 j3 j2, g (glue P1 P3 j1 j3 j2) = g (glue P1 P3 j1 (fun e => z e.1) j2) := by
    intro j1 j3 j2; apply hg; intro e he; simp [glue, he]
  have e2 : ∀ j1 j3 j2, h (glue P1 P3 j1 j3 j2) = h (glue P1 P3 (fun e => z e.1) j3 j2) := by
    intro j1 j3 j2; apply hh; intro e he; simp [glue, he]
  simp only [e1, e2]
  simp only [Finset.sum_mul_sum]
  rw [Finset.sum_congr rfl (fun j1 _ => Finset.sum_comm), Finset.sum_comm]
end split

variable {n d : ℕ}

def SRle (S : Finset (Fin n)) (r : ℕ) (ψ : (Fin n → Fin d) → ℂ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι), Fintype.card ι ≤ r ∧ ∃ (a b : ι → (Fin n → Fin d) → ℂ),
    (∀ t x y, (∀ v ∈ S, x v = y v) → a t x = a t y) ∧
    (∀ t x y, (∀ v, v ∉ S → x v = y v) → b t x = b t y) ∧
    ∀ x, ψ x = ∑ t, a t x * b t x

theorem cut_card_eq (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    Fintype.card {e : G.edgeSet // ¬(∀ u ∈ (e : Sym2 (Fin n)), u ∈ S) ∧
      ¬(∀ u ∈ (e : Sym2 (Fin n)), u ∉ S)} = (cut G S).card := by
  rw [Fintype.card_subtype]
  unfold cut
  congr 1
  apply Finset.filter_congr
  rintro ⟨e, he⟩ _
  induction e using Sym2.ind with
  | _ a b =>
    simp only [Sym2.mem_iff, forall_eq_or_imp, forall_eq, Sym2.eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases ha : a ∈ S
      · have hb : b ∉ S := fun hb => h1 ⟨ha, hb⟩
        exact ⟨a, ha, b, hb, Or.inl ⟨rfl, rfl⟩⟩
      · have hb : b ∈ S := by by_contra hb; exact h2 ⟨ha, hb⟩
        exact ⟨b, hb, a, ha, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨u, hu, v, hv, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩
      · exact ⟨fun h => hv h.2, fun h => h.1 hu⟩
      · exact ⟨fun h => hv h.1, fun h => h.2 hu⟩

theorem srle_tns (G : SimpleGraph (Fin n)) (χ : ℕ) (S : Finset (Fin n))
    (φ : (Fin n → Fin d) → ℂ) (hφ : φ ∈ TNSchi d G χ) : SRle S (χ ^ (cut G S).card) φ := by
  simp only [TNSchi, Set.mem_iUnion] at hφ
  obtain ⟨w, hw, ⟨f, rfl⟩, -⟩ := hφ
  let P1 : G.edgeSet → Prop := fun e => ∀ u ∈ (e : Sym2 (Fin n)), u ∈ S
  let P3 : G.edgeSet → Prop := fun e => ∀ u ∈ (e : Sym2 (Fin n)), u ∉ S
  let z : ∀ e : G.edgeSet, Fin (w e) := fun e => ⟨0, (hw e).1⟩
  let g : (Fin n → Fin d) → ((e : G.edgeSet) → Fin (w e)) → ℂ := fun x j =>
    ∏ v ∈ Finset.univ.filter (· ∈ S), f v (x v) (fun e => j ⟨e.1, G.incidenceSet_subset v e.2⟩)
  let h : (Fin n → Fin d) → ((e : G.edgeSet) → Fin (w e)) → ℂ := fun x j =>
    ∏ v ∈ Finset.univ.filter (· ∉ S), f v (x v) (fun e => j ⟨e.1, G.incidenceSet_subset v e.2⟩)
  refine ⟨(e : {e // ¬P1 e ∧ ¬P3 e}) → Fin (w e.1), inferInstance, ?_,
    fun t x => ∑ j1 : (e : {e // P1 e}) → Fin (w e.1), g x (glue P1 P3 j1 (fun e => z e.1) t),
    fun t x => ∑ j3 : (e : {e // ¬P1 e ∧ P3 e}) → Fin (w e.1), h x (glue P1 P3 (fun e => z e.1) j3 t),
    ?_, ?_, ?_⟩
  · rw [Fintype.card_pi]
    simp only [Fintype.card_fin]
    rw [← cut_card_eq G S]
    calc ∏ e : {e // ¬P1 e ∧ ¬P3 e}, w e.1 ≤ ∏ _e : {e // ¬P1 e ∧ ¬P3 e}, χ :=
          Finset.prod_le_prod' fun e _ => (hw e.1).2
      _ = _ := by rw [Finset.prod_const, Finset.card_univ]
  · intro t x y hxy
    refine Finset.sum_congr rfl fun j1 _ => Finset.prod_congr rfl fun v hv => ?_
    rw [hxy v (Finset.mem_filter.1 hv).2]
  · intro t x y hxy
    refine Finset.sum_congr rfl fun j3 _ => Finset.prod_congr rfl fun v hv => ?_
    rw [hxy v (Finset.mem_filter.1 hv).2]
  · intro x
    have key := sum_split P1 P3 z (g x) (h x) ?_ ?_
    · beta_reduce
      refine Eq.trans ?_ (key.trans ?_)
      · unfold tnState
        refine Finset.sum_congr rfl fun j _ => ?_
        exact (Finset.prod_filter_mul_prod_filter_not Finset.univ (· ∈ S) _).symm
      · congr 1
        · exact (by ext; simp)
        · funext t; congr 1 <;> exact Finset.sum_congr (by ext; simp) (fun _ _ => rfl)
    · intro j j' hjj
      refine Finset.prod_congr rfl fun v hv => ?_
      congr 1; funext e; apply hjj
      intro h3; exact h3 v ((G.incidenceSet_subset v e.2) |> fun _ => e.2.2) (Finset.mem_filter.1 hv).2
    · intro j j' hjj
      refine Finset.prod_congr rfl fun v hv => ?_
      congr 1; funext e; apply hjj
      intro h1; exact (Finset.mem_filter.1 hv).2 (h1 v e.2.2)

theorem srle_compl {S : Finset (Fin n)} {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) :
    SRle Sᶜ r ψ := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  refine ⟨ι, inferInstance, hc, b, a, fun t x y hxy => hb t x y fun v hv => hxy v
    (Finset.mem_compl.2 hv), fun t x y hxy => ha t x y fun v hv => hxy v
    (by simpa using hv), fun x => by rw [hψ x]; simp only [mul_comm]⟩

theorem srle_compl_iff {S : Finset (Fin n)} {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} :
    SRle Sᶜ r ψ ↔ SRle S r ψ :=
  ⟨fun h => by simpa using srle_compl h, srle_compl⟩

theorem srle_embed_sub {S A : Finset (Fin n)} (hAS : A ⊆ S) (U : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) : SRle S r (embedOp A U *ᵥ ψ) := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  refine ⟨ι, inferInstance, hc,
    fun t x => ∑ y, (if ∀ i, i ∉ A → x i = y i then U (fun c => x c.1) (fun c => y c.1) * a t y
      else 0), b, ?_, hb, ?_⟩
  · intro t x x' hxx'
    beta_reduce
    let e : (Fin n → Fin d) ≃ (Fin n → Fin d) :=
      Equiv.piCongrRight fun v => if v ∈ S then Equiv.refl _ else Equiv.swap (x v) (x' v)
    have he : ∀ y v, e y v = if v ∈ S then y v else Equiv.swap (x v) (x' v) (y v) := by
      intro y v; simp only [e, Equiv.piCongrRight_apply, Pi.map_apply]; split_ifs <;> rfl
    conv_rhs => rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun y _ => ?_
    have hcond : (∀ i, i ∉ A → x i = y i) ↔ (∀ i, i ∉ A → x' i = e y i) := by
      refine forall_congr' fun i => imp_congr_right fun hi => ?_
      rw [he]
      split_ifs with hiS
      · rw [hxx' i hiS]
      · constructor
        · intro hxy; rw [← hxy, Equiv.swap_apply_left]
        · intro hxy
          have := congrArg (Equiv.swap (x i) (x' i)) hxy
          rw [Equiv.swap_apply_right, Equiv.swap_apply_self] at this
          exact this
    have hUx : (fun c : ↥A => x' c.1) = fun c => x c.1 := by
      funext c; exact (hxx' c.1 (hAS c.2)).symm
    have hUy : (fun c : ↥A => e y c.1) = fun c => y c.1 := by
      funext c; rw [he]; simp [hAS c.2]
    have hay : a t (e y) = a t y := ha t _ _ fun v hv => by rw [he]; simp [hv]
    by_cases hc1 : ∀ i, i ∉ A → x i = y i
    · rw [if_pos hc1, if_pos (hcond.1 hc1), hUx, hUy, hay]
    · rw [if_neg hc1, if_neg (fun h' => hc1 (hcond.2 h'))]
  · intro x
    beta_reduce
    simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply, hψ, Finset.mul_sum,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun y _ => ?_
    split_ifs with hxy
    · have : b t y = b t x := hb t y x fun v hv => (hxy v fun hvA => hv (hAS hvA)).symm
      rw [this]; ring
    · simp

theorem srle_embed_disj {S A : Finset (Fin n)} (hAS : Disjoint A S)
    (U : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) : SRle S r (embedOp A U *ᵥ ψ) := by
  rw [← srle_compl_iff] at h ⊢
  exact srle_embed_sub (fun v hv => Finset.mem_compl.2 (Finset.disjoint_left.1 hAS hv)) U h

theorem srle_zero_sub {S Q : Finset (Fin n)} (hQS : Q ⊆ S)
    {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) :
    SRle S r (zeroProj (d := d) Q *ᵥ ψ) := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  refine ⟨ι, inferInstance, hc,
    fun t x => (if ∀ q ∈ Q, (x q : ℕ) = 0 then 1 else 0) * a t x, b, ?_, hb, ?_⟩
  · intro t x y hxy
    have : (∀ q ∈ Q, (x q : ℕ) = 0) ↔ (∀ q ∈ Q, (y q : ℕ) = 0) :=
      forall₂_congr fun q hq => by rw [hxy q (hQS hq)]
    simp only [this, ha t x y hxy]
  · intro x
    rw [zeroProj, Matrix.mulVec_diagonal, hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => by ring

theorem srle_zero_disj {S Q : Finset (Fin n)} (hQS : Disjoint Q S)
    {r : ℕ} {ψ : (Fin n → Fin d) → ℂ} (h : SRle S r ψ) :
    SRle S r (zeroProj (d := d) Q *ᵥ ψ) := by
  rw [← srle_compl_iff] at h ⊢
  exact srle_zero_sub (fun v hv => Finset.mem_compl.2 (Finset.disjoint_left.1 hQS hv)) h

theorem srle_restrict (hd : 0 < d) {S M : Finset (Fin n)} {r : ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (hMS : M ⊆ S) (h : SRle S r ψ)
    (hz : ∀ x, ψ x ≠ 0 → ∀ v ∈ S, v ∉ M → (x v : ℕ) = 0) : SRle M r ψ := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  let z0 : Fin d := ⟨0, hd⟩
  let reset : (Fin n → Fin d) → (Fin n → Fin d) := fun x v => if v ∈ S ∧ v ∉ M then z0 else x v
  refine ⟨ι, inferInstance, hc, fun t x => a t (reset x),
    fun t x => (if ∀ v ∈ S, v ∉ M → (x v : ℕ) = 0 then 1 else 0) * b t x, ?_, ?_, ?_⟩
  · intro t x y hxy
    apply ha; intro v hv
    simp only [reset]
    split_ifs with h1
    · rfl
    · push Not at h1; exact hxy v (h1 hv)
  · intro t x y hxy
    beta_reduce
    have e1 : (∀ v ∈ S, v ∉ M → (x v : ℕ) = 0) ↔ (∀ v ∈ S, v ∉ M → (y v : ℕ) = 0) :=
      forall₂_congr fun v _ => imp_congr_right fun hvM => by rw [hxy v hvM]
    rw [hb t x y fun v hv => hxy v fun hvM => hv (hMS hvM)]
    simp only [e1]
  · intro x
    beta_reduce
    by_cases hcx : ∀ v ∈ S, v ∉ M → (x v : ℕ) = 0
    · have hr : reset x = x := by
        funext v; simp only [reset]
        split_ifs with h1
        · exact Fin.ext (hcx v h1.1 h1.2).symm
        · rfl
      simp only [hr, hψ]; rw [if_pos hcx]; simp only [one_mul]
    · have : ψ x = 0 := by
        by_contra hne; exact hcx (hz x hne)
      simp only [hcx, if_false, zero_mul, mul_zero, Finset.sum_const_zero, this]

theorem schmidtRank_le (hd : 0 < d) {M : Finset (Fin n)} {r : ℕ} {ψ : (Fin n → Fin d) → ℂ}
    (h : SRle M r ψ) : schmidtRank M ψ ≤ r := by
  obtain ⟨ι, _, hc, a, b, ha, hb, hψ⟩ := h
  let z0 : Fin d := ⟨0, hd⟩
  let gl : (↥M → Fin d) → ({i // i ∉ M} → Fin d) → (Fin n → Fin d) :=
    fun p q i => if h : i ∈ M then p ⟨i, h⟩ else q ⟨i, h⟩
  have hmat : (Matrix.of fun (p : ↥M → Fin d) (q : {i // i ∉ M} → Fin d) => ψ (gl p q)) =
      (Matrix.of fun p (t : ι) => a t (gl p fun _ => z0)) *
        (Matrix.of fun (t : ι) q => b t (gl (fun _ => z0) q)) := by
    ext p q
    simp only [Matrix.of_apply, Matrix.mul_apply, hψ]
    refine Finset.sum_congr rfl fun t _ => ?_
    congr 1
    · apply ha; intro v hv; simp [gl, hv]
    · apply hb; intro v hv; simp [gl, hv]
  unfold schmidtRank
  change (Matrix.of fun (p : ↥M → Fin d) (q : {i // i ∉ M} → Fin d) => ψ (gl p q)).rank ≤ r
  rw [hmat]
  exact le_trans (Matrix.rank_mul_le_left _ _) (le_trans (Matrix.rank_le_card_width _) hc)

theorem filter_succ (L t : ℕ) (C : Fin L → Prop) [DecidablePred C] :
    (List.finRange L).filter (fun j => decide (j.val < t + 1 ∧ C j)) =
      (List.finRange L).filter (fun j => decide (j.val < t ∧ C j)) ++
        (if h : t < L then (if C ⟨t, h⟩ then [⟨t, h⟩] else []) else []) := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact (List.pairwise_lt_finRange L).filter _
  · rw [List.pairwise_append]
    refine ⟨(List.pairwise_lt_finRange L).filter _, ?_, ?_⟩
    · split_ifs <;> simp
    · intro a ha b hb
      simp only [List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq] at ha
      split_ifs at hb with h1 h2 <;> simp at hb
      subst hb; exact Fin.lt_def.2 ha.1
  · intro a
    simp only [List.mem_append, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · right
        have ht : t < L := h ▸ a.2
        rw [dif_pos ht]
        have : a = ⟨t, ht⟩ := Fin.ext h
        subst this
        simp [h2]
    · rintro (⟨h1, h2⟩ | h)
      · exact ⟨by omega, h2⟩
      · split_ifs at h with h1 h2 <;> simp at h
        subst h; exact ⟨by simp, h2⟩

open AgnosticTNS.LamAux

variable (Ls : LearningSequence n)

theorem kupto_succ (run : Run d n Ls) (p : Fin Ls.L → ℕ) (t : ℕ) :
    run.Kupto p (t + 1) = if h : t < Ls.L then
      (if p ⟨t, h⟩ < (Mset Ls run.R ⟨t, h⟩).card then
        zeroProj (Mset Ls run.R ⟨t, h⟩ \ run.R ⟨t, h⟩) *
          embedOp (Mset Ls run.R ⟨t, h⟩) (run.U ⟨t, h⟩) * run.Kupto p t
       else run.Kupto p t) else run.Kupto p t := by
  unfold Run.Kupto
  rw [filter_succ Ls.L t (fun j => p j < (Mset Ls run.R j).card), List.foldl_append]
  split_ifs <;> simp

theorem kupto_zero (run : Run d n Ls) (p : Fin Ls.L → ℕ) : run.Kupto p 0 = 1 := by
  unfold Run.Kupto; simp

theorem M_sub_S (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) :
    ∀ m (j : Fin Ls.L), j.val = m → Mset Ls R j ⊆ Ls.S j := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro j hj
    unfold Mset
    rw [Ls.S_eq j]
    apply Finset.union_subset_union subset_rfl
    intro v hv
    simp only [Finset.mem_biUnion] at hv ⊢
    obtain ⟨c, hc, hv⟩ := hv
    exact ⟨c, hc, ih c.val (hj ▸ Ls.I_lt j c hc) c rfl (hR c hv)⟩

theorem S_diff_M (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) (j : Fin Ls.L)
    (v : Fin n) (hv : v ∈ Ls.S j) (hvM : v ∉ Mset Ls R j) :
    ∃ c ∈ Ls.I j, v ∈ Ls.S c ∧ v ∉ R c := by
  rw [Ls.S_eq j, Finset.mem_union, Finset.mem_biUnion] at hv
  unfold Mset at hvM
  rw [Finset.mem_union, Finset.mem_biUnion] at hvM
  push Not at hvM
  rcases hv with h | ⟨c, hc, hvc⟩
  · exact absurd h hvM.1
  · exact ⟨c, hc, hvc, hvM.2 c hc⟩

theorem keyM (R : Fin Ls.L → Finset (Fin n)) (hR : ∀ j, R j ⊆ Mset Ls R j) :
    ∀ m (k : Fin Ls.L), k.val = m → ∀ c, desc Ls c k → c ≠ k →
      Disjoint (Mset Ls R k) (Ls.S c \ R c) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro k hk c hck hne
    obtain ⟨c'', hcc'', hc''k⟩ : ∃ c'', desc Ls c c'' ∧ c'' ∈ Ls.I k := by
      rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hck with h | h
      · exact absurd h.symm hne
      · exact h
    have hSc : Ls.S c ⊆ Ls.S c'' := S_sub_of_desc Ls hcc''
    rw [Finset.disjoint_left]
    intro v hvM hvS
    rw [Finset.mem_sdiff] at hvS
    unfold Mset at hvM
    rw [Finset.mem_union, Finset.mem_biUnion] at hvM
    rcases hvM with hF | ⟨c', hc', hvR⟩
    · exact Finset.disjoint_left.1 (Ls.F_disjoint_S k c'' hc''k) hF (hSc hvS.1)
    · by_cases hcc : c' = c''
      · subst hcc
        by_cases hcc2 : c = c'
        · subst hcc2; exact hvS.2 hvR
        · have := ih c'.val (hk ▸ Ls.I_lt k c' hc') c' rfl c hcc'' hcc2
          exact Finset.disjoint_left.1 this (hR c' hvR) (Finset.mem_sdiff.2 hvS)
      · have hRS : R c' ⊆ Ls.S c' := (hR c').trans (M_sub_S Ls R hR c'.val c' rfl)
        exact Finset.disjoint_left.1 (Ls.S_disjoint k c' hc' c'' hc''k hcc) (hRS hvR) (hSc hvS.1)

def ZeroAt (ψ : (Fin n → Fin d) → ℂ) (v : Fin n) : Prop := ∀ x, ψ x ≠ 0 → (x v : ℕ) = 0

theorem zeroAt_embed {A : Finset (Fin n)} (U : Matrix (↥A → Fin d) (↥A → Fin d) ℂ)
    {ψ : (Fin n → Fin d) → ℂ} {v : Fin n} (hv : v ∉ A) (h : ZeroAt ψ v) :
    ZeroAt (embedOp A U *ᵥ ψ) v := by
  intro x hx
  by_contra hne
  apply hx
  simp only [Matrix.mulVec, dotProduct, embedOp, Matrix.of_apply]
  refine Finset.sum_eq_zero fun y _ => ?_
  split_ifs with hxy
  · have : ψ y = 0 := by
      by_contra hy; exact hne (by rw [hxy v hv]; exact h y hy)
    rw [this, mul_zero]
  · simp

theorem zeroAt_zproj (Q : Finset (Fin n)) {ψ : (Fin n → Fin d) → ℂ} {v : Fin n}
    (h : ZeroAt ψ v) : ZeroAt (zeroProj (d := d) Q *ᵥ ψ) v := by
  intro x hx
  rw [zeroProj, Matrix.mulVec_diagonal] at hx
  exact h x (right_ne_zero_of_mul hx)

theorem zeroAt_zproj_mem (Q : Finset (Fin n)) (ψ : (Fin n → Fin d) → ℂ) {v : Fin n}
    (hv : v ∈ Q) : ZeroAt (zeroProj (d := d) Q *ᵥ ψ) v := by
  intro x hx
  rw [zeroProj, Matrix.mulVec_diagonal] at hx
  by_contra hne
  apply hx
  rw [if_neg (fun h => hne (h v hv)), zero_mul]

def ZInv (R : Fin Ls.L → Finset (Fin n)) (ψ : (Fin n → Fin d) → ℂ) (t : ℕ) : Prop :=
  ∀ c : Fin Ls.L, c.val < t → ∀ v ∈ Ls.S c, v ∉ R c → ZeroAt ψ v

theorem rank_gen (hd : 0 < d) (G : SimpleGraph (Fin n)) (χ : ℕ) (φ : (Fin n → Fin d) → ℂ)
    (hφ : φ ∈ TNSchi d G χ) (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hrun : run.IsValid p Λ)
    (i : Fin Ls.L) :
    schmidtRank (Mset Ls run.R i) (run.Kupto p i.val *ᵥ φ) ≤ χ ^ (cut G (Ls.S i)).card := by
  have hR : ∀ j, run.R j ⊆ Mset Ls run.R j := by
    intro j
    by_cases h : (Mset Ls run.R j).card ≤ p j
    · exact le_of_eq (hrun.1 j h)
    · exact (hrun.2.1 j (not_le.1 h)).1
  have hMS : ∀ j, Mset Ls run.R j ⊆ Ls.S j := fun j => M_sub_S Ls run.R hR j.val j rfl
  set r := χ ^ (cut G (Ls.S i)).card
  have main : ∀ t, t ≤ i.val → SRle (Ls.S i) r (run.Kupto p t *ᵥ φ) ∧
      ZInv Ls run.R (run.Kupto p t *ᵥ φ) t := by
    intro t
    induction t with
    | zero =>
      intro _
      rw [kupto_zero, Matrix.one_mulVec]
      exact ⟨srle_tns G χ (Ls.S i) φ hφ, fun c hc => absurd hc (Nat.not_lt_zero _)⟩
    | succ t ih =>
      intro ht
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      have htL : t < Ls.L := lt_of_lt_of_le (by omega) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt i.2))
      set k : Fin Ls.L := ⟨t, htL⟩ with hk
      have hki : k < i := Fin.lt_def.2 (by simp [hk]; omega)
      rw [kupto_succ, dif_pos htL]
      split_ifs with hcomp
      · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        refine ⟨?_, ?_⟩
        · rcases nested_or_disjoint Ls k i with hdis | hdesc | hdesc
          · apply srle_zero_disj
            · exact Finset.disjoint_of_subset_left (Finset.sdiff_subset.trans (hMS k)) hdis
            · exact srle_embed_disj (Finset.disjoint_of_subset_left (hMS k) hdis) _ ih1
          · have hsub := (hMS k).trans (S_sub_of_desc Ls hdesc)
            exact srle_zero_sub (Finset.sdiff_subset.trans hsub) (srle_embed_sub hsub _ ih1)
          · exact absurd (desc_le Ls hdesc) (not_le.2 hki)
        · intro c hc v hvS hvR
          rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
          · have hvM : v ∉ Mset Ls run.R k := by
              intro hvM
              have hck : c < k := Fin.lt_def.2 (by simp [hk]; exact hc)
              rcases nested_or_disjoint Ls c k with hdis | hdesc | hdesc
              · exact Finset.disjoint_left.1 hdis hvS (hMS k hvM)
              · exact Finset.disjoint_left.1 (keyM Ls run.R hR k.val k rfl c hdesc (ne_of_lt hck))
                  hvM (Finset.mem_sdiff.2 ⟨hvS, hvR⟩)
              · exact absurd (desc_le Ls hdesc) (not_le.2 hck)
            exact zeroAt_zproj _ (zeroAt_embed _ hvM (ih2 c hc v hvS hvR))
          · have hck : c = k := Fin.ext hc
            rw [hck] at hvS hvR
            by_cases hvM : v ∈ Mset Ls run.R k
            · exact zeroAt_zproj_mem _ _ (Finset.mem_sdiff.2 ⟨hvM, hvR⟩)
            · obtain ⟨c', hc', hvS', hvR'⟩ := S_diff_M Ls run.R hR k v hvS hvM
              have : c'.val < t := Ls.I_lt k c' hc'
              exact zeroAt_zproj _ (zeroAt_embed _ hvM (ih2 c' this v hvS' hvR'))
      · refine ⟨ih1, ?_⟩
        intro c hc v hvS hvR
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | hc
        · exact ih2 c hc v hvS hvR
        · have hck : c = k := Fin.ext hc
          rw [hck] at hvS hvR
          have hRM : run.R k = Mset Ls run.R k := hrun.1 k (not_lt.1 hcomp)
          have hvM : v ∉ Mset Ls run.R k := hRM ▸ hvR
          obtain ⟨c', hc', hvS', hvR'⟩ := S_diff_M Ls run.R hR k v hvS hvM
          have : c'.val < t := Ls.I_lt k c' hc'
          exact ih2 c' this v hvS' hvR'
  obtain ⟨h1, h2⟩ := main i.val le_rfl
  apply schmidtRank_le hd
  apply srle_restrict hd (hMS i) h1
  intro x hx v hvS hvM
  obtain ⟨c, hc, hvS', hvR'⟩ := S_diff_M Ls run.R hR i v hvS hvM
  exact h2 c (Ls.I_lt i c hc) v hvS' hvR' x hx

end
end AgnosticTNS.RkAux

open Matrix
open scoped ComplexOrder Kronecker

namespace AgnosticTNS.P35

set_option linter.unusedSectionVars false
variable {n d : ℕ}

abbrev ex (d : ℕ) (A : Finset (Fin n)) :
    (Fin n → Fin d) ≃ (↥A → Fin d) × ({i // i ∉ A} → Fin d) :=
  Equiv.piEquivPiSubtypeProd (fun i => i ∈ A) (fun _ => Fin d)

lemma ex_symm_mem (A : Finset (Fin n)) (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) (i : Fin n)
    (h : i ∈ A) : (ex d A).symm (a, b) i = a ⟨i, h⟩ := by
  simp [ex, Equiv.piEquivPiSubtypeProd, h]

lemma ex_symm_nmem (A : Finset (Fin n)) (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) (i : Fin n)
    (h : i ∉ A) : (ex d A).symm (a, b) i = b ⟨i, h⟩ := by
  simp [ex, Equiv.piEquivPiSubtypeProd, h]

lemma embed_sub (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    (embedOp A X).submatrix (ex d A).symm (ex d A).symm = X ⊗ₖ (1 : Matrix _ _ ℂ) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [submatrix_apply, embedOp, of_apply, kronecker_apply, one_apply]
  have h1 : (fun x : ↥A => (ex d A).symm (a, b) x.1) = a := by
    funext x; exact ex_symm_mem A a b x.1 x.2
  have h2 : (fun x : ↥A => (ex d A).symm (a', b') x.1) = a' := by
    funext x; exact ex_symm_mem A a' b' x.1 x.2
  rw [h1, h2]
  by_cases hb : b = b'
  · subst hb
    rw [if_pos (fun i hi => by rw [ex_symm_nmem A a b i hi, ex_symm_nmem A a' b i hi]), if_pos rfl,
      mul_one]
  · rw [if_neg hb, mul_zero, if_neg]
    intro h; apply hb; funext j
    have := h j.1 j.2
    rwa [ex_symm_nmem A a b j.1 j.2, ex_symm_nmem A a' b' j.1 j.2] at this

lemma embed_eq (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A X = (X ⊗ₖ (1 : Matrix _ _ ℂ)).submatrix (ex d A) (ex d A) := by
  rw [← embed_sub, submatrix_submatrix]; simp

lemma embed_mul (A : Finset (Fin n)) (X Y : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A (X * Y) = embedOp A X * embedOp A Y := by
  rw [embed_eq, embed_eq, embed_eq, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]

lemma embed_one (A : Finset (Fin n)) :
    embedOp A (1 : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) = 1 := by
  rw [embed_eq, one_kronecker_one]; simp

lemma embed_conjTranspose (A : Finset (Fin n)) (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    (embedOp A X)ᴴ = embedOp A Xᴴ := by
  rw [embed_eq, embed_eq, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]

lemma zeroProj_herm (Q : Finset (Fin n)) : (zeroProj (d := d) Q)ᴴ = zeroProj Q := by
  unfold zeroProj; rw [diagonal_conjTranspose]; congr 1; funext x
  by_cases h : ∀ q ∈ Q, (x q : ℕ) = 0 <;> simp [h]

lemma zeroProj_mul (Q Q' : Finset (Fin n)) :
    zeroProj (d := d) Q * zeroProj Q' = zeroProj (Q ∪ Q') := by
  unfold zeroProj; rw [diagonal_mul_diagonal]; congr 1; funext x
  by_cases h1 : ∀ q ∈ Q, (x q : ℕ) = 0 <;> by_cases h2 : ∀ q ∈ Q', (x q : ℕ) = 0
  · rw [if_pos h1, if_pos h2, if_pos, mul_one]
    intro q hq; rcases Finset.mem_union.1 hq with h | h; exacts [h1 q h, h2 q h]
  · rw [if_neg h2, mul_zero, if_neg]; intro h; exact h2 fun q hq => h q (Finset.mem_union_right _ hq)
  · rw [if_neg h1, zero_mul, if_neg]; intro h; exact h1 fun q hq => h q (Finset.mem_union_left _ hq)
  · rw [if_neg h1, zero_mul, if_neg]; intro h; exact h1 fun q hq => h q (Finset.mem_union_left _ hq)

lemma zeroProj_idem (Q : Finset (Fin n)) : zeroProj (d := d) Q * zeroProj Q = zeroProj Q := by
  rw [zeroProj_mul, Finset.union_self]

lemma embed_comm_zero (A Q : Finset (Fin n)) (hAQ : Disjoint A Q)
    (X : Matrix (↥A → Fin d) (↥A → Fin d) ℂ) :
    embedOp A X * zeroProj Q = zeroProj Q * embedOp A X := by
  unfold zeroProj
  ext x y
  rw [mul_diagonal, diagonal_mul]
  simp only [embedOp, of_apply]
  by_cases h : ∀ i, i ∉ A → x i = y i
  · rw [if_pos h]
    have : (∀ q ∈ Q, (y q : ℕ) = 0) ↔ (∀ q ∈ Q, (x q : ℕ) = 0) := by
      constructor <;> intro hq q hqQ
      · rw [h q (Finset.disjoint_right.1 hAQ hqQ)]; exact hq q hqQ
      · rw [← h q (Finset.disjoint_right.1 hAQ hqQ)]; exact hq q hqQ
    by_cases hx : ∀ q ∈ Q, (x q : ℕ) = 0
    · rw [if_pos (this.2 hx), if_pos hx]; ring
    · rw [if_neg (fun hy => hx (this.1 hy)), if_neg hx]; ring
  · rw [if_neg h]; ring

lemma embed_zero_eq (M R : Finset (Fin n)) :
    embedOp M (Matrix.diagonal fun y : ↥M → Fin d =>
      if ∀ q : ↥M, q.1 ∉ R → (y q : ℕ) = 0 then (1 : ℂ) else 0) = zeroProj (M \ R) := by
  ext x y
  simp only [embedOp, zeroProj, of_apply, diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rw [if_pos (fun _ _ => rfl), if_pos rfl, if_pos rfl]
    congr 1
    apply propext; constructor
    · intro h q hq; exact h ⟨q, (Finset.mem_sdiff.1 hq).1⟩ (Finset.mem_sdiff.1 hq).2
    · intro h q hq; exact h q.1 (Finset.mem_sdiff.2 ⟨q.2, hq⟩)
  · rw [if_neg hxy]
    by_cases h : ∀ i, i ∉ M → x i = y i
    · rw [if_pos h, if_neg]
      intro he; apply hxy; funext i
      by_cases hi : i ∈ M
      · exact congrFun he ⟨i, hi⟩
      · exact h i hi
    · rw [if_neg h]

lemma ptrace_eq (A : Finset (Fin n)) (X : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) :
    ptrace A X = WildeQIT.partialTraceRight (X.submatrix (ex d A).symm (ex d A).symm) := by
  ext a b
  simp only [ptrace, of_apply, WildeQIT.partialTraceRight, submatrix_apply]
  have key : ∀ x y : Fin n → Fin d,
      ((∀ i : ↥A, x i = a i) ∧ (∀ i : ↥A, y i = b i) ∧ (∀ i, i ∉ A → x i = y i)) ↔
      ((ex d A x).1 = a ∧ (ex d A y).1 = b ∧ (ex d A x).2 = (ex d A y).2) := by
    intro x y
    simp only [ex, Equiv.piEquivPiSubtypeProd, Equiv.coe_fn_mk, funext_iff, Subtype.forall]
  simp_rw [key]
  rw [← (ex d A).symm.sum_comp]
  simp_rw [← (ex d A).symm.sum_comp, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_eq_single b]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro k' _ hk'; rw [if_neg]; tauto
      · simp
    · intro b' _ hb'; apply Finset.sum_eq_zero; intro k' _; rw [if_neg]; tauto
    · simp
  · intro a' _ ha'; apply Finset.sum_eq_zero; intro k _; apply Finset.sum_eq_zero; intro b' _
    apply Finset.sum_eq_zero; intro k' _; rw [if_neg]; tauto
  · simp

end AgnosticTNS.P35

open Matrix
open scoped ComplexOrder

namespace AgnosticTNS.S4BA
variable {n d : ℕ}

lemma conj_vmv {ι : Type} [Fintype ι] (K : Matrix ι ι ℂ) (ψ : ι → ℂ) :
    K * vecMulVec ψ (star ψ) * Kᴴ = vecMulVec (K *ᵥ ψ) (star (K *ᵥ ψ)) := by
  ext x y
  simp only [mul_apply, vecMulVec_apply, mulVec, dotProduct, conjTranspose_apply, Pi.star_apply,
    star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  skip
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  ring

lemma ptrace_vmv (A : Finset (Fin n)) (w : (Fin n → Fin d) → ℂ) :
    ptrace A (vecMulVec w (star w)) =
      (Matrix.of fun (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) =>
        w (fun i => if h : i ∈ A then a ⟨i, h⟩ else b ⟨i, h⟩)) *
      (Matrix.of fun (a : ↥A → Fin d) (b : {i // i ∉ A} → Fin d) =>
        w (fun i => if h : i ∈ A then a ⟨i, h⟩ else b ⟨i, h⟩))ᴴ := by
  rw [AgnosticTNS.P35.ptrace_eq]
  ext a b
  simp only [WildeQIT.partialTraceRight, of_apply, submatrix_apply, vecMulVec_apply, mul_apply,
    conjTranspose_apply, Pi.star_apply]
  rfl

theorem rank_bound (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ) (Ls : LearningSequence n)
    (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ) (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ)
    (hrun : run.IsValid p Λ) (i : Fin Ls.L) :
    (ptrace (Mset Ls run.R i)
      (run.Kupto p i.val * vecMulVec ψ (star ψ) * (run.Kupto p i.val)ᴴ)).rank ≤ rr G χ Ls i := by
  rw [conj_vmv, ptrace_vmv, rank_self_mul_conjTranspose]
  exact AgnosticTNS.RkAux.rank_gen Ls (by omega) G χ ψ hψ run p Λ hrun i

end AgnosticTNS.S4BA

open AgnosticTNS in
theorem solution {n d : ℕ} (hd : 2 ≤ d) (G : SimpleGraph (Fin n)) (χ : ℕ)
    (Ls : LearningSequence n) (ψ : (Fin n → Fin d) → ℂ) (hψ : ψ ∈ TNSchi d G χ)
    (run : Run d n Ls) (p Λ : Fin Ls.L → ℕ) (hrun : run.IsValid p Λ) (i : Fin Ls.L) :
    (ptrace (Mset Ls run.R i)
      (run.Kupto p i.val * vecMulVec ψ (star ψ) * (run.Kupto p i.val)ᴴ)).rank ≤ rr G χ Ls i :=
  AgnosticTNS.S4BA.rank_bound hd G χ Ls ψ hψ run p Λ hrun i
