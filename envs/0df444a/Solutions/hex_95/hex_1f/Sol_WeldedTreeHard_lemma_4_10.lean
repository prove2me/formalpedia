-- Prove2me | solution 1 for WeldedTreeHard.lemma_4_10
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:14:12.758236+00:00
-- url     : https://prove2.me/submissions/e11c4499-4f48-4273-b3ae-6c1891cef625

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WTH410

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

/-! ### Operators through basis states -/

lemma vec_expand {X : Type*} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ x : X, (v x) • WeldedPath.ket x := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WeldedPath.ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma clm_ext_ket {X Y : Type*} [Fintype X] [DecidableEq X] (S T : Hil X →L[ℂ] Hil Y)
    (h : ∀ x, S (WeldedPath.ket x) = T (WeldedPath.ket x)) : S = T := by
  ext1 v
  rw [vec_expand v, map_sum, map_sum]
  simp only [map_smul, h]

lemma sum_smul_ket_apply {X : Type*} [Fintype X] [DecidableEq X] (c : X → ℂ) (y : X) :
    (∑ x : X, c x • WeldedPath.ket x) y = c y := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WeldedPath.ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma diagProj_apply {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (v : Hil X) (y : X) : (diagProj P v) y = if P y then v y else 0 := by
  unfold diagProj
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WeldedPath.ket,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  by_cases hy : P y
  · rw [if_pos hy, Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) h
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b ≠ y := by
      rintro rfl; exact hy (Finset.mem_filter.mp hb).2
    simp [Ne.symm hb']

lemma diagProj_ket {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (x : X) : diagProj P (WeldedPath.ket x) = if P x then WeldedPath.ket x else 0 := by
  ext y
  rw [diagProj_apply]
  by_cases hx : P x
  · rw [if_pos hx]
    by_cases hy : P y
    · rw [if_pos hy]
    · rw [if_neg hy]
      have : y ≠ x := fun h => hy (h ▸ hx)
      simp [WeldedPath.ket, PiLp.single_apply, this]
  · rw [if_neg hx]
    by_cases hy : P y
    · rw [if_pos hy]
      have : y ≠ x := fun h => hx (h ▸ hy)
      simp [WeldedPath.ket, PiLp.single_apply, this]
    · rw [if_neg hy]; rfl

/-! ### Steps that do not touch the edge database -/

lemma liftOracle_keep {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G))
    (hO : ∀ q I, Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2) (O (WeldedPath.ket (q, I))))
    (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => y.2.2 = x.2.2) (liftOracle O (WeldedPath.ket x)) := by
  unfold liftOracle
  rw [ofBasis_ket]
  apply partImg_Supp
  intro a' ha'
  by_contra hn
  apply ha'
  rw [inner_ket_left]
  exact hO x.1.1 x.2 a' hn

lemma pCinvLab_keep {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2) (pCinvLab l G (WeldedPath.ket (q, I))) := by
  unfold pCinvLab
  rw [ofBasis_ket]
  simp only
  split
  · exact partImg_Supp _ _ _ (fun a' _ => rfl)
  · exact Supp_ket _ rfl

lemma pCforLab_keep {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2) (pCforLab l G (WeldedPath.ket (q, I))) := by
  unfold pCforLab
  rw [ofBasis_ket]
  simp only
  split
  · exact Supp_ket _ rfl
  · split_ifs
    · exact Supp_ket _ rfl
    · split
      · exact partImg_Supp _ _ _ (fun a' _ => rfl)
      · exact Supp_ket _ rfl

lemma xorP_keep {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2) (xorP l G (WeldedPath.ket (q, I))) := by
  unfold xorP
  rw [ofBasis_ket]
  simp only
  split
  · exact Supp_ket _ rfl
  · exact Supp_ket _ rfl

lemma one_keep {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2)
      ((1 : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G)) (WeldedPath.ket (q, I))) := by
  rw [ContinuousLinearMap.one_apply]
  exact Supp_ket _ rfl

lemma liftAlgU_keep {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (U : Matrix (QReg n × W) (QReg n × W) ℂ) (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => y.2.2 = x.2.2) (liftAlgU U (WeldedPath.ket x)) := by
  unfold liftAlgU
  rw [ofBasis_ket]
  have := ketTensor_Supp (Q := fun I : Db l G => I = x.2) (act U (WeldedPath.ket x.1))
    (WeldedPath.ket x.2) (Supp_ket _ rfl)
  intro y hy
  apply this y
  intro h
  apply hy
  show y.2.2 = x.2.2
  have h' : y.2 = x.2 := h
  rw [h']

/-! ### The fresh edge step: which records can appear -/

lemma plusFresh_supp2 {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C0 : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (hfree : if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none)
    (θ : Edge × Edge) (R : Finset (Edge × Edge)) (hR : recs C0 ⊆ R) :
    Supp (fun C' : EdgeDb l G => θ ∈ recs C' → θ ∉ R →
      (if dir then θ.1 = e.1 else θ.2 = e.1) ∧ recs C' = insert θ (R ∩ recs C'))
      (plusFresh (L, C0) b e dir) := by
  unfold plusFresh
  apply Supp_smul
  apply Supp_sum
  intro f hf
  simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  apply Supp_ket
  intro h1 h2
  have hfin : ∀ (C' : EdgeDb l G) (θ' : Edge × Edge), recs C' = insert θ' (recs C0) →
      θ ∈ recs C' → θ ∉ R → θ = θ' ∧ recs C' = insert θ (R ∩ recs C') := by
    intro C' θ' hC' h1 h2
    rw [hC', Finset.mem_insert] at h1
    have hθ : θ = θ' := by
      rcases h1 with h | h
      · exact h
      · exact absurd (hR h) h2
    refine ⟨hθ, ?_⟩
    apply Finset.Subset.antisymm
    · rw [hC', ← hθ]
      apply Finset.insert_subset_insert
      intro r hr
      rw [Finset.mem_inter]
      exact ⟨hR hr, Finset.mem_insert_of_mem hr⟩
    · apply Finset.insert_subset
      · rw [hC', ← hθ]; exact Finset.mem_insert_self _ _
      · exact Finset.inter_subset_right
  cases dir
  · simp only [Bool.false_eq_true, if_false] at hfree h1 ⊢
    obtain ⟨hθ, hrec⟩ := hfin _ _ (recs_addRec C0 b f e hf.1 hfree) h1 h2
    exact ⟨by rw [hθ], hrec⟩
  · simp only [if_true] at hfree h1 ⊢
    obtain ⟨hθ, hrec⟩ := hfin _ _ (recs_addRec C0 b e f hfree hf.2.1) h1 h2
    exact ⟨by rw [hθ], hrec⟩

lemma pCfreshOp_supp2 {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G) (θ : Edge × Edge) :
    Supp (fun C' : EdgeDb l G => θ ∈ recs C' → θ ∉ recs C →
      (if dir then θ.1 = e.1 else θ.2 = e.1) ∧ recs C' = insert θ (recs C ∩ recs C'))
      (pCfreshOp L b e dir (WeldedPath.ket C)) := by
  classical
  unfold pCfreshOp
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  refine Supp_add (Supp_ket _ (fun h1 h2 => absurd h1 h2)) (Supp_sum _ _ ?_)
  intro C0 hC0
  rw [Finset.mem_filter] at hC0
  rw [pCF_sub_apply]
  by_cases h2 : C0 = C
  · subst h2
    exact Supp_add (Supp_smul _ (plusFresh_supp2 L C0 b e dir hC0.2.1 θ _ (le_refl _)))
      (Supp_smul _ (Supp_ket _ (fun h1 h2 => absurd h1 h2)))
  · have hin2 : inner ℂ (WeldedPath.ket C0) (WeldedPath.ket C) = 0 := by
      rw [inner_ket_left]; simp [WeldedPath.ket, PiLp.single_apply, h2]
    by_cases h1 : inner ℂ (plusFresh (L, C0) b e dir) (WeldedPath.ket C) = 0
    · rw [h1, hin2]; simp only [sub_zero, zero_smul, add_zero]; exact Supp_zero _
    · have hex : ∃ f ∈ avail (L, C0) b dir,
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
      obtain ⟨f, _, hfC⟩ := hex
      have hsub : recs C0 ⊆ recs C := by
        rw [← hfC]
        split_ifs
        · exact recs_sub_addRec C0 b e f
        · exact recs_sub_addRec C0 b f e
      exact Supp_add (Supp_smul _ (plusFresh_supp2 L C0 b e dir hC0.2.1 θ _ hsub))
        (Supp_smul _ (Supp_ket _ (fun h1 h2 => absurd (hsub h1) h2)))

lemma permData_spec {l : ℕ} (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (t : Bool) (h : permData l G v α = some ⟨b, e, t⟩) :
    G.eAlpha v α = some e.1 ∧ t = decide (v = e.1.tail) ∧ (v = e.1.tail ∨ v = e.1.head n) := by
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
    obtain ⟨he', ht⟩ := hrest
    subst he'
    obtain ⟨_, _, _, hinc⟩ := h'.2
    exact ⟨rfl, ht.symm, hinc⟩

lemma pCedgFresh_rel {l : ℕ} {G : WeldedInstance n} (θ : Edge × Edge) (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.1 = q ∧ a'.2.1 = I.1 ∧
      (θ ∈ recs a'.2.2 → θ ∉ recs I.2 → ∃ (v : ℕ) (b : PClass n l) (e : ↥(G.classEdges l b.1))
        (t : Bool), invL I.1 (bitsToNat q.1.1) = some v ∧ permData l G v q.1.2 = some ⟨b, e, t⟩ ∧
        (if t then θ.1 = e.1 else θ.2 = e.1) ∧ recs a'.2.2 = insert θ (recs I.2 ∩ recs a'.2.2)))
      (pCedgFresh l G (WeldedPath.ket (q, I))) := by
  unfold pCedgFresh
  rw [ofBasis_ket]
  simp only
  split_ifs with hx
  · exact Supp_ket _ ⟨rfl, rfl, fun h1 h2 => absurd h1 h2⟩
  · rcases h1 : invL I.1 (bitsToNat q.1.1) with _ | v
    · simp only [h1]; exact Supp_ket _ ⟨rfl, rfl, fun h1 h2 => absurd h1 h2⟩
    · simp only [h1]
      rcases h2 : permData l G v q.1.2 with _ | ⟨b, e, t⟩
      · simp only [h2]; exact Supp_ket _ ⟨rfl, rfl, fun h1 h2 => absurd h1 h2⟩
      · simp only [h2]
        apply partImg_Supp
        intro C' hC'
        have key : θ ∈ recs C' → θ ∉ recs I.2 →
            (if t then θ.1 = e.1 else θ.2 = e.1) ∧ recs C' = insert θ (recs I.2 ∩ recs C') := by
          by_contra hn
          apply hC'
          rw [inner_ket_left]
          exact pCfreshOp_supp2 I.1 b e t I.2 θ C' hn
        exact ⟨rfl, rfl, fun h1' h2' => ⟨v, b, e, t, rfl, h2, (key h1' h2').1, (key h1' h2').2⟩⟩

lemma wld_weld {l : ℕ} (G : WeldedInstance n) (α : Fin 3) (e : Edge)
    (he : e ∈ G.classEdges l (.wld α)) : ∃ u w, e = Edge.weld u w ∧ (u, w) ∈ G.weld := by
  unfold classEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨hmem, hb⟩ := he
  cases e with
  | tree v =>
    simp only [bEdge] at hb
    split_ifs at hb <;> simp at hb
  | weld u w =>
    refine ⟨u, w, rfl, ?_⟩
    unfold WeldedInstance.edges at hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h | h
    · unfold treeEdges at h
      rw [Finset.mem_image] at h
      obtain ⟨_, _, h'⟩ := h
      exact absurd h' (by simp)
    · unfold weldEdges at h
      rw [Finset.mem_image] at h
      obtain ⟨p, hp, h'⟩ := h
      simp only [Edge.weld.injEq] at h'
      rw [← h'.1, ← h'.2]
      exact hp

lemma tail_ne_head {l : ℕ} (G : WeldedInstance n) (hW : G.IsWeld) (ρ : Fin 3 × Edge × Edge)
    (hρ : ρ ∈ weldRecords l G) : ρ.2.1.tail ≠ ρ.2.2.head n := by
  obtain ⟨h1, h2⟩ := rho_classes ρ hρ
  obtain ⟨u, w, hew, huw⟩ := wld_weld G ρ.1 _ h1
  obtain ⟨u', w', hew', huw'⟩ := wld_weld G ρ.1 _ h2
  rw [hew, hew']
  simp only [Edge.tail, Edge.head]
  intro h
  have c1 := (hW.1 _ huw).2.1
  have c2 := (hW.1 _ huw').2.2.2
  simp only at c1 c2
  rw [h] at c1
  omega

lemma edge_step_DC {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords l G) (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => (ρ.2.1, ρ.2.2) ∉ recs x.2.2 →
      (ρ.2.1, ρ.2.2) ∈ recs y.2.2 → DirCond l G ρ true x y ∨ DirCond l G ρ false x y)
      (liftOracle (pCedgFresh l G) (WeldedPath.ket x)) := by
  have hcl := rho_classes ρ hρ
  have hce := color_of_wld G ρ.1 ρ.2.1 hcl.1
  have hcf := color_of_wld G ρ.1 ρ.2.2 hcl.2
  unfold liftOracle
  rw [ofBasis_ket]
  apply partImg_Supp
  intro a' ha'
  have E := fun hn => ha' (by rw [inner_ket_left]; exact pCedgFresh_rel (ρ.2.1, ρ.2.2) x.1.1 x.2 a' hn)
  have E' := not_not.mp E
  obtain ⟨E1, E2, E3⟩ := E'
  intro hPx hPy
  obtain ⟨v, b, e, t, hinv, hperm, hθe, hrecs⟩ := E3 hPy hPx
  obtain ⟨heα, ht, hinc⟩ := permData_spec G v _ b e t hperm
  have hcol := (eAlpha_spec G v _ e.1 heα).2.1
  have hx1 : x.1 = (a'.1, x.1.2) := by rw [E1]
  cases t
  · right
    simp only [Bool.false_eq_true, if_false] at hθe
    have hv : v = e.1.head n := by
      rcases hinc with h | h
      · exact absurd h (by simpa using ht)
      · exact h
    refine ⟨hx1, E2.symm, hPx, hPy, hrecs, ?_, ?_⟩
    · show x.1.1.1.2 = ρ.1
      rw [← hcol, ← hθe, hcf]
    · show invL x.2.1 (bitsToNat x.1.1.1.1) = some (if false = true then ρ.2.1.tail else ρ.2.2.head n)
      rw [hinv, hv, hθe]
      simp
  · left
    simp only [if_true] at hθe
    have hv : v = e.1.tail := by simpa using ht
    refine ⟨hx1, E2.symm, hPx, hPy, hrecs, ?_, ?_⟩
    · show x.1.1.1.2 = ρ.1
      rw [← hcol, ← hθe, hce]
    · show invL x.2.1 (bitsToNat x.1.1.1.1) = some (if true = true then ρ.2.1.tail else ρ.2.2.head n)
      rw [hinv, hv, hθe]
      simp

open Classical in
lemma Adir_apply {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (σ : Bool) (t : ℕ) (x y : (QReg n × W) × Db l G) :
    (Adir l G A ρ σ t (WeldedPath.ket x)) y =
      if 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6) then
        (if DirCond l G ρ σ x y then (stepV l G A t (WeldedPath.ket x)) y else 0) else 0 := by
  unfold Adir
  split_ifs with h1 h2
  · rw [ofBasis_ket, sum_smul_ket_apply, if_pos h2, inner_ket_left]
  · rw [ofBasis_ket, sum_smul_ket_apply, if_neg h2]
  · simp

lemma stepV_keep {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ) (ht : 1 ≤ t)
    (hne : ¬ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6)) (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => y.2.2 = x.2.2) (stepV l G A t (WeldedPath.ket x)) := by
  unfold stepV
  rw [if_neg (by omega)]
  split_ifs with h0 h1
  · exact liftAlgU_keep _ x
  · rw [ContinuousLinearMap.one_apply]; exact Supp_ket _ rfl
  · apply liftOracle_keep
    intro q' I
    unfold freshPrim
    split_ifs
    · exact pCinvLab_keep q' I
    · exact pCforLab_keep q' I
    · exact xorP_keep q' I
    · exact one_keep q' I

/-! ### Lemma 4.7: one fresh step adds at most one pendant logical edge -/

lemma Supp_mono {X : Type*} {P P' : X → Prop} (h : ∀ x, P x → P' x) {v : Hil X} (hv : Supp P v) :
    Supp P' v := fun x hx => hv x (fun hp => hx (h x hp))

/-- The record created by a fresh step at `e` in direction `dir` with partner `f`. -/
def NewRec {l : ℕ} {G : WeldedInstance n} (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (f : ↥(G.classEdges l b.1)) : Edge × Edge :=
  if dir then (e.1, f.1) else (f.1, e.1)

/-- The fresh endpoint of the partner `f`. -/
def NewVert (n : ℕ) (dir : Bool) (f : Edge) : ℕ := if dir then f.head n else f.tail

/-- `C'` is obtained from a base `C0 ⊆ C` (with `C = C0` or `C = C0` plus one record at `e`) by adding
one record at `e` with a fresh partner. -/
def AddRel {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C : EdgeDb l G) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C' : EdgeDb l G) : Prop :=
  ∃ (C0 : EdgeDb l G) (f' : ↥(G.classEdges l b.1)), recs C0 ⊆ recs C ∧
    (recs C = recs C0 ∨ ∃ f : ↥(G.classEdges l b.1), recs C = insert (NewRec b e dir f) (recs C0)) ∧
    recs C' = insert (NewRec b e dir f') (recs C0) ∧ NewVert n dir f'.1 ∉ supp (L, C0)

lemma plusFresh_supp3 {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C C0 : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (hfree : if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none)
    (hrel : recs C0 ⊆ recs C ∧ (recs C = recs C0 ∨
      ∃ f : ↥(G.classEdges l b.1), recs C = insert (NewRec b e dir f) (recs C0))) :
    Supp (fun C' : EdgeDb l G => AddRel L C b e dir C') (plusFresh (L, C0) b e dir) := by
  unfold plusFresh
  apply Supp_smul
  apply Supp_sum
  intro f' hf'
  simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
  apply Supp_ket
  refine ⟨C0, f', hrel.1, hrel.2, ?_, ?_⟩
  · cases dir
    · simp only [Bool.false_eq_true, if_false] at hfree ⊢
      rw [recs_addRec C0 b f' e hf'.1 hfree]
      rfl
    · simp only [if_true] at hfree ⊢
      rw [recs_addRec C0 b e f' hfree hf'.2.1]
      rfl
  · unfold NewVert
    exact hf'.2.2

lemma pCfreshOp_supp3 {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G) :
    Supp (fun C' : EdgeDb l G => C' = C ∨ recs C' ⊆ recs C ∨ AddRel L C b e dir C')
      (pCfreshOp L b e dir (WeldedPath.ket C)) := by
  classical
  unfold pCfreshOp
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  refine Supp_add (Supp_ket _ (Or.inl rfl)) (Supp_sum _ _ ?_)
  intro C0 hC0
  rw [Finset.mem_filter] at hC0
  rw [pCF_sub_apply]
  by_cases h2 : C0 = C
  · subst h2
    exact Supp_add (Supp_smul _ (Supp_mono (fun _ h => Or.inr (Or.inr h))
      (plusFresh_supp3 L C0 C0 b e dir hC0.2.1 ⟨le_refl _, Or.inl rfl⟩)))
      (Supp_smul _ (Supp_ket _ (Or.inl rfl)))
  · have hin2 : inner ℂ (WeldedPath.ket C0) (WeldedPath.ket C) = 0 := by
      rw [inner_ket_left]; simp [WeldedPath.ket, PiLp.single_apply, h2]
    by_cases h1 : inner ℂ (plusFresh (L, C0) b e dir) (WeldedPath.ket C) = 0
    · rw [h1, hin2]; simp only [sub_zero, zero_smul, add_zero]; exact Supp_zero _
    · have hex : ∃ f ∈ avail (L, C0) b dir,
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
      have hsub : recs C0 ⊆ recs C := by
        rw [← hfC]
        split_ifs
        · exact recs_sub_addRec C0 b e f
        · exact recs_sub_addRec C0 b f e
      have hrecC : recs C = insert (NewRec b e dir f) (recs C0) := by
        rw [← hfC]
        cases dir
        · simp only [Bool.false_eq_true, if_false] at hC0 ⊢
          rw [recs_addRec C0 b f e hf.1 hC0.2.1]; rfl
        · simp only [if_true] at hC0 ⊢
          rw [recs_addRec C0 b e f hC0.2.1 hf.2.1]; rfl
      exact Supp_add (Supp_smul _ (Supp_mono (fun _ h => Or.inr (Or.inr h))
        (plusFresh_supp3 L C C0 b e dir hC0.2.1 ⟨hsub, Or.inr ⟨f, hrecC⟩⟩)))
        (Supp_smul _ (Supp_ket _ (Or.inr (Or.inl hsub))))

lemma pCedgFresh_rel3 {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.1 = I.1 ∧ (a'.2.2 = I.2 ∨ recs a'.2.2 ⊆ recs I.2 ∨
      ∃ (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool), AddRel I.1 I.2 b e dir a'.2.2))
      (pCedgFresh l G (WeldedPath.ket (q, I))) := by
  unfold pCedgFresh
  rw [ofBasis_ket]
  simp only
  split_ifs with hx
  · exact Supp_ket _ ⟨rfl, Or.inl rfl⟩
  · rcases h1 : invL I.1 (bitsToNat q.1.1) with _ | v
    · simp only [h1]; exact Supp_ket _ ⟨rfl, Or.inl rfl⟩
    · simp only [h1]
      rcases h2 : permData l G v q.1.2 with _ | ⟨b, e, t⟩
      · simp only [h2]; exact Supp_ket _ ⟨rfl, Or.inl rfl⟩
      · simp only [h2]
        apply partImg_Supp
        intro C' hC'
        have key : C' = I.2 ∨ recs C' ⊆ recs I.2 ∨ AddRel I.1 I.2 b e t C' := by
          by_contra hn
          apply hC'
          rw [inner_ket_left]
          exact pCfreshOp_supp3 I.1 b e t I.2 C' hn
        refine ⟨rfl, ?_⟩
        rcases key with h | h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨b, e, t, h⟩)

lemma edge_step_rel3 {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => y.2.1 = x.2.1 ∧ (y.2.2 = x.2.2 ∨
      recs y.2.2 ⊆ recs x.2.2 ∨
      ∃ (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool), AddRel x.2.1 x.2.2 b e dir y.2.2))
      (liftOracle (pCedgFresh l G) (WeldedPath.ket x)) := by
  unfold liftOracle
  rw [ofBasis_ket]
  apply partImg_Supp
  intro a' ha'
  by_contra hn
  apply ha'
  rw [inner_ket_left]
  exact pCedgFresh_rel3 x.1.1 x.2 a' hn

/-! ### Graph facts -/

lemma graphOf_mono {E E' : Finset (Sym2 ℕ)} (h : E ⊆ E') : graphOf E ≤ graphOf E' := by
  unfold graphOf
  exact SimpleGraph.fromEdgeSet_mono (Finset.coe_subset.mpr h)

lemma graphOf_insert (E : Finset (Sym2 ℕ)) (u w : ℕ) :
    graphOf (insert s(u, w) E) = graphOf E ⊔ SimpleGraph.edge u w := by
  unfold graphOf SimpleGraph.edge
  ext a c
  simp only [SimpleGraph.fromEdgeSet_adj, SimpleGraph.sup_adj, Finset.coe_insert,
    Set.mem_insert_iff, Finset.mem_coe, Set.mem_singleton_iff]
  tauto

lemma not_reach_isolated (E : Finset (Sym2 ℕ)) (u w : ℕ) (hw : ∀ g ∈ E, w ∉ g) (huw : u ≠ w) :
    ¬ (graphOf E).Reachable u w := by
  rintro ⟨p⟩
  cases p.reverse with
  | nil => exact huw rfl
  | cons hadj _ =>
    unfold graphOf at hadj
    rw [SimpleGraph.fromEdgeSet_adj] at hadj
    exact hw _ hadj.1 (Sym2.mem_mk_left _ _)

lemma pendant_acyclic (E : Finset (Sym2 ℕ)) (u w : ℕ) (hE : (graphOf E).IsAcyclic)
    (hw : ∀ g ∈ E, w ∉ g) : (graphOf (insert s(u, w) E)).IsAcyclic := by
  rw [graphOf_insert, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff]
  refine ⟨hE, fun hr => ?_⟩
  by_cases huw : u = w
  · exact Or.inl huw
  · exact absurd hr (not_reach_isolated E u w hw huw)

lemma logVertsOf_sub_supp {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C0 : EdgeDb l G)
    (θ : Edge × Edge) (hθ : θ ∈ recs C0) : θ.1.tail ∈ supp (L, C0) ∧ θ.2.head n ∈ supp (L, C0) := by
  unfold supp suppOf
  constructor <;> rw [Finset.mem_union] <;> right <;> rw [Finset.mem_biUnion] <;>
    exact ⟨θ, hθ, by simp⟩

lemma mem_logEdgesOf (R : Finset (Edge × Edge)) (θ : Edge × Edge) (hθ : θ ∈ R) :
    s(θ.1.tail, θ.2.head n) ∈ logEdgesOf n R :=
  Finset.mem_image_of_mem _ hθ

lemma add_logEdges {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C C' : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool) (h : AddRel L C b e dir C') :
    ((graphOf (logEdgesOf n (recs C))).IsAcyclic → (graphOf (logEdgesOf n (recs C'))).IsAcyclic) ∧
    (logEdgesOf n (recs C') \ logEdgesOf n (recs C) ≠ ∅ →
      ∃ g, logEdgesOf n (recs C') \ logEdgesOf n (recs C) = {g} ∧
        (((recs C).biUnion fun θ => {θ.1.tail, θ.2.head n}).filter fun u => u ∈ g).card ≤ 1) := by
  obtain ⟨C0, f', hsub, hC, hC', hw⟩ := h
  obtain ⟨w, hwdef⟩ : ∃ w, w = NewVert n dir f'.1 := ⟨_, rfl⟩
  obtain ⟨u, hudef⟩ : ∃ u, u = (if dir then e.1.tail else e.1.head n) := ⟨_, rfl⟩
  rw [← hwdef] at hw
  have hg : s((NewRec b e dir f').1.tail, (NewRec b e dir f').2.head n) = s(u, w) := by
    rw [hudef, hwdef]
    cases dir
    · simp only [NewRec, NewVert, Bool.false_eq_true, if_false]
      exact Sym2.eq_swap
    · simp only [NewRec, NewVert, if_true]
  have hE' : logEdgesOf n (recs C') = insert s(u, w) (logEdgesOf n (recs C0)) := by
    rw [hC']; unfold logEdgesOf; rw [Finset.image_insert, hg]
  have hwiso : ∀ g ∈ logEdgesOf n (recs C0), w ∉ g := by
    intro g hg'
    unfold logEdgesOf at hg'
    rw [Finset.mem_image] at hg'
    obtain ⟨θ, hθ, rfl⟩ := hg'
    intro hwm
    rw [Sym2.mem_iff] at hwm
    obtain ⟨h1, h2⟩ := logVertsOf_sub_supp L C0 θ hθ
    rcases hwm with hh | hh
    · rw [hh] at hw; exact hw h1
    · rw [hh] at hw; exact hw h2
  have hmono : logEdgesOf n (recs C0) ⊆ logEdgesOf n (recs C) := Finset.image_subset_image hsub
  refine ⟨fun hac => ?_, fun hne => ?_⟩
  · rw [hE']
    exact pendant_acyclic _ u w (hac.anti (graphOf_mono hmono)) hwiso
  · have hsubset : logEdgesOf n (recs C') \ logEdgesOf n (recs C) ⊆ {s(u, w)} := by
      intro g hgm
      rw [Finset.mem_sdiff, hE', Finset.mem_insert] at hgm
      rw [Finset.mem_singleton]
      rcases hgm.1 with hh | hh
      · exact hh
      · exact absurd (hmono hh) hgm.2
    rcases Finset.subset_singleton_iff.mp hsubset with hh | hsing
    · exact absurd hh hne
    refine ⟨s(u, w), hsing, ?_⟩
    have hgnot : s(u, w) ∉ logEdgesOf n (recs C) := by
      have : s(u, w) ∈ logEdgesOf n (recs C') \ logEdgesOf n (recs C) := by
        rw [hsing]; exact Finset.mem_singleton_self _
      exact (Finset.mem_sdiff.mp this).2
    have hwu : ∀ θ ∈ recs C, (w = θ.1.tail ∨ w = θ.2.head n) → w = u := by
      intro θ hθ hwθ
      have hθC0 : θ ∉ recs C0 := by
        intro hθ0
        obtain ⟨h1, h2⟩ := logVertsOf_sub_supp L C0 θ hθ0
        rcases hwθ with hh | hh
        · rw [hh] at hw; exact hw h1
        · rw [hh] at hw; exact hw h2
      rcases hC with hC | ⟨f, hCf⟩
      · rw [hC] at hθ; exact absurd hθ hθC0
      · have hθC := hθ
        rw [hCf, Finset.mem_insert] at hθ
        rcases hθ with hθ | hθ
        · subst hθ
          cases dir
          · simp only [NewRec, Bool.false_eq_true, if_false] at hwθ hθC
            rcases hwθ with hh | hh
            · exfalso
              apply hgnot
              have : s(u, w) = s(f.1.tail, e.1.head n) := by
                rw [hh, hudef]; simp only [Bool.false_eq_true, if_false]
                exact Sym2.eq_swap
              rw [this]
              exact mem_logEdgesOf (n := n) (recs C) (f.1, e.1) hθC
            · rw [hh, hudef]; simp
          · simp only [NewRec, if_true] at hwθ hθC
            rcases hwθ with hh | hh
            · rw [hh, hudef]; simp
            · exfalso
              apply hgnot
              have : s(u, w) = s(e.1.tail, f.1.head n) := by
                rw [hh, hudef]; simp only [if_true]
              rw [this]
              exact mem_logEdgesOf (n := n) (recs C) (e.1, f.1) hθC
        · exact absurd hθ hθC0
    have hall : ∀ a ∈ ((recs C).biUnion fun θ => {θ.1.tail, θ.2.head n}).filter
        (fun u' => u' ∈ s(u, w)), a = u := by
      intro a ha
      rw [Finset.mem_filter, Finset.mem_biUnion] at ha
      obtain ⟨⟨θ, hθ, hav⟩, hau⟩ := ha
      rw [Sym2.mem_iff] at hau
      rcases hau with hau | hau
      · exact hau
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hav
        rw [hau]
        apply hwu θ hθ
        rcases hav with hh | hh
        · left; rw [← hau, hh]
        · right; rw [← hau, hh]
    apply Finset.card_le_one.mpr
    intro a ha c hc
    rw [hall a ha, hall c hc]

lemma recs_bot {l : ℕ} {G : WeldedInstance n} : recs (fun _ => ⊥ : EdgeDb l G) = ∅ := by
  unfold recs
  apply Finset.eq_empty_of_forall_notMem
  intro θ hθ
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter] at hθ
  obtain ⟨b, jj, ⟨_, hjj⟩, _⟩ := hθ
  simp at hjj

lemma acyclic_empty : (graphOf (∅ : Finset (Sym2 ℕ))).IsAcyclic := by
  unfold graphOf
  rw [Finset.coe_empty, SimpleGraph.fromEdgeSet_empty]
  exact SimpleGraph.isAcyclic_bot

theorem lem47 (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (h : ℕ → (QReg n × W) × Db (n / 2) G)
    (hh : IsBasisHistory (n / 2) G A h) :
    (∀ t, t ≤ numSteps q → (logGraph (h t).2).IsAcyclic) ∧
      ∀ t, 1 ≤ t → t ≤ numSteps q → logEdges (h t).2 \ logEdges (h (t - 1)).2 ≠ ∅ →
        ∃ e : Sym2 ℕ, logEdges (h t).2 \ logEdges (h (t - 1)).2 = {e} ∧
          ((logVerts (h (t - 1)).2).filter fun u => u ∈ e).card ≤ 1 := by
  classical
  obtain ⟨h0, hprod⟩ := hh
  have hstep : ∀ t, 1 ≤ t → t ≤ numSteps q →
      (stepV (n / 2) G A t (WeldedPath.ket (h (t - 1)))) (h t) ≠ 0 := by
    intro t ht1 ht2
    have := (Finset.prod_ne_zero_iff.mp hprod) t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)
    rwa [inner_ket_left] at this
  have hcls : ∀ t, 1 ≤ t → t ≤ numSteps q → (h t).2.2 = (h (t - 1)).2.2 ∨
      recs (h t).2.2 ⊆ recs (h (t - 1)).2.2 ∨
      ∃ (b : PClass n (n / 2)) (e : ↥(G.classEdges (n / 2) b.1)) (dir : Bool),
        AddRel (h (t - 1)).2.1 (h (t - 1)).2.2 b e dir (h t).2.2 := by
    intro t ht1 ht2
    have hv := hstep t ht1 ht2
    by_cases hedge : (t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6
    · have hV : stepV (n / 2) G A t = liftOracle (pCedgFresh (n / 2) G) := by
        unfold stepV
        rw [if_neg (by omega), if_neg (by omega)]
        unfold freshPrim
        rw [if_neg (by omega), if_pos hedge]
      rw [hV] at hv
      by_contra hn
      exact hv (edge_step_rel3 (h (t - 1)) (h t) (fun hh' => hn hh'.2))
    · left
      by_contra hn
      exact hv (stepV_keep A t ht1 hedge (h (t - 1)) (h t) hn)
  refine ⟨?_, ?_⟩
  · intro t
    induction t with
    | zero =>
      intro _
      unfold logGraph logEdges
      rw [h0]
      show (graphOf (logEdgesOf n (recs (fun _ => ⊥ : EdgeDb (n / 2) G)))).IsAcyclic
      rw [recs_bot]
      exact acyclic_empty
    | succ k ih =>
      intro hk
      have ih' := ih (by omega)
      have hc := hcls (k + 1) (by omega) hk
      simp only [Nat.add_sub_cancel] at hc
      unfold logGraph logEdges at ih' ⊢
      rcases hc with hs | hs | ⟨b, e, dir, hadd⟩
      · rw [hs]; exact ih'
      · exact ih'.anti (graphOf_mono (Finset.image_subset_image hs))
      · exact (add_logEdges _ _ _ b e dir hadd).1 ih'
  · intro t ht1 ht2 hne
    unfold logEdges at hne ⊢
    unfold logVerts
    rcases hcls t ht1 ht2 with hs | hs | ⟨b, e, dir, hadd⟩
    · exfalso; apply hne; rw [hs]; simp
    · exfalso; apply hne
      rw [Finset.sdiff_eq_empty_iff_subset]
      exact Finset.image_subset_image hs
    · exact (add_logEdges _ _ _ b e dir hadd).2 hne

/-! ### Valley shape: the combinatorial core -/

lemma valley (f : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m)
    (hd : ∀ i, 1 ≤ i → i + 1 ≤ m → f i ≠ f (i + 1))
    (hp : ∀ i, 2 ≤ i → i + 1 ≤ m → ¬ (f (i - 1) < f i ∧ f (i + 1) < f i)) :
    ∃! j : ℕ, 1 ≤ j ∧ j ≤ m ∧ (∀ i, 1 ≤ i → i + 1 ≤ j → f (i + 1) < f i) ∧
      (∀ i, j ≤ i → i + 1 ≤ m → f i < f (i + 1)) := by
  classical
  set S := (Finset.Icc 1 m).filter (fun i => i = m ∨ f i < f (i + 1)) with hS
  have hSne : S.Nonempty := ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, le_refl _⟩, Or.inl rfl⟩⟩
  set j := S.min' hSne with hj
  have hjS : j ∈ S := S.min'_mem hSne
  rw [hS, Finset.mem_filter, Finset.mem_Icc] at hjS
  have hdec : ∀ i, 1 ≤ i → i + 1 ≤ j → f (i + 1) < f i := by
    intro i hi1 hi2
    have hnot : i ∉ S := by
      intro hiS
      have := S.min'_le i hiS
      omega
    rw [hS, Finset.mem_filter, Finset.mem_Icc] at hnot
    push_neg at hnot
    have h1 := hnot ⟨hi1, by omega⟩
    have h2 := hd i hi1 (by omega)
    omega
  have hinc : ∀ i, j ≤ i → i + 1 ≤ m → f i < f (i + 1) := by
    intro i hji
    induction i, hji using Nat.le_induction with
    | base =>
      intro hjm
      rcases hjS.2 with h | h
      · omega
      · exact h
    | succ k hk ih =>
      intro hkm
      have h1 := ih (by omega)
      have h2 := hd (k + 1) (by omega) hkm
      have h3 := hp (k + 1) (by omega) hkm
      simp only [Nat.add_sub_cancel] at h3
      omega
  refine ⟨j, ⟨hjS.1.1, hjS.1.2, hdec, hinc⟩, ?_⟩
  rintro j' ⟨hj1', hj2', hdec', hinc'⟩
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have a1 := hinc' j' (le_refl _) (by omega)
    have a2 := hdec j' hj1' (by omega)
    omega
  · have a1 := hinc j (le_refl _) (by omega)
    have a2 := hdec' j hjS.1.1 (by omega)
    omega

/-! ### Last-addition times -/

lemma endpoints_mem_logVerts {l : ℕ} {G : WeldedInstance n} (I : Db l G) (x y : ℕ)
    (h : s(x, y) ∈ logEdges I) : x ∈ logVerts I ∧ y ∈ logVerts I := by
  unfold logEdges logEdgesOf at h
  rw [Finset.mem_image] at h
  obtain ⟨θ, hθ, hs⟩ := h
  unfold logVerts
  have hx : x ∈ s(θ.1.tail, θ.2.head n) := by rw [hs]; exact Sym2.mem_mk_left x y
  have hy : y ∈ s(θ.1.tail, θ.2.head n) := by rw [hs]; exact Sym2.mem_mk_right x y
  rw [Sym2.mem_iff] at hx hy
  constructor <;> rw [Finset.mem_biUnion] <;> refine ⟨θ, hθ, ?_⟩ <;>
    simp only [Finset.mem_insert, Finset.mem_singleton]
  · exact hx
  · exact hy

lemma lastAdd_facts {l : ℕ} {G : WeldedInstance n} {W : Type} (q : ℕ)
    (h : ℕ → (QReg n × W) × Db l G) (h0 : (h 0).2 = emptyDb l G) (e : Sym2 ℕ)
    (he : e ∈ logEdges (h (numSteps q)).2) :
    1 ≤ lastAdd l G q h e ∧ lastAdd l G q h e ≤ numSteps q ∧
      e ∉ logEdges (h (lastAdd l G q h e - 1)).2 ∧ e ∈ logEdges (h (lastAdd l G q h e)).2 ∧
      ∀ t, lastAdd l G q h e ≤ t → t ≤ numSteps q → e ∈ logEdges (h t).2 := by
  classical
  set S := (Finset.Icc 1 (numSteps q)).filter fun t =>
    e ∉ logEdges (h (t - 1)).2 ∧ e ∈ logEdges (h t).2 with hS
  have hlast : lastAdd l G q h e = S.sup id := rfl
  have hE0 : e ∉ logEdges (h 0).2 := by
    unfold logEdges
    rw [h0]
    show e ∉ logEdgesOf n (recs (fun _ => ⊥ : EdgeDb l G))
    rw [recs_bot]
    simp [logEdgesOf]
  have hne : S.Nonempty := by
    by_contra hS'
    rw [Finset.not_nonempty_iff_eq_empty] at hS'
    have key : ∀ t, t ≤ numSteps q → e ∉ logEdges (h t).2 := by
      intro t
      induction t with
      | zero => intro _; exact hE0
      | succ k ih =>
        intro hk he'
        have hk' := ih (by omega)
        have hmem : k + 1 ∈ S := by
          rw [hS, Finset.mem_filter, Finset.mem_Icc]
          refine ⟨⟨by omega, hk⟩, ?_, he'⟩
          simpa using hk'
        rw [hS'] at hmem
        simp at hmem
    exact key _ (le_refl _) he
  obtain ⟨τ, hτS, hτ⟩ := Finset.exists_mem_eq_sup S hne id
  rw [hlast, hτ]
  simp only [id]
  have hτS' := hτS
  rw [hS, Finset.mem_filter, Finset.mem_Icc] at hτS'
  obtain ⟨⟨hτ1, hτ2⟩, hτ3, hτ4⟩ := hτS'
  refine ⟨hτ1, hτ2, hτ3, hτ4, ?_⟩
  have key : ∀ k t, t + k = numSteps q → τ ≤ t → e ∈ logEdges (h t).2 := by
    intro k
    induction k with
    | zero => intro t ht _; rw [show t = numSteps q by omega]; exact he
    | succ k ih =>
      intro t ht hτt
      have h1 := ih (t + 1) (by omega) (by omega)
      by_contra hnot
      have hmem : t + 1 ∈ S := by
        rw [hS, Finset.mem_filter, Finset.mem_Icc]
        refine ⟨⟨by omega, by omega⟩, ?_, h1⟩
        simpa using hnot
      have := Finset.le_sup (f := id) hmem
      rw [hτ] at this
      simp only [id] at this
      omega
  intro t ht1 ht2
  exact key (numSteps q - t) t (by omega) ht1

end WTH410

open WeldedTreeHard

open WTH410 in
/-- **Lemma 4.10** (Valley Shape; Miloschewsky–Podder, arXiv:2609.20651v1, Lemma 4.10, p. 26). For any simple
path `P` on `Ĝ(I_T)` of a basis history `h`, there exists a unique `j ∈ [|P|]` such that
`λ_h(e_1) > ⋯ > λ_h(e_{j−1}) > λ_h(e_j) < λ_h(e_{j+1}) < ⋯ < λ_h(e_m)`.

**Formalization Note.** A simple path (Definition 4.9) is a walk in `Ĝ(I_T)` with no repeated edge (a
trail); its length `m = |P|` is at least `1` (for `m = 0` there is no `j ∈ [0]`). `e_i` is the `i`-th edge
(1-based), `λ_h` the last-addition time (Definition 4.8). For any basis history of a `q`-query algorithm
(`q ≥ 1`) with `c̃pWT`, `T = 8q + 1`; `n ≥ 16` even, `l = n/2`. -/
theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (h : ℕ → (QReg n × W) × Db (n / 2) G)
    (hh : IsBasisHistory (n / 2) G A h) (u v : ℕ)
    (P : (logGraph (h (numSteps q)).2).Walk u v) (hP : P.IsTrail) (hlen : 1 ≤ P.length) :
    let lam : ℕ → ℕ := fun i => lastAdd (n / 2) G q h (P.edges.getD (i - 1) s(0, 0))
    ∃! j : ℕ, 1 ≤ j ∧ j ≤ P.length ∧
      (∀ i, 1 ≤ i → i + 1 ≤ j → lam (i + 1) < lam i) ∧
      (∀ i, j ≤ i → i + 1 ≤ P.length → lam i < lam (i + 1)) := by
  intro lam
  have h47 := lem47 n hn h16 G hG W q hq A h hh
  have h0 : (h 0).2 = emptyDb (n / 2) G := hh.1
  have hlenE : P.edges.length = P.length := SimpleGraph.Walk.length_edges P
  have hnd : P.edges.Nodup := hP.edges_nodup
  have hedge : ∀ i, 1 ≤ i → i ≤ P.length →
      P.edges.getD (i - 1) s(0, 0) = s(P.getVert (i - 1), P.getVert i) ∧
      P.edges.getD (i - 1) s(0, 0) ∈ logEdges (h (numSteps q)).2 ∧
      P.getVert (i - 1) ≠ P.getVert i := by
    intro i hi1 hi2
    have hlt : i - 1 < P.edges.length := by omega
    have hget : P.edges.getD (i - 1) s(0, 0) = P.edges[i - 1] := by
      rw [List.getD_eq_getElem _ _ hlt]
    have h1 : P.edges[i - 1] = s(P.getVert (i - 1), P.getVert (i - 1 + 1)) :=
      SimpleGraph.Walk.getElem_edges hlt
    have hi : i - 1 + 1 = i := by omega
    rw [hi] at h1
    refine ⟨by rw [hget, h1], ?_, ?_⟩
    · have hmem : P.edges[i - 1] ∈ P.edges := List.getElem_mem hlt
      have := P.edges_subset_edgeSet hmem
      rw [hget]
      unfold logGraph graphOf at this
      rw [SimpleGraph.edgeSet_fromEdgeSet] at this
      exact Finset.mem_coe.mp this.1
    · have := P.adj_getVert_succ (i := i - 1) (by omega)
      rw [hi] at this
      exact this.ne
  have hdistinct : ∀ i, 1 ≤ i → i + 1 ≤ P.length →
      P.edges.getD (i - 1) s(0, 0) ≠ P.edges.getD i s(0, 0) := by
    intro i hi1 hi2 heq
    have hlt1 : i - 1 < P.edges.length := by omega
    have hlt2 : i < P.edges.length := by omega
    rw [List.getD_eq_getElem _ _ hlt1, List.getD_eq_getElem _ _ hlt2] at heq
    have := (List.Nodup.getElem_inj_iff hnd).mp heq
    omega
  apply valley lam P.length hlen
  · intro i hi1 hi2 heq
    obtain ⟨_, he1, _⟩ := hedge i hi1 (by omega)
    obtain ⟨_, he2, _⟩ := hedge (i + 1) (by omega) hi2
    simp only [Nat.add_sub_cancel] at he2
    have f1 := lastAdd_facts q h h0 _ he1
    have f2 := lastAdd_facts q h h0 _ he2
    have heq' : lastAdd (n / 2) G q h (P.edges.getD (i - 1) s(0, 0)) =
        lastAdd (n / 2) G q h (P.edges.getD i s(0, 0)) := by
      have := heq
      simp only [lam, Nat.add_sub_cancel] at this
      exact this
    set τ := lastAdd (n / 2) G q h (P.edges.getD (i - 1) s(0, 0)) with hτ
    rw [← heq'] at f2
    have hm1 : P.edges.getD (i - 1) s(0, 0) ∈
        logEdges (h τ).2 \ logEdges (h (τ - 1)).2 := Finset.mem_sdiff.mpr ⟨f1.2.2.2.1, f1.2.2.1⟩
    have hm2 : P.edges.getD i s(0, 0) ∈
        logEdges (h τ).2 \ logEdges (h (τ - 1)).2 := Finset.mem_sdiff.mpr ⟨f2.2.2.2.1, f2.2.2.1⟩
    obtain ⟨g, hg, _⟩ := h47.2 τ f1.1 f1.2.1 (Finset.ne_empty_of_mem hm1)
    rw [hg, Finset.mem_singleton] at hm1 hm2
    exact hdistinct i hi1 hi2 (hm1.trans hm2.symm)
  · intro i hi2 hi3 ⟨hlt1, hlt2⟩
    obtain ⟨hs0, he0, _⟩ := hedge (i - 1) (by omega) (by omega)
    obtain ⟨hs1, he1, hab⟩ := hedge i (by omega) (by omega)
    obtain ⟨hs2, he2, _⟩ := hedge (i + 1) (by omega) hi3
    simp only [Nat.add_sub_cancel] at hs2 he2
    have hlt1' : lastAdd (n / 2) G q h (P.edges.getD (i - 1 - 1) s(0, 0)) <
        lastAdd (n / 2) G q h (P.edges.getD (i - 1) s(0, 0)) := hlt1
    have hlt2' : lastAdd (n / 2) G q h (P.edges.getD i s(0, 0)) <
        lastAdd (n / 2) G q h (P.edges.getD (i - 1) s(0, 0)) := by
      have := hlt2
      simp only [lam, Nat.add_sub_cancel] at this
      exact this
    have f0 := lastAdd_facts q h h0 _ he0
    have f1 := lastAdd_facts q h h0 _ he1
    have f2 := lastAdd_facts q h h0 _ he2
    set τ := lastAdd (n / 2) G q h (P.edges.getD (i - 1) s(0, 0)) with hτ
    have hin0 : P.edges.getD (i - 1 - 1) s(0, 0) ∈ logEdges (h (τ - 1)).2 :=
      f0.2.2.2.2 (τ - 1) (by omega) (by omega)
    have hin2 : P.edges.getD i s(0, 0) ∈ logEdges (h (τ - 1)).2 :=
      f2.2.2.2.2 (τ - 1) (by omega) (by omega)
    rw [hs0] at hin0
    rw [hs2] at hin2
    have hi' : i - 1 - 1 + 1 = i - 1 := by omega
    have ha : P.getVert (i - 1) ∈ logVerts (h (τ - 1)).2 := by
      have := (endpoints_mem_logVerts _ _ _ hin0).2
      have e1 : i - 1 - 1 + 1 = i - 1 := hi'
      simpa [show i - 1 - 1 + 1 = i - 1 from hi'] using this
    have hb : P.getVert i ∈ logVerts (h (τ - 1)).2 := (endpoints_mem_logVerts _ _ _ hin2).1
    have hm1 : P.edges.getD (i - 1) s(0, 0) ∈
        logEdges (h τ).2 \ logEdges (h (τ - 1)).2 := Finset.mem_sdiff.mpr ⟨f1.2.2.2.1, f1.2.2.1⟩
    obtain ⟨g, hg, hcard⟩ := h47.2 τ f1.1 f1.2.1 (Finset.ne_empty_of_mem hm1)
    rw [hg, Finset.mem_singleton] at hm1
    rw [← hm1, hs1] at hcard
    have hsub : ({P.getVert (i - 1), P.getVert i} : Finset ℕ) ⊆
        (logVerts (h (τ - 1)).2).filter fun u => u ∈ s(P.getVert (i - 1), P.getVert i) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rw [Finset.mem_filter]
      rcases hx with rfl | rfl
      · exact ⟨ha, Sym2.mem_mk_left _ _⟩
      · exact ⟨hb, Sym2.mem_mk_right _ _⟩
    have := Finset.card_le_card hsub
    rw [Finset.card_pair hab] at this
    omega
