-- Prove2me | solution 1 for SetMultCost.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:00:33.533177+00:00
-- url     : https://prove2.me/submissions/4bac3042-98ac-444a-ab7a-c71a1f8d08eb

import Mathlib
import Definitions.hex_16.hex_7a.Def_SetMultCost_Circuit
import Definitions.hex_d0.hex_f5.Def_SetMultCost_Circuit_IsRestricted
import Definitions.hex_b7.hex_15.Def_SetMultCost_Circuit_IsHomogeneous
import Definitions.hex_82.hex_29.Def_SetMultCost_IsSetMultilinearOn
import Definitions.hex_92.hex_55.Def_SetMultCost_Circuit_IsSetMultilinear
import Definitions.hex_df.hex_51.Def_SetMultCost_IsTauSProduct

section
namespace SetMultCost.Dev.L42

variable {σ F : Type*}

theorem nodeValue_add [CommRing F] (Φ : Circuit σ F) (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes))
    (h : Φ.gate v = .add cs) : Φ.nodeValue v = (cs.map Φ.nodeValue).sum := by
  rw [Circuit.nodeValue]
  split
  all_goals simp_all

theorem nodeValue_mul [CommRing F] (Φ : Circuit σ F) (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes))
    (h : Φ.gate v = .mul cs) : Φ.nodeValue v = (cs.map Φ.nodeValue).prod := by
  rw [Circuit.nodeValue]
  split
  all_goals simp_all

theorem nodeValue_var [CommRing F] (Φ : Circuit σ F) (v : Fin Φ.numNodes) (x : σ)
    (h : Φ.gate v = .var x) : Φ.nodeValue v = MvPolynomial.X x := by
  rw [Circuit.nodeValue]
  split
  all_goals simp_all

theorem nodeValue_const [CommRing F] (Φ : Circuit σ F) (v : Fin Φ.numNodes) (a : F)
    (h : Φ.gate v = .const a) : Φ.nodeValue v = MvPolynomial.C a := by
  rw [Circuit.nodeValue]
  split
  all_goals simp_all


section SM

variable {ι : Type*} [DecidableEq ι] [DecidableEq σ] [CommSemiring F]

omit [DecidableEq σ] in
/-- part-degree vector of a monomial -/
def vec (part : σ → ι) (m : σ →₀ ℕ) (i : ι) : ℕ := m.sum fun x e => if part x = i then e else 0

omit [DecidableEq σ] in
theorem vec_add (part : σ → ι) (m1 m2 : σ →₀ ℕ) (i : ι) :
    vec part (m1 + m2) i = vec part m1 i + vec part m2 i := by
  unfold vec
  rw [Finsupp.sum_add_index']
  · intro x; simp
  · intro x a b; split_ifs <;> simp

omit [DecidableEq σ] in
theorem vec_zero (part : σ → ι) (i : ι) : vec part (0 : σ →₀ ℕ) i = 0 := by simp [vec]

omit [DecidableEq σ] in
theorem sm_iff (part : σ → ι) (T : Finset ι) (p : MvPolynomial σ F) :
    IsSetMultilinearOn part T p ↔ ∀ m ∈ p.support, ∀ i, vec part m i = if i ∈ T then 1 else 0 :=
  forall₂_congr fun _ _ => forall_congr' fun _ => Iff.rfl

theorem sm_add (part : σ → ι) (T : Finset ι) (p q : MvPolynomial σ F)
    (hp : IsSetMultilinearOn part T p) (hq : IsSetMultilinearOn part T q) :
    IsSetMultilinearOn part T (p + q) := by
  rw [sm_iff] at *
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  · exact hp m h
  · exact hq m h

omit [DecidableEq σ] in
theorem sm_unique (part : σ → ι) (T1 T2 : Finset ι) (p : MvPolynomial σ F) (hp : p ≠ 0)
    (h1 : IsSetMultilinearOn part T1 p) (h2 : IsSetMultilinearOn part T2 p) : T1 = T2 := by
  rw [sm_iff] at h1 h2
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hp
  ext i
  have a := h1 m hm i
  have b := h2 m hm i
  by_cases hi : i ∈ T1 <;> by_cases hj : i ∈ T2 <;> simp_all

theorem sm_mul (part : σ → ι) (S1 S2 : Finset ι) (p q : MvPolynomial σ F)
    (hp : IsSetMultilinearOn part S1 p) (hq : IsSetMultilinearOn part S2 q)
    (hd : Disjoint S1 S2) : IsSetMultilinearOn part (S1 ∪ S2) (p * q) := by
  rw [sm_iff] at *
  intro m hm i
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul p q hm)
  rw [vec_add, hp a ha, hq b hb]
  by_cases h1 : i ∈ S1
  · have : i ∉ S2 := fun h => Finset.disjoint_left.1 hd h1 h
    simp [h1, this]
  · by_cases h2 : i ∈ S2 <;> simp [h1, h2]

theorem vec_list_prod {α : Type*} (part : σ → ι) (P : α → MvPolynomial σ F) (S : α → Finset ι)
    (ns : List α) (h : ∀ a ∈ ns, IsSetMultilinearOn part (S a) (P a)) [Nontrivial F] :
    ∀ m ∈ (ns.map P).prod.support, ∀ i,
      vec part m i = (ns.map fun a => if i ∈ S a then 1 else 0).sum := by
  induction ns with
  | nil =>
    intro m hm i
    simp [MvPolynomial.support_one] at hm
    subst hm; simp [vec_zero]
  | cons a ns ih =>
    intro m hm i
    rw [List.map_cons, List.prod_cons] at hm
    obtain ⟨x, hx, y, hy, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul _ _ hm)
    rw [vec_add, List.map_cons, List.sum_cons]
    have := (sm_iff part (S a) (P a)).1 (h a (by simp))
    rw [this x hx i, ih (fun b hb => h b (by simp [hb])) y hy i]


omit [DecidableEq σ] in
/-- the monomial has part-degree vector the indicator of `T` -/
def MonoOK (part : σ → ι) (T : Finset ι) (m : σ →₀ ℕ) : Prop :=
  ∀ i, vec part m i = if i ∈ T then 1 else 0

open Classical in
noncomputable def proj (q : (σ →₀ ℕ) → Prop) (p : MvPolynomial σ F) : MvPolynomial σ F :=
  ∑ m ∈ p.support.filter q, MvPolynomial.monomial m (p.coeff m)

open scoped Classical in
theorem coeff_proj (q : (σ →₀ ℕ) → Prop) (p : MvPolynomial σ F) (m : σ →₀ ℕ) :
    (proj q p).coeff m = if q m then p.coeff m else 0 := by
  classical
  unfold proj
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hq : q m
  · by_cases hm : m ∈ p.support
    · simp [hq, hm]
    · have : p.coeff m = 0 := by simpa using hm
      simp [hq, hm, this]
  · simp [hq]

open scoped Classical in
theorem proj_add (q : (σ →₀ ℕ) → Prop) (a b : MvPolynomial σ F) :
    proj q (a + b) = proj q a + proj q b := by
  ext m
  simp only [coeff_proj, MvPolynomial.coeff_add]
  split_ifs <;> simp

open scoped Classical in
theorem proj_zero (q : (σ →₀ ℕ) → Prop) : proj q (0 : MvPolynomial σ F) = 0 := by
  ext m
  simp only [coeff_proj, MvPolynomial.coeff_zero]
  split_ifs <;> simp

open scoped Classical in
theorem proj_sm (part : σ → ι) (T T' : Finset ι) (p : MvPolynomial σ F)
    (hp : IsSetMultilinearOn part T' p) :
    proj (MonoOK part T) p = if IsSetMultilinearOn part T p then p else 0 := by
  ext m
  rw [coeff_proj]
  by_cases h : IsSetMultilinearOn part T p
  · rw [if_pos h]
    by_cases hm : MonoOK part T m
    · simp [hm]
    · have : p.coeff m = 0 := by
        by_contra hne
        exact hm ((sm_iff part T p).1 h m (by simpa using hne))
      simp [hm, this]
  · rw [if_neg h]
    by_cases hm : MonoOK part T m
    · rw [if_pos hm]
      by_contra hne
      have hmem : m ∈ p.support := by simpa using hne
      have e : T' = T := by
        ext i
        have a := (sm_iff part T' p).1 hp m hmem i
        have b := hm i
        by_cases hi : i ∈ T' <;> by_cases hj : i ∈ T <;> simp_all
      subst e
      exact h hp
    · simp [hm]

omit [DecidableEq σ] in
open scoped Classical in
theorem filter_sum {α : Type*} (f : MvPolynomial σ F → MvPolynomial σ F)
    (hadd : ∀ a b, f (a + b) = f a + f b) (h0 : f 0 = 0) (P : α → MvPolynomial σ F) (K : α → Prop)
    (ns : List α) (hf : ∀ a ∈ ns, f (P a) = if K a then P a else 0) :
    f (ns.map P).sum = ((ns.filter fun a => decide (K a)).map P).sum := by
  classical
  induction ns with
  | nil => simpa using h0
  | cons a ns ih =>
    rw [List.map_cons, List.sum_cons, hadd, hf a (by simp),
      ih (fun b hb => hf b (by simp [hb])), List.filter_cons]
    by_cases hk : K a <;> simp [hk]

end SM


section Main

open scoped Classical

variable {ι : Type*} [DecidableEq ι] [Field F]

/-- total degree of the value at a node -/
noncomputable def dg (Φ : Circuit σ F) (w : Fin Φ.numNodes) : ℕ := (Φ.nodeValue w).totalDegree

/-- a node of nonzero value and degree above `τ` at its height -/
def Big (Φ : Circuit σ F) (h : Fin Φ.numNodes → ℕ) (τ : ℕ → ℕ) (w : Fin Φ.numNodes) : Prop :=
  Φ.nodeValue w ≠ 0 ∧ τ (h w) < dg Φ w

/-- a big product gate all of whose children are small -/
def Crit (Φ : Circuit σ F) (h : Fin Φ.numNodes → ℕ) (τ : ℕ → ℕ) (w : Fin Φ.numNodes) : Prop :=
  Big Φ h τ w ∧ ∃ cs, Φ.gate w = .mul cs ∧ ∀ c ∈ cs, dg Φ c ≤ τ (h w - 1)

noncomputable def Cset (Φ : Circuit σ F) (h : Fin Φ.numNodes → ℕ) (τ : ℕ → ℕ) :
    Finset (Fin Φ.numNodes) := Finset.univ.filter (Crit Φ h τ)

/-- the set of parts of a node's value (when set-multilinear) -/
noncomputable def Tn (Φ : Circuit σ F) (part : σ → ι) (w : Fin Φ.numNodes) : Finset ι :=
  if hx : ∃ T, IsSetMultilinearOn part T (Φ.nodeValue w) then hx.choose else ∅

theorem tn_spec (Φ : Circuit σ F) (part : σ → ι) (hSM : Φ.IsSetMultilinear part)
    (w : Fin Φ.numNodes) : IsSetMultilinearOn part (Tn Φ part w) (Φ.nodeValue w) := by
  unfold Tn
  rw [dif_pos (hSM w)]
  exact (hSM w).choose_spec

theorem hom_tot {p : MvPolynomial σ F} {k : ℕ} (hp : p.IsHomogeneous k) :
    p.IsHomogeneous p.totalDegree := by
  by_cases h0 : p = 0
  · subst h0; exact MvPolynomial.isHomogeneous_zero _ _ _
  · rwa [hp.totalDegree h0]

theorem hom_dg (Φ : Circuit σ F) (hhom : Φ.IsHomogeneous) (w : Fin Φ.numNodes) :
    (Φ.nodeValue w).IsHomogeneous (dg Φ w) := by
  obtain ⟨k, hk⟩ := hhom w
  exact hom_tot hk

theorem list_prod_hom (L : List (MvPolynomial σ F)) (h : ∀ p ∈ L, ∃ k, p.IsHomogeneous k) :
    ∃ k, L.prod.IsHomogeneous k := by
  induction L with
  | nil => exact ⟨0, by simpa using MvPolynomial.isHomogeneous_one σ F⟩
  | cons a L ih =>
    obtain ⟨k1, hk1⟩ := h a (by simp)
    obtain ⟨k2, hk2⟩ := ih (fun p hp => h p (by simp [hp]))
    exact ⟨k1 + k2, by rw [List.prod_cons]; exact hk1.mul hk2⟩

theorem list_sum_finset_comm {α β M : Type*} [AddCommMonoid M] (L : List α) (s : Finset β)
    (f : α → β → M) :
    (L.map fun a => ∑ b ∈ s, f a b).sum = ∑ b ∈ s, (L.map fun a => f a b).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [ih, Finset.sum_add_distrib]

/-- the invariant on the coefficient polynomials -/
def Pr (Φ : Circuit σ F) (part : σ → ι) (w v : Fin Φ.numNodes) (b : MvPolynomial σ F) : Prop :=
  b = 0 ∨ (dg Φ v ≤ dg Φ w ∧ b.IsHomogeneous (dg Φ w - dg Φ v) ∧
    (Φ.IsSetMultilinear part → Tn Φ part v ⊆ Tn Φ part w ∧
      IsSetMultilinearOn part (Tn Φ part w \ Tn Φ part v) b))

theorem pr_zero (Φ : Circuit σ F) (part : σ → ι) (w v : Fin Φ.numNodes) : Pr Φ part w v 0 :=
  Or.inl rfl

theorem pr_add (Φ : Circuit σ F) (part : σ → ι) (w v : Fin Φ.numNodes) (a b : MvPolynomial σ F)
    (ha : Pr Φ part w v a) (hb : Pr Φ part w v b) : Pr Φ part w v (a + b) := by
  rcases ha with rfl | ⟨h1, h2, h3⟩
  · simpa using hb
  rcases hb with rfl | ⟨h1', h2', h3'⟩
  · rw [add_zero]; exact Or.inr ⟨h1, h2, h3⟩
  right
  refine ⟨h1, h2.add h2', fun hSM => ⟨(h3 hSM).1, sm_add part _ _ _ (h3 hSM).2 (h3' hSM).2⟩⟩

theorem pr_list_sum (Φ : Circuit σ F) (part : σ → ι) (w v : Fin Φ.numNodes)
    (L : List (MvPolynomial σ F)) (h : ∀ b ∈ L, Pr Φ part w v b) : Pr Φ part w v L.sum := by
  induction L with
  | nil => simpa using pr_zero Φ part w v
  | cons a L ih =>
    rw [List.sum_cons]
    exact pr_add Φ part w v _ _ (h a (by simp)) (ih fun b hb => h b (by simp [hb]))

theorem pr_trans (Φ : Circuit σ F) (part : σ → ι) (c w v : Fin Φ.numNodes) (b : MvPolynomial σ F)
    (hd : dg Φ c = dg Φ w) (hT : Φ.IsSetMultilinear part → Φ.nodeValue c ≠ 0 → Tn Φ part c = Tn Φ part w)
    (hc0 : Φ.nodeValue c ≠ 0) (h : Pr Φ part c v b) : Pr Φ part w v b := by
  rcases h with h | ⟨h1, h2, h3⟩
  · exact Or.inl h
  right
  rw [hd] at h1 h2
  refine ⟨h1, h2, fun hSM => ?_⟩
  have := h3 hSM
  rw [hT hSM hc0] at this
  exact this

theorem add_id (Φ : Circuit σ F) (part : σ → ι) (hhom : Φ.IsHomogeneous) (w : Fin Φ.numNodes)
    (cs : List (Fin Φ.numNodes)) (hg : Φ.gate w = .add cs) :
    Φ.nodeValue w = ((cs.filter fun c => decide (dg Φ w = dg Φ c ∧
      (Φ.IsSetMultilinear part → IsSetMultilinearOn part (Tn Φ part w) (Φ.nodeValue c)))).map
        Φ.nodeValue).sum := by
  classical
  have hval := nodeValue_add Φ w cs hg
  have h1 : Φ.nodeValue w = ((cs.filter fun c => decide (dg Φ w = dg Φ c)).map Φ.nodeValue).sum := by
    have := filter_sum (fun p => MvPolynomial.homogeneousComponent (dg Φ w) p)
      (fun a b => map_add _ a b) (map_zero _) Φ.nodeValue (fun c => dg Φ w = dg Φ c) cs (by
        intro c _
        rw [MvPolynomial.homogeneousComponent_of_mem (hom_dg Φ hhom c)]
        split_ifs <;> rfl)
    rw [← hval, MvPolynomial.homogeneousComponent_eq_self (hom_dg Φ hhom w)] at this
    convert this
  by_cases hSM : Φ.IsSetMultilinear part
  · have h2 := filter_sum (proj (MonoOK part (Tn Φ part w)))
      (proj_add _) (proj_zero _) Φ.nodeValue
      (fun c => IsSetMultilinearOn part (Tn Φ part w) (Φ.nodeValue c))
      (cs.filter fun c => decide (dg Φ w = dg Φ c)) (by
        intro c _
        exact proj_sm part _ _ _ (tn_spec Φ part hSM c))
    rw [← h1, proj_sm part _ _ _ (tn_spec Φ part hSM w), if_pos (tn_spec Φ part hSM w),
      List.filter_filter] at h2
    rw [h2]
    congr 2
    apply List.filter_congr
    intro c _
    simp [hSM, Bool.and_comm]
  · rw [h1]
    congr 2
    apply List.filter_congr
    intro c _
    simp [hSM]


theorem mul_sm (Φ : Circuit σ F) (part : σ → ι) (hSM : Φ.IsSetMultilinear part)
    (w : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes)) (hg : Φ.gate w = .mul cs)
    (hne : Φ.nodeValue w ≠ 0) (c0 : Fin Φ.numNodes) (hc0 : c0 ∈ cs) :
    Tn Φ part c0 ⊆ Tn Φ part w ∧
      IsSetMultilinearOn part (Tn Φ part w \ Tn Φ part c0)
        (((cs.erase c0).map Φ.nodeValue).prod) := by
  have hval := nodeValue_mul Φ w cs hg
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hne
  have hall : ∀ i, (if i ∈ Tn Φ part w then 1 else 0) =
      (if i ∈ Tn Φ part c0 then 1 else 0) +
      ((cs.erase c0).map fun a => if i ∈ Tn Φ part a then 1 else 0).sum := by
    intro i
    have h1 := vec_list_prod part Φ.nodeValue (Tn Φ part) cs
      (fun c _ => tn_spec Φ part hSM c) m (by rw [← hval]; exact hm) i
    have h2 := (sm_iff part _ _).1 (tn_spec Φ part hSM w) m hm i
    have hp := ((List.perm_cons_erase hc0).map fun a => if i ∈ Tn Φ part a then 1 else 0).sum_eq
    rw [List.map_cons, List.sum_cons] at hp
    rw [← h2, h1, hp]
  have hsub : Tn Φ part c0 ⊆ Tn Φ part w := by
    intro i hi
    have := hall i
    by_contra hn
    simp only [hi, hn, if_true, if_false] at this
    omega
  refine ⟨hsub, ?_⟩
  rw [sm_iff]
  intro m' hm' i
  have := vec_list_prod part Φ.nodeValue (Tn Φ part) (cs.erase c0)
      (fun c hc => tn_spec Φ part hSM c) m' hm' i
  rw [this]
  have h3 := hall i
  by_cases ha : i ∈ Tn Φ part w <;> by_cases hb : i ∈ Tn Φ part c0
  · simp only [ha, hb, if_true] at h3; simp [ha, hb]; omega
  · simp only [ha, hb, if_true, if_false] at h3; simp [ha, hb]; omega
  · exact absurd (hsub hb) ha
  · simp only [ha, hb, if_false] at h3; simp [ha, hb]; omega


theorem sm_one (part : σ → ι) : IsSetMultilinearOn part (∅ : Finset ι) (1 : MvPolynomial σ F) := by
  rw [sm_iff]
  intro m hm i
  simp [MvPolynomial.support_one] at hm
  subst hm
  simp [vec_zero]

theorem main_claim (Φ : Circuit σ F) (Δ : ℕ) (τ : ℕ → ℕ) (part : σ → ι)
    (h : Fin Φ.numNodes → ℕ) (hfn : Φ.IsHeightFn h) (hle : ∀ v, h v ≤ Δ)
    (hhom : Φ.IsHomogeneous) (hτ : MonotoneOn τ (Set.Iic Δ)) (hτ0 : τ 0 = 1) :
    ∀ w, Big Φ h τ w → ∃ B : Fin Φ.numNodes → MvPolynomial σ F,
      Φ.nodeValue w = ∑ v ∈ Cset Φ h τ, B v * Φ.nodeValue v ∧
      ∀ v ∈ Cset Φ h τ, Pr Φ part w v (B v) := by
  have hτ1 : ∀ j ≤ Δ, 1 ≤ τ j := fun j hj => by
    have := hτ (show 0 ∈ Set.Iic Δ from Nat.zero_le _) (show j ∈ Set.Iic Δ from hj) (Nat.zero_le j)
    omega
  intro w
  induction w using WellFoundedLT.induction with
  | _ w ih =>
  intro hbig
  choose! Bf hBf using ih
  obtain ⟨hne, hdeg⟩ := id hbig
  have hw1 : 1 ≤ τ (h w) := hτ1 _ (hle w)
  cases hg : Φ.gate w with
  | var x =>
    exfalso
    have hval := nodeValue_var Φ w x hg
    unfold dg at hdeg
    rw [hval, MvPolynomial.totalDegree_X] at hdeg
    omega
  | const a =>
    exfalso
    have hval := nodeValue_const Φ w a hg
    unfold dg at hdeg
    rw [hval, MvPolynomial.totalDegree_C] at hdeg
    omega
  | add cs =>
    have hhg := hfn w
    rw [hg] at hhg
    have hid := add_id Φ part hhom w cs hg
    set L := cs.filter fun c => decide (dg Φ w = dg Φ c ∧
      (Φ.IsSetMultilinear part → IsSetMultilinearOn part (Tn Φ part w) (Φ.nodeValue c))) with hLdef
    have hL : ∀ c ∈ L, c ∈ cs ∧ dg Φ w = dg Φ c ∧
        (Φ.IsSetMultilinear part → IsSetMultilinearOn part (Tn Φ part w) (Φ.nodeValue c)) := by
      intro c hc
      obtain ⟨h1, h2⟩ := List.mem_filter.1 hc
      have h3 := of_decide_eq_true h2
      exact ⟨h1, h3.1, h3.2⟩
    have hc0 : ∀ c ∈ L, Φ.nodeValue c ≠ 0 := by
      intro c hc h0
      have := (hL c hc).2.1
      unfold dg at this hdeg
      rw [h0, MvPolynomial.totalDegree_zero] at this
      omega
    have hlt : ∀ c ∈ L, c < w := fun c hc =>
      Φ.acyclic w c (by simp [hg, Gate.children, (hL c hc).1])
    have hbc : ∀ c ∈ L, Big Φ h τ c := by
      intro c hc
      refine ⟨hc0 c hc, ?_⟩
      have h1 := hτ (show h c ∈ Set.Iic Δ from hle c) (show h w ∈ Set.Iic Δ from hle w)
        (hhg c (hL c hc).1)
      have := (hL c hc).2.1
      omega
    refine ⟨fun v => (L.map fun c => Bf c v).sum, ?_, ?_⟩
    · calc Φ.nodeValue w = (L.map Φ.nodeValue).sum := hid
        _ = (L.map fun c => ∑ v ∈ Cset Φ h τ, Bf c v * Φ.nodeValue v).sum := by
          congr 1
          apply List.map_congr_left
          intro c hc
          exact (hBf c (hlt c hc) (hbc c hc)).1
        _ = ∑ v ∈ Cset Φ h τ, (L.map fun c => Bf c v * Φ.nodeValue v).sum :=
          list_sum_finset_comm _ _ _
        _ = ∑ v ∈ Cset Φ h τ, (L.map fun c => Bf c v).sum * Φ.nodeValue v := by
          apply Finset.sum_congr rfl
          intro v _
          rw [List.sum_map_mul_right]
    · intro v hv
      apply pr_list_sum
      intro b hb
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
      refine pr_trans Φ part c w v _ (hL c hc).2.1.symm ?_ (hc0 c hc)
        ((hBf c (hlt c hc) (hbc c hc)).2 v hv)
      intro hSM hne'
      exact sm_unique part _ _ _ hne' (tn_spec Φ part hSM c) ((hL c hc).2.2 hSM)
  | mul cs =>
    have hhg := hfn w
    rw [hg] at hhg
    have hval := nodeValue_mul Φ w cs hg
    by_cases hcrit : ∀ c ∈ cs, dg Φ c ≤ τ (h w - 1)
    · have hwC : w ∈ Cset Φ h τ := by
        simp only [Cset, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hbig, cs, hg, hcrit⟩
      refine ⟨fun v => if v = w then 1 else 0, ?_, ?_⟩
      · simp [ite_mul, hwC]
      · intro v hv
        by_cases hvw : v = w
        · subst hvw
          right
          refine ⟨le_refl _, ?_, fun _ => ⟨subset_rfl, ?_⟩⟩
          · simpa using MvPolynomial.isHomogeneous_one σ F
          · simpa using sm_one part
        · left; simp [hvw]
    · push Not at hcrit
      obtain ⟨c0, hc0, hc0d⟩ := hcrit
      have hcne : ∀ c ∈ cs, Φ.nodeValue c ≠ 0 := by
        intro c hc h0; apply hne; rw [hval]
        exact List.prod_eq_zero (List.mem_map.2 ⟨c, hc, h0⟩)
      have hlt : c0 < w := Φ.acyclic w c0 (by simp [hg, Gate.children, hc0])
      have hbig0 : Big Φ h τ c0 := by
        refine ⟨hcne c0 hc0, ?_⟩
        have h1 : h c0 ≤ h w - 1 := by
          have : h c0 + 1 ≤ h w := hhg.2 c0 hc0
          omega
        have := hτ (show h c0 ∈ Set.Iic Δ from hle c0)
          (Set.mem_Iic.2 (by have := hle w; omega)) h1
        omega
      obtain ⟨hB1, hB2⟩ := hBf c0 hlt hbig0
      have hsplit : Φ.nodeValue w =
          Φ.nodeValue c0 * (((cs.erase c0).map Φ.nodeValue).prod) := by
        rw [hval]
        have := ((List.perm_cons_erase hc0).map Φ.nodeValue).prod_eq
        rw [this, List.map_cons, List.prod_cons]
      have hOne : ((cs.erase c0).map Φ.nodeValue).prod ≠ 0 := by
        intro h0
        obtain ⟨c, hc, h0⟩ := List.mem_map.1 (List.prod_eq_zero_iff.1 h0)
        exact hcne c (List.mem_of_mem_erase hc) h0
      obtain ⟨k, hk⟩ := list_prod_hom ((cs.erase c0).map Φ.nodeValue) (by
        intro p hp
        obtain ⟨c, _, rfl⟩ := List.mem_map.1 hp
        exact ⟨dg Φ c, hom_dg Φ hhom c⟩)
      have hOhom := hom_tot hk
      have hdw : dg Φ w = dg Φ c0 + (((cs.erase c0).map Φ.nodeValue).prod).totalDegree := by
        unfold dg
        rw [hsplit, MvPolynomial.totalDegree_mul_of_isDomain (hcne c0 hc0) hOne]
      refine ⟨fun v => Bf c0 v * ((cs.erase c0).map Φ.nodeValue).prod, ?_, ?_⟩
      · rw [hsplit, hB1, Finset.sum_mul]
        exact Finset.sum_congr rfl fun v _ => by ring
      · intro v hv
        rcases hB2 v hv with h0 | ⟨hd1, hd2, hd3⟩
        · left; simp [h0]
        · right
          refine ⟨by omega, ?_, fun hSM => ?_⟩
          · have := hd2.mul hOhom
            have e : dg Φ c0 - dg Φ v + (((cs.erase c0).map Φ.nodeValue).prod).totalDegree
                = dg Φ w - dg Φ v := by omega
            rwa [e] at this
          · obtain ⟨hs1, hs2⟩ := hd3 hSM
            obtain ⟨hc1, hc2⟩ := mul_sm Φ part hSM w cs hg hne c0 hc0
            refine ⟨hs1.trans hc1, ?_⟩
            have hd : Disjoint (Tn Φ part c0 \ Tn Φ part v) (Tn Φ part w \ Tn Φ part c0) :=
              Finset.disjoint_left.2 fun i h1 h2 =>
                (Finset.mem_sdiff.1 h2).2 (Finset.mem_sdiff.1 h1).1
            have := sm_mul part _ _ _ _ hs2 hc2 hd
            have e : (Tn Φ part c0 \ Tn Φ part v) ∪ (Tn Φ part w \ Tn Φ part c0) =
                Tn Φ part w \ Tn Φ part v := by
              ext i
              simp only [Finset.mem_union, Finset.mem_sdiff]
              have a := @hs1 i
              have b := @hc1 i
              tauto
            rwa [e] at this


theorem kids_sm (Φ : Circuit σ F) (part : σ → ι) (hSM : Φ.IsSetMultilinear part)
    (w : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes)) (hg : Φ.gate w = .mul cs)
    (hne : Φ.nodeValue w ≠ 0) (i : ι) :
    (if i ∈ Tn Φ part w then 1 else 0) =
      (cs.map fun a => if i ∈ Tn Φ part a then 1 else 0).sum := by
  have hval := nodeValue_mul Φ w cs hg
  obtain ⟨m, hm⟩ := MvPolynomial.support_nonempty.2 hne
  have h1 := vec_list_prod part Φ.nodeValue (Tn Φ part) cs
    (fun c _ => tn_spec Φ part hSM c) m (by rw [← hval]; exact hm) i
  have h2 := (sm_iff part _ _).1 (tn_spec Φ part hSM w) m hm i
  rw [← h2, h1]

theorem sum_two {α : Type*} (f : α → ℕ) (l : List α) (a b : ℕ) (ha : a < l.length)
    (hb : b < l.length) (hab : a ≠ b) : f l[a] + f l[b] ≤ (l.map f).sum := by
  induction l generalizing a b with
  | nil => simp at ha
  | cons x l ih =>
    rw [List.map_cons, List.sum_cons]
    have single : ∀ k (hk : k < l.length), f l[k] ≤ (l.map f).sum := by
      intro k hk
      exact List.single_le_sum (l := l.map f) (fun _ _ => Nat.zero_le _) _
        (List.mem_map.2 ⟨l[k], List.getElem_mem hk, rfl⟩)
    cases a with
    | zero =>
      cases b with
      | zero => exact absurd rfl hab
      | succ b => simpa using single b (by simpa using hb)
    | succ a =>
      cases b with
      | zero => simpa [add_comm] using single a (by simpa using ha)
      | succ b =>
        have := ih a b (by simpa using ha) (by simpa using hb) (by omega)
        simp only [List.getElem_cons_succ]
        omega


theorem tau_part (Φ : Circuit σ F) (Δ : ℕ) (r : ℕ → ℕ∞) (τ : ℕ → ℕ)
    (h : Fin Φ.numNodes → ℕ) (hfn : Φ.IsHeightFn h) (hle : ∀ v, h v ≤ Δ)
    (hrr : ∀ v cs, Φ.gate v = .mul cs → (cs.length : ℕ∞) ≤ r (h v))
    (v : Fin Φ.numNodes) (hv : Crit Φ h τ v) (b : MvPolynomial σ F) :
    IsTauSProduct τ (tauS Δ r τ) (b :: ((Φ.gate v).children.map Φ.nodeValue)) := by
  obtain ⟨⟨hne, hdeg⟩, cs, hg, hsmall⟩ := hv
  have hval := nodeValue_mul Φ v cs hg
  have hch : (Φ.gate v).children = cs := by rw [hg]; rfl
  rw [hch]
  have hhg := hfn v
  rw [hg] at hhg
  have h1 : 1 ≤ h v := hhg.1
  have hsum : (Φ.nodeValue v).totalDegree ≤ cs.length * τ (h v - 1) := by
    rw [hval]
    refine (MvPolynomial.totalDegree_list_prod _).trans ?_
    rw [List.map_map]
    have := List.sum_le_card_nsmul ((cs.map (MvPolynomial.totalDegree ∘ Φ.nodeValue)))
      (τ (h v - 1)) (by
        intro x hx
        obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
        exact hsmall c hc)
    simpa using this
  refine ⟨h v, ?_, h1, (Finset.univ : Finset (Fin (cs.map Φ.nodeValue).length)).image Fin.succ,
    ?_, ?_⟩
  · simp only [tauS, Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨h1, hle v⟩, ?_⟩
    have hlt : τ (h v) < cs.length * τ (h v - 1) := lt_of_lt_of_le hdeg hsum
    have hc : ((τ (h v) : ℕ) : ℕ∞) < ((cs.length * τ (h v - 1) : ℕ) : ℕ∞) := by exact_mod_cast hlt
    refine lt_of_lt_of_le hc ?_
    push_cast
    exact mul_le_mul' (hrr v cs hg) le_rfl
  · have e : ∏ j ∈ (Finset.univ : Finset (Fin (cs.map Φ.nodeValue).length)).image Fin.succ,
        (b :: cs.map Φ.nodeValue).get j = (cs.map Φ.nodeValue).prod := by
      rw [Finset.prod_image (fun a _ b _ hab => Fin.succ_injective _ hab)]
      simpa using Fin.prod_univ_getElem (cs.map Φ.nodeValue)
    erw [e, ← hval]
    exact hdeg
  · intro j hj
    obtain ⟨j', _, rfl⟩ := Finset.mem_image.1 hj
    obtain ⟨c, hc, hce⟩ := List.mem_map.1 (List.get_mem (cs.map Φ.nodeValue) j')
    show ((cs.map Φ.nodeValue).get j').totalDegree ≤ τ (h v - 1)
    rw [← hce]
    exact hsmall c hc


theorem prod_sm (Φ : Circuit σ F) (part : σ → ι) (hSM : Φ.IsSetMultilinear part)
    (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes)) (hg : Φ.gate v = .mul cs)
    (hne : Φ.nodeValue v ≠ 0) (T : Finset ι) (hsub : Tn Φ part v ⊆ T) (b : MvPolynomial σ F)
    (hb : IsSetMultilinearOn part (T \ Tn Φ part v) b) :
    IsSetMultilinearProduct part T (b :: cs.map Φ.nodeValue) := by
  have hkids := kids_sm Φ part hSM v cs hg hne
  have hmem_sub : ∀ k (hk : k < cs.length), Tn Φ part cs[k] ⊆ Tn Φ part v := by
    intro k hk i hi
    have h1 := hkids i
    have h2 : (if i ∈ Tn Φ part cs[k] then 1 else 0) ≤
        (cs.map fun a => if i ∈ Tn Φ part a then 1 else 0).sum :=
      List.single_le_sum (l := cs.map fun a => if i ∈ Tn Φ part a then 1 else 0)
        (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨cs[k], List.getElem_mem hk, rfl⟩)
    by_contra hn
    simp only [hi, hn, if_true, if_false] at h1 h2
    omega
  have hdis : ∀ k k' (hk : k < cs.length) (hk' : k' < cs.length), k ≠ k' →
      Disjoint (Tn Φ part cs[k]) (Tn Φ part cs[k']) := by
    intro k k' hk hk' hkk
    rw [Finset.disjoint_left]
    intro i h1 h2
    have := sum_two (fun a => if i ∈ Tn Φ part a then 1 else 0) cs k k' hk hk' hkk
    have h3 := hkids i
    simp only [h1, h2, if_true] at this
    split_ifs at h3 <;> omega
  have hcover : ∀ i ∈ Tn Φ part v, ∃ k, ∃ hk : k < cs.length, i ∈ Tn Φ part cs[k] := by
    intro i hi
    have h1 := hkids i
    rw [if_pos hi] at h1
    by_contra hn
    push Not at hn
    have : (cs.map fun a => if i ∈ Tn Φ part a then 1 else 0).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hx
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.1 hc
      simp [hn k hk]
    omega
  refine ⟨fun j => if j.val = 0 then T \ Tn Φ part v else Tn Φ part (cs.getD (j.val - 1) v),
    ?_, ?_, ?_⟩
  · intro j
    rcases j with ⟨k, hk⟩
    cases k with
    | zero => simpa using hb
    | succ k =>
      have hk' : k < cs.length := by simp at hk; omega
      have e : (b :: cs.map Φ.nodeValue).get ⟨k + 1, hk⟩ = Φ.nodeValue cs[k] := by simp
      rw [e]
      simpa [hk'] using tn_spec Φ part hSM cs[k]
  · intro j j' hjj
    rcases j with ⟨k, hk⟩
    rcases j' with ⟨k', hk'⟩
    have hl : (b :: cs.map Φ.nodeValue).length = cs.length + 1 := by simp
    cases k with
    | zero =>
      cases k' with
      | zero => exact absurd rfl hjj
      | succ k' =>
        have hk2 : k' < cs.length := by omega
        simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ hk2]
        exact Finset.disjoint_left.2 fun i h1 h2 =>
          (Finset.mem_sdiff.1 h1).2 (hmem_sub k' hk2 h2)
    | succ k =>
      have hk1 : k < cs.length := by omega
      cases k' with
      | zero =>
        simp only [Nat.succ_ne_zero, if_false, if_true, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ hk1]
        exact Finset.disjoint_left.2 fun i h1 h2 =>
          (Finset.mem_sdiff.1 h2).2 (hmem_sub k hk1 h1)
      | succ k' =>
        have hk2 : k' < cs.length := by omega
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ hk1, List.getD_eq_getElem _ _ hk2]
        apply hdis k k' hk1 hk2
        intro e
        apply hjj
        subst e
        rfl
  · ext i
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨k, hk⟩, hi⟩
      have hl : (b :: cs.map Φ.nodeValue).length = cs.length + 1 := by simp
      cases k with
      | zero =>
        simp only [if_true] at hi
        exact (Finset.mem_sdiff.1 hi).1
      | succ k =>
        have hk1 : k < cs.length := by omega
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel] at hi
        rw [List.getD_eq_getElem _ _ hk1] at hi
        exact hsub (hmem_sub k hk1 hi)
    · intro hi
      by_cases hv : i ∈ Tn Φ part v
      · obtain ⟨k, hk, hik⟩ := hcover i hv
        refine ⟨⟨k + 1, by simp; omega⟩, ?_⟩
        simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
        rw [List.getD_eq_getElem _ _ hk]
        exact hik
      · refine ⟨⟨0, by simp⟩, ?_⟩
        simp [hi, hv]

end Main

end SetMultCost.Dev.L42

namespace SetMultCost

open Dev.L42 in
theorem chk_lemma_4_2 {σ F ι : Type*} [Field F] [DecidableEq ι] (r : ℕ → ℕ∞) (Δ d : ℕ) (τ : ℕ → ℕ)
    (Φ : Circuit σ F) (hr : Φ.IsRestricted Δ r) (hhom : Φ.IsHomogeneous)
    (hdeg : Φ.value.IsHomogeneous d) (hτ : MonotoneOn τ (Set.Iic Δ)) (hτd : τ Δ < d) (hτ0 : τ 0 = 1)
    (part : σ → ι) (T : Finset ι) :
    ∃ Gs : List (List (MvPolynomial σ F)),
      Gs.length ≤ Φ.size ∧ Φ.value = (Gs.map List.prod).sum ∧
      ∀ G ∈ Gs, IsTauSProduct τ (tauS Δ r τ) G ∧
        (∀ g ∈ G, ∃ k : ℕ, g.IsHomogeneous k) ∧
        (Φ.IsSetMultilinear part → IsSetMultilinearOn part T Φ.value →
          IsSetMultilinearProduct part T G) := by
  classical
  obtain ⟨h, hfn, hle, hrr⟩ := hr
  by_cases hv : Φ.value = 0
  · exact ⟨[], by simp, by simp [hv], by simp⟩
  have hbigroot : Big Φ h τ Φ.root := by
    refine ⟨hv, ?_⟩
    have hd : (Φ.nodeValue Φ.root).totalDegree = d := hdeg.totalDegree hv
    have := hτ (Set.mem_Iic.2 (hle Φ.root)) (Set.mem_Iic.2 le_rfl) (hle Φ.root)
    unfold dg
    omega
  obtain ⟨B, hB1, hB2⟩ := main_claim Φ Δ τ part h hfn hle hhom hτ hτ0 Φ.root hbigroot
  have hcrit : ∀ v ∈ Cset Φ h τ, Crit Φ h τ v := by
    intro v hv
    simpa [Cset] using hv
  have hkids : ∀ v ∈ Cset Φ h τ, ∃ cs, Φ.gate v = .mul cs ∧ (Φ.gate v).children = cs ∧
      Φ.nodeValue v = (cs.map Φ.nodeValue).prod := by
    intro v hv
    obtain ⟨_, cs, hg, _⟩ := hcrit v hv
    exact ⟨cs, hg, by rw [hg]; rfl, nodeValue_mul Φ v cs hg⟩
  refine ⟨((Cset Φ h τ).filter fun v => B v ≠ 0).toList.map
    fun v => B v :: ((Φ.gate v).children.map Φ.nodeValue), ?_, ?_, ?_⟩
  · rw [List.length_map, Finset.length_toList]
    calc ((Cset Φ h τ).filter fun v => B v ≠ 0).card
        = ∑ v ∈ ((Cset Φ h τ).filter fun v => B v ≠ 0), 1 := by simp
      _ ≤ ∑ v ∈ ((Cset Φ h τ).filter fun v => B v ≠ 0), (Φ.gate v).children.length := by
          apply Finset.sum_le_sum
          intro v hvm
          have hvC := (Finset.mem_filter.1 hvm).1
          obtain ⟨cs, hg, hch, hval⟩ := hkids v hvC
          obtain ⟨⟨_, hdg⟩, _⟩ := hcrit v hvC
          rw [hch]
          rcases cs with _ | ⟨c, cs'⟩
          · exfalso
            unfold dg at hdg
            rw [hval] at hdg
            simp at hdg
          · simp
      _ ≤ Φ.size := by
          unfold Circuit.size
          exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  · calc Φ.value = ∑ v ∈ Cset Φ h τ, B v * Φ.nodeValue v := hB1
      _ = ∑ v ∈ ((Cset Φ h τ).filter fun v => B v ≠ 0), B v * Φ.nodeValue v := by
          symm
          apply Finset.sum_filter_of_ne
          intro v _ hne
          exact left_ne_zero_of_mul hne
      _ = (((Cset Φ h τ).filter fun v => B v ≠ 0).toList.map
            fun v => B v * Φ.nodeValue v).sum := (Finset.sum_map_toList _ _).symm
      _ = _ := by
          rw [List.map_map]
          congr 1
          apply List.map_congr_left
          intro v hvm
          have hvC := (Finset.mem_filter.1 (Finset.mem_toList.1 hvm)).1
          obtain ⟨cs, hg, hch, hval⟩ := hkids v hvC
          simp only [Function.comp, List.prod_cons, hch]
          rw [← hval]
  · intro G hG
    obtain ⟨v, hvm, rfl⟩ := List.mem_map.1 hG
    have hvm' := Finset.mem_filter.1 (Finset.mem_toList.1 hvm)
    have hvC := hvm'.1
    have hBv : B v ≠ 0 := hvm'.2
    have hcv := hcrit v hvC
    obtain ⟨cs, hg, hch, hval⟩ := hkids v hvC
    have hPr : Pr Φ part Φ.root v (B v) := hB2 v hvC
    have hPr' := hPr.resolve_left hBv
    refine ⟨tau_part Φ Δ r τ h hfn hle hrr v hcv (B v), ?_, ?_⟩
    · intro g hg'
      rw [hch] at hg'
      rcases List.mem_cons.1 hg' with rfl | hg''
      · exact ⟨_, hPr'.2.1⟩
      · obtain ⟨c, _, rfl⟩ := List.mem_map.1 hg''
        exact ⟨_, hom_dg Φ hhom c⟩
    · intro hSMc hTT
      obtain ⟨_, _, hs⟩ := hPr'
      obtain ⟨hs1, hs2⟩ := hs hSMc
      have eT : Tn Φ part Φ.root = T :=
        sm_unique part _ _ _ hv (tn_spec Φ part hSMc Φ.root) hTT
      rw [eT] at hs1 hs2
      rw [hch]
      exact prod_sm Φ part hSMc v cs hg hcv.1.1 T hs1 (B v) hs2

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_lemma_4_2 := @SetMultCost.chk_lemma_4_2
