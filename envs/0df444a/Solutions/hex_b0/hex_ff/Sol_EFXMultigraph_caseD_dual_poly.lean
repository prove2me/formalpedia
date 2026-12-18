-- Prove2me | solution 1 for EFXMultigraph.caseD_dual_poly
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:11:52.348908+00:00
-- url     : https://prove2.me/submissions/a91195fb-a997-42c0-b988-9f11b29cebd9

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases
import Definitions.hex_32.hex_4f.Def_EFXMultigraph_CaseDProps
import Definitions.hex_d8.hex_ba.Def_EFXMultigraph_CaseDDual
import Definitions.hex_ff.hex_33.Def_EFXMultigraph_OracleLib
import Theorems.hex_86.hex_a6.Thm_EFXMultigraph_choose_poly
import Theorems.hex_ba.hex_d0.Thm_EFXMultigraph_observation_E_3
import Theorems.hex_89.hex_fa.Thm_EFXMultigraph_lemma_7_6
import Theorems.hex_f9.hex_25.Thm_EFXMultigraph_lemma_E_1

set_option autoImplicit false

open Classical

namespace EFXMultigraph.EC

open EFXMultigraph

variable {n m : ℕ}

lemma mem_Eij {Γ : Multigraph n m} {i j : Fin n} {g : Fin m} :
    g ∈ Γ.Eij i j ↔ Γ.ends g = s(i, j) := by
  simp [Multigraph.Eij]

lemma Eij_disj {Γ : Multigraph n m} {x y x' y' : Fin n} (h : s(x, y) ≠ s(x', y')) :
    Γ.Eij x y ∩ Γ.Eij x' y' = ∅ := by
  ext g
  simp only [Finset.mem_inter, mem_Eij, Finset.notMem_empty, iff_false, not_and]
  intro h1 h2; exact h (h1.symm.trans h2)

lemma a_sub {I : MultigraphInstance n m} (U : UnitBundles I) (i j : Fin n) :
    U.a i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_left

lemma b_sub {I : MultigraphInstance n m} (U : UnitBundles I) (i j : Fin n) :
    U.b i j ⊆ I.graph.Eij i j := by
  rw [← U.cover i j]; exact Finset.subset_union_right

lemma inter_empty_of_sub {A E F : Finset (Fin m)} (hA : A ⊆ E) (h : E ∩ F = ∅) : A ∩ F = ∅ := by
  ext g; simp only [Finset.mem_inter, Finset.notMem_empty, iff_false, not_and]
  intro hg hF
  have : g ∈ E ∩ F := Finset.mem_inter.2 ⟨hA hg, hF⟩
  rw [h] at this; simp at this

/-- `a_{i,u} ⊆ A_i(X)` whenever neither `X_i` nor `X_u` meets `E_{i,u}`. -/
lemma a_sub_Aset {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i u : Fin n)
    (hne : u ≠ i) (hi : X i ∩ I.graph.Eij i u = ∅) (hu : X u ∩ I.graph.Eij i u = ∅) :
    U.a i u ⊆ Aset U X i := by
  unfold Aset
  refine Finset.Subset.trans ?_ Finset.subset_union_left
  exact Finset.subset_biUnion_of_mem (fun j => U.a i j) (by simp [hne, hi, hu])

/-- `E_{i,u} \ X_u ⊆ A_i(X)` whenever `X_i` misses and `X_u` meets `E_{i,u}`. -/
lemma E_diff_sub_Aset {I : MultigraphInstance n m} (U : UnitBundles I) (X : Alloc n m) (i u : Fin n)
    (hne : u ≠ i) (hi : X i ∩ I.graph.Eij i u = ∅) (hu : (X u ∩ I.graph.Eij i u).Nonempty) :
    I.graph.Eij i u \ X u ⊆ Aset U X i := by
  unfold Aset
  refine Finset.Subset.trans ?_ Finset.subset_union_right
  exact Finset.subset_biUnion_of_mem (fun j => I.graph.Eij i j \ X j) (by simp [hne, hi, hu])


lemma own_disj {Γ : Multigraph n m} {Y : Finset (Fin m)} {u w x : Fin n}
    (hsub : Y ⊆ Γ.Eij u w) (hwx : w ≠ x) : Y ∩ Γ.Eij u x = ∅ ∧ Y ∩ Γ.Eij x u = ∅ := by
  have hs : s(u, w) ≠ s(u, x) := by
    intro h
    rcases Sym2.eq_iff.1 h with ⟨_, h2⟩ | ⟨h1, h2⟩
    · exact hwx h2
    · exact hwx (h2.trans h1)
  have h1 := inter_empty_of_sub hsub (Eij_disj hs)
  refine ⟨h1, ?_⟩
  have hc : Γ.Eij x u = Γ.Eij u x := by
    ext g; simp only [mem_Eij, Sym2.eq_swap]
  rw [hc]; exact h1

lemma Eij_comm' (Γ : Multigraph n m) (i j : Fin n) : Γ.Eij i j = Γ.Eij j i := by
  ext g; simp only [mem_Eij, Sym2.eq_swap]

/-- The agents `r 0, …, r (l-1), p` as one list indexed by `Fin (l+1)`. -/
noncomputable def snocR {l : ℕ} (r : Fin l → Fin n) (p : Fin n) : Fin (l + 1) → Fin n :=
  fun i => if h : i.val < l then r ⟨i.val, h⟩ else p

lemma snocR_lt {l : ℕ} (r : Fin l → Fin n) (p : Fin n) (j : Fin l) :
    snocR r p ⟨j.val, by omega⟩ = r j := by
  simp [snocR, j.isLt]

lemma snocR_last {l : ℕ} (r : Fin l → Fin n) (p : Fin n) : snocR r p (Fin.last l) = p := by
  simp [snocR]

lemma snocR_cases {l : ℕ} (r : Fin l → Fin n) (p : Fin n) (i : Fin (l + 1)) :
    (∃ j : Fin l, snocR r p i = r j ∧ i.val = j.val) ∨ (snocR r p i = p ∧ i = Fin.last l) := by
  by_cases h : i.val < l
  · exact Or.inl ⟨⟨i.val, h⟩, by simp [snocR, h], rfl⟩
  · right
    refine ⟨by simp [snocR, h], ?_⟩
    ext; simp; omega

/-- **Inclusion for `r_j`** (Corollary E.6, third item): after Update D,
`b_{q,r_j} ∪ ⋃_{u ≠ r_j, q} a_{r_j,u} ⊆ b_{q,r_j} ∪ A_{r_j}(X̂)`. -/
lemma incl_r {I : MultigraphInstance n m} (U : UnitBundles I) (Xh : Alloc n m) (qk rj : Fin n)
    (hXrj : Xh rj = U.a rj qk)
    (hother : ∀ u, u ≠ rj → u ≠ qk → Xh u ∩ I.graph.Eij rj u = ∅) :
    U.b qk rj ∪ (Finset.univ.filter fun u => u ≠ rj ∧ u ≠ qk).biUnion (U.a rj) ⊆
      U.b qk rj ∪ Aset U Xh rj := by
  refine Finset.union_subset_union (le_refl _) ?_
  refine Finset.biUnion_subset.2 fun u hu => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
  refine a_sub_Aset U Xh rj u hu.1 ?_ (hother u hu.1 hu.2)
  rw [hXrj]
  exact (own_disj (a_sub U rj qk) (Ne.symm hu.2)).1

/-- **Inclusion for `p`** (Corollary E.6, fourth item): after Update D,
`b_{q,p} ∪ ⋃_j a_{p,r_j} ∪ ⋃_{i ∈ [d]} b_{q_i,p} ⊆ b_{q,p} ∪ A_p(X̂)`. -/
lemma incl_p {I : MultigraphInstance n m} (U : UnitBundles I) (X Xh : Alloc n m) (p qk : Fin n)
    {d l : ℕ} (q : Fin d → Fin n) (r : Fin l → Fin n)
    (hXp : Xh p ⊆ I.graph.Eij p qk)
    (hrp : ∀ j, r j ≠ p) (hrq : ∀ j, r j ≠ qk) (hqp : ∀ i, q i ≠ p) (hqq : ∀ i, q i ≠ qk)
    (hpq : p ≠ qk)
    (hXr : ∀ j, Xh (r j) ⊆ I.graph.Eij (r j) qk)
    (hXq : ∀ i, Xh (q i) = U.a (q i) p)
    (hres : ∀ i, I.v p (X p) < I.v p (U.a p (q i))) :
    U.b qk p ∪ (Finset.univ : Finset (Fin l)).biUnion (fun j => U.a p (r j)) ∪
        (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i) p) ⊆
      U.b qk p ∪ Aset U Xh p := by
  refine Finset.union_subset (Finset.union_subset Finset.subset_union_left ?_) ?_
  · refine Finset.biUnion_subset.2 fun j _ => Finset.Subset.trans ?_ Finset.subset_union_right
    refine a_sub_Aset U Xh p (r j) (hrp j) (own_disj hXp (Ne.symm (hrq j))).1 ?_
    exact (own_disj (hXr j) (Ne.symm hpq)).2
  · refine Finset.biUnion_subset.2 fun i _ => Finset.Subset.trans ?_ Finset.subset_union_right
    set u := q i with hu
    have hpE : Xh p ∩ I.graph.Eij p u = ∅ := (own_disj hXp (Ne.symm (hqq i))).1
    have hcomm := Eij_comm' I.graph u p
    by_cases hne : (Xh u ∩ I.graph.Eij p u).Nonempty
    · refine Finset.Subset.trans ?_ (E_diff_sub_Aset U Xh p u (hqp i) hpE hne)
      intro g hg
      rw [Finset.mem_sdiff]
      refine ⟨?_, ?_⟩
      · rw [← hcomm]; exact b_sub U u p hg
      · rw [hXq i]; intro ha
        exact Finset.disjoint_left.1 (U.disjoint u p) ha hg
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      refine Finset.Subset.trans ?_ (a_sub_Aset U Xh p u (hqp i) hpE hne)
      -- `a_{u,p} = ∅`, so `b_{u,p} = E_{u,p}`; feasibility forces `a_{p,u} = E_{p,u}`
      have haE : U.a u p = ∅ := by
        rw [hXq i] at hne
        have h1 : U.a u p ⊆ I.graph.Eij p u := by rw [← hcomm]; exact a_sub U u p
        ext g; simp only [Finset.notMem_empty, iff_false]
        intro hg
        have : g ∈ U.a u p ∩ I.graph.Eij p u := Finset.mem_inter.2 ⟨hg, h1 hg⟩
        rw [hne] at this; simp at this
      have hbE : U.b u p = I.graph.Eij u p := by
        rw [← U.cover u p, haE, Finset.empty_union]
      intro g hg
      by_contra hga
      have hfeas := (U.feasible u p).1
      apply hfeas
      refine ⟨g, hg, ?_⟩
      have hsub : U.a p u ⊆ (U.b u p).erase g := by
        intro x hx
        rw [Finset.mem_erase]
        refine ⟨fun h => hga (h ▸ hx), ?_⟩
        rw [hbE, hcomm]; exact a_sub U p u hx
      have h1 := I.mono p _ _ hsub
      have h2 := I.mono p (U.a u p) (X p) (by rw [haE]; exact Finset.empty_subset _)
      have h3 := hres i
      rw [← hu] at h3
      linarith

/-- **Corollary E.6, dual half.** After Update D, `X̂` is in main case B, or it is in main case D
with root `q = q_k` resenting `r_1, …, r_ℓ, p` and the conclusion of Lemma E.1 fails for `X̂`
whenever one of the dual inequalities fails. -/
lemma key {I : MultigraphInstance n m} (hI : I.Cancelable) (U : UnitBundles I) (X : Alloc n m)
    (hD : InMainCaseD U X) (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
    (r : Fin l → Fin n) (hs : CaseDSetup U X p d q l r) (hl : 1 ≤ l)
    (hE5 : CaseDE5Prop U X p d q l r) (hdual : ¬ CaseDDualExplicit U p d q l r)
    (Xh : Alloc n m) (hU : UpdateDResult U X p (q (Fin.last d)) Xh) :
    InMainCaseB U Xh ∨ (InMainCaseD U Xh ∧ ∃ (p' : Fin n) (d' : ℕ) (q' : Fin (d' + 1) → Fin n)
      (l' : ℕ) (r' : Fin l' → Fin n), CaseDSetup U Xh p' d' q' l' r' ∧
        ¬ ∀ i : Fin (d' + 1), 1 ≤ i.val →
          I.v (q' i) (U.b p' (q' i) ∪ Aset U Xh (q' i)) ≤ I.v (q' i) (U.a (q' i) p')) := by
  obtain ⟨hqinj, hrinj, hqp, hrp, hqr, hcov, hres, hmonq, hmonr⟩ := hs
  obtain ⟨hS, honly, hwm, hqi⟩ := observation_E_3 I hI U X hD.1 p d q l r
    ⟨hqinj, hrinj, hqp, hrp, hqr, hcov, hres, hmonq, hmonr⟩ Xh hU
  obtain ⟨hrj, hqkp⟩ := hE5.2 Xh hU
  have hpq : p ≠ q (Fin.last d) := (hqp _).symm
  have hbasic : ∀ i j, Resents U X i j → X j = U.a j i := hD.1.1.1.2.2.2
  have hXq : ∀ i, X (q i) = U.a (q i) p := fun i => hbasic p (q i) ((hres p (q i)).2 ⟨rfl, i, rfl⟩)
  have hXr : ∀ j, X (r j) = U.a (r j) (q (Fin.last d)) := fun j => hE5.1 (r j) (by
      rintro ⟨u, hu⟩
      obtain ⟨_, i, hi⟩ := (hres u (r j)).1 hu
      exact hqr i j hi.symm) (hrp j)
  obtain ⟨B, _, hXh⟩ := hU
  have hXhp : Xh p = U.a p (q (Fin.last d)) := by
    rw [hXh]; simp [updateDAssign, hpq]
  have hXhx : ∀ x, x ≠ p → x ≠ q (Fin.last d) → Xh x = X x := by
    intro x hxp hxq; rw [hXh]; simp [updateDAssign, hxp, hxq]
  have hXhq : ∀ i, i ≠ Fin.last d → Xh (q i) = U.a (q i) p := by
    intro i hi; rw [hXhx _ (hqp i) (fun h => hi (hqinj h)), hXq]
  have hXhr : ∀ j, Xh (r j) = U.a (r j) (q (Fin.last d)) := fun j => by
    rw [hXhx _ (hrp j) (fun h => hqr _ j h.symm), hXr]
  have hresh : ∀ x y, Resents U Xh x y → x = q (Fin.last d) := by
    intro x y h; by_contra hx; exact honly x hx y h
  have hnA : ¬ CondA U Xh := by
    rintro ⟨i, j, k, l', hnd, hki, hlj, -⟩
    have := (hresh _ _ hki).trans (hresh _ _ hlj).symm
    subst this; simp at hnd
  have hnC : ¬ CondC U Xh := by
    rintro ⟨i, j, k, l', hnd, hki, hlj, -⟩
    have := (hresh _ _ hki).trans (hresh _ _ hlj).symm
    subst this; simp at hnd
  have hcD : CondD U Xh := by
    rintro p1 p2 ⟨x, hx⟩ ⟨y, hy⟩
    exact (hresh _ _ hx).trans (hresh _ _ hy).symm
  by_cases hB : CondB U Xh
  · exact Or.inl ⟨hS, hnA, hB⟩
  right
  refine ⟨⟨hS, hnA, hB, hnC, hcD⟩, q (Fin.last d), l, snocR r p, d, fun i => q i.castSucc,
    ⟨?inj1, ?inj2, ?ne1, ?ne2, ?ne3, ?cov, ?res, ?mon1, ?mon2⟩, ?ineq⟩
  case inj1 =>
    intro a b h
    rcases snocR_cases r p a with ⟨ja, ha, hav⟩ | ⟨ha, hal⟩ <;>
      rcases snocR_cases r p b with ⟨jb, hb, hbv⟩ | ⟨hb, hbl⟩
    · rw [ha, hb] at h
      have := hrinj h
      ext; rw [hav, hbv, this]
    · rw [ha, hb] at h; exact absurd h (hrp ja)
    · rw [ha, hb] at h; exact absurd h.symm (hrp jb)
    · rw [hal, hbl]
  case inj2 =>
    intro a b h; exact Fin.castSucc_injective _ (hqinj h)
  case ne1 =>
    intro i
    rcases snocR_cases r p i with ⟨j, h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact fun e => hqr _ j e.symm
    · exact hpq
  case ne2 =>
    intro j h; exact (Fin.castSucc_lt_last j).ne (hqinj h)
  case ne3 =>
    intro i j
    rcases snocR_cases r p i with ⟨j', h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact fun e => hqr _ _ e.symm
    · exact (hqp _).symm
  case cov =>
    intro x
    rcases hcov x with hx | ⟨i, rfl⟩ | ⟨j, rfl⟩
    · rw [hx]; exact Or.inr (Or.inl ⟨Fin.last l, (snocR_last r p).symm⟩)
    · by_cases hi : i = Fin.last d
      · subst hi; exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨i.castPred hi, by simp⟩)
    · exact Or.inr (Or.inl ⟨⟨j.val, by omega⟩, (snocR_lt r p j).symm⟩)
  case res =>
    intro x y
    constructor
    · intro h
      refine ⟨hresh x y h, ?_⟩
      rcases hcov y with hy | ⟨i, rfl⟩ | ⟨j, rfl⟩
      · rw [hy]; exact ⟨Fin.last l, (snocR_last r p).symm⟩
      · exact absurd ⟨x, h⟩ (hqi i)
      · exact ⟨⟨j.val, by omega⟩, (snocR_lt r p j).symm⟩
    · rintro ⟨rfl, i, rfl⟩
      rcases snocR_cases r p i with ⟨j, h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · exact hrj j
      · exact hqkp
  case mon1 =>
    intro a b hab
    show I.v (q (Fin.last d)) (U.a (q (Fin.last d)) (snocR r p a)) ≤
      I.v (q (Fin.last d)) (U.a (q (Fin.last d)) (snocR r p b))
    have hab' := Fin.le_def.1 hab
    rcases snocR_cases r p a with ⟨ja, ha, hav⟩ | ⟨ha, hal⟩ <;>
      rcases snocR_cases r p b with ⟨jb, hb, hbv⟩ | ⟨hb, hbl⟩ <;> rw [ha, hb]
    · exact hmonr (Fin.le_def.2 (by omega))
    · exact hwm.2.2.2 (r ja)
    · exfalso; rw [hal] at hab'; simp at hab' <;> omega
  case mon2 =>
    simp only [snocR_last]
    exact fun a b h => hmonq (Fin.castSucc_le_castSucc_iff.2 h)
  case ineq =>
    intro hall
    have hother_r : ∀ j : Fin l, ∀ u, u ≠ r j → u ≠ q (Fin.last d) →
        Xh u ∩ I.graph.Eij (r j) u = ∅ := by
      intro j u hu1 hu2
      rcases hcov u with hu | ⟨i, rfl⟩ | ⟨j', rfl⟩
      · rw [hu, hXhp]; exact (own_disj (a_sub U _ _) (hqr _ j)).2
      · rw [hXhq i (fun h => hu2 (by rw [h]))]
        exact (own_disj (a_sub U _ _) (hrp j).symm).2
      · rw [hXhr j']; exact (own_disj (a_sub U _ _) (hqr _ j)).2
    rcases not_and_or.1 hdual with hA | hB'
    · push Not at hA
      obtain ⟨j, hj1, hj⟩ := hA
      have h1 := hall ⟨j.val, by omega⟩ (by simpa using hj1)
      rw [snocR_lt] at h1
      have h2 : I.v (r j) (U.b (q (Fin.last d)) (r j) ∪
            (Finset.univ.filter fun u => u ≠ r j ∧ u ≠ q (Fin.last d)).biUnion (U.a (r j))) ≤
          I.v (r j) (U.b (q (Fin.last d)) (r j) ∪ Aset U Xh (r j)) :=
        I.mono (r j) _ _ (incl_r U Xh (q (Fin.last d)) (r j) (hXhr j) (hother_r j))
      linarith
    · have h1 := hall (Fin.last l) (by simp; omega)
      rw [snocR_last] at h1
      have h2 : I.v p (U.b (q (Fin.last d)) p ∪
              (Finset.univ : Finset (Fin l)).biUnion (fun j => U.a p (r j)) ∪
              (Finset.univ : Finset (Fin d)).biUnion (fun i => U.b (q i.castSucc) p)) ≤
            I.v p (U.b (q (Fin.last d)) p ∪ Aset U Xh p) :=
        I.mono p _ _ (incl_p U X Xh p (q (Fin.last d)) (fun i : Fin d => q i.castSucc) r
          (by rw [hXhp]; exact a_sub U _ _) hrp (fun j e => hqr _ j e.symm)
          (fun i => hqp _) (fun i e => (Fin.castSucc_lt_last i).ne (hqinj e)) hpq
          (fun j => by rw [hXhr j]; exact a_sub U _ _)
          (fun i => hXhq _ (Fin.castSucc_lt_last i).ne)
          (fun i => ((hres p _).2 ⟨rfl, _, rfl⟩).2))
      exact hB' (le_trans h2 h1)

end EFXMultigraph.EC

open EFXMultigraph in
theorem solution :
    PolyTimeEFXFrom fun n m I U X =>
      InMainCaseD U X ∧ ∃ (p : Fin n) (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X p d q l r ∧
          1 ≤ l ∧ CaseDE5Prop U X p d q l r ∧ ¬ CaseDDualExplicit U p d q l r := by
  obtain ⟨A2, p2, hA2⟩ := lemma_7_6.or lemma_E_1
  obtain ⟨C, pC, hC⟩ := choose_poly
  have h4 : PolyTimeEFXFrom4 (fun n m I U X i j _ _ =>
      InMainCaseD U X ∧ ∃ (d : ℕ) (q : Fin (d + 1) → Fin n) (l : ℕ)
        (r : Fin l → Fin n), CaseDSetup U X i d q l r ∧ q (Fin.last d) = j ∧
          1 ≤ l ∧ CaseDE5Prop U X i d q l r ∧ ¬ CaseDDualExplicit U i d q l r) := by
    refine ⟨fun n m Γ a b X i j _ _ =>
      OracleProg.bind (C n m Γ a b (Function.update (Function.update X i (a i j)) j ∅) j)
        (fun B => A2 n m Γ a b
          (Function.update (Function.update (Function.update X i (a i j)) j ∅) j B)),
      pC + p2, ?_⟩
    intro n m I U X i j _ _ hI ⟨hD, d, q, l, r, hs, hj, hl, hE5, hdual⟩
    subst hj
    have hB := hC n m I U (updateDAssign U X i (q (Fin.last d))) (q (Fin.last d))
    have hU : UpdateDResult U X i (q (Fin.last d))
        (Function.update (updateDAssign U X i (q (Fin.last d))) (q (Fin.last d))
          ((C n m I.graph U.a U.b (updateDAssign U X i (q (Fin.last d))) (q (Fin.last d))).eval
            I.v)) := ⟨_, hB.1, rfl⟩
    have hk := EC.key hI U X hD i d q l r hs hl hE5 hdual _ hU
    obtain ⟨h1, h2⟩ := hA2 n m I U _ hI hk
    refine ⟨?_, ?_⟩
    · simp only [OracleProg.eval_bind]; exact h1
    · simp only [OracleProg.queries_bind, Polynomial.eval_add]
      exact add_le_add hB.2 h2
  refine PolyTimeEFXFrom.mono (PolyTimeEFXFrom4.exists h4) ?_
  intro n m I U X _ ⟨hD, p, d, q, l, r, hs, hl, hE5, hdual⟩
  exact ⟨p, q (Fin.last d), p, p, hD, d, q, l, r, hs, rfl, hl, hE5, hdual⟩
