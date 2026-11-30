-- Prove2me | solution 1 for GirthBethe.Sharp.cycle_union_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T05:28:17.657429+00:00
-- url     : https://prove2.me/submissions/61d648f5-2007-4bdc-ae7c-5b685e14e981

import Mathlib
import Definitions.hex_1e.hex_39.Def_GirthBethe_Sharp_BethePermanent

open Finset GirthBethe.Sharp

namespace GBx_SHARP

open Classical

variable {n : ℕ}

lemma mem_supp (A : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n) :
    (u, w) ∈ supportEdges A ↔ A u w ≠ 0 := by
  unfold supportEdges; simp

lemma adj_lr (A : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n) :
    (supportGraph A).Adj (Sum.inl u) (Sum.inr w) ↔ A u w ≠ 0 := by
  unfold supportGraph toGraph
  rw [SimpleGraph.fromRel_adj]; simp [mem_supp]

lemma adj_rl (A : Matrix (Fin n) (Fin n) ℝ) (u w : Fin n) :
    (supportGraph A).Adj (Sum.inr w) (Sum.inl u) ↔ A u w ≠ 0 := by
  rw [SimpleGraph.adj_comm]; exact adj_lr A u w

lemma not_adj_ll (A : Matrix (Fin n) (Fin n) ℝ) (u u' : Fin n) :
    ¬ (supportGraph A).Adj (Sum.inl u) (Sum.inl u') := by
  unfold supportGraph toGraph
  rw [SimpleGraph.fromRel_adj]; simp

lemma not_adj_rr (A : Matrix (Fin n) (Fin n) ℝ) (w w' : Fin n) :
    ¬ (supportGraph A).Adj (Sum.inr w) (Sum.inr w') := by
  unfold supportGraph toGraph
  rw [SimpleGraph.fromRel_adj]; simp

/-- neighbours of a row -/
noncomputable def nbrL (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) : Finset (Fin n) :=
  univ.filter fun w => A u w ≠ 0

/-- neighbours of a column -/
noncomputable def nbrR (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n) : Finset (Fin n) :=
  univ.filter fun u => A u w ≠ 0

lemma nbrSet_inl (A : Matrix (Fin n) (Fin n) ℝ) (u : Fin n) :
    (supportGraph A).neighborSet (Sum.inl u) = Sum.inr '' (↑(nbrL A u) : Set (Fin n)) := by
  ext x
  rcases x with x | x
  · simp [not_adj_ll]
  · simp [adj_lr, nbrL]

lemma nbrSet_inr (A : Matrix (Fin n) (Fin n) ℝ) (w : Fin n) :
    (supportGraph A).neighborSet (Sum.inr w) = Sum.inl '' (↑(nbrR A w) : Set (Fin n)) := by
  ext x
  rcases x with x | x
  · simp [adj_rl, nbrR]
  · simp [not_adj_rr]

lemma card_nbrL (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ v, ((supportGraph A).neighborSet v).ncard = 2)
    (u : Fin n) : (nbrL A u).card = 2 := by
  have := h (Sum.inl u)
  rwa [nbrSet_inl, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset] at this

lemma card_nbrR (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ v, ((supportGraph A).neighborSet v).ncard = 2)
    (w : Fin n) : (nbrR A w).card = 2 := by
  have := h (Sum.inr w)
  rwa [nbrSet_inr, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset] at this

lemma two_other {α : Type*} (s : Finset α) (hs : s.card = 2) (x : α) (hx : x ∈ s) :
    ∃ y, y ≠ x ∧ y ∈ s ∧ ∀ z ∈ s, z = x ∨ z = y := by
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hs
  simp only [mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact ⟨b, hab.symm, by simp, fun z hz => by simpa using hz⟩
  · exact ⟨a, hab, by simp, fun z hz => by simp at hz; tauto⟩

lemma two_uniq {α : Type*} (s : Finset α) (hs : s.card = 2) (x y z : α) (hx : x ∈ s) (hy : y ∈ s)
    (hz : z ∈ s) (hyx : y ≠ x) (hzx : z ≠ x) : y = z := by
  obtain ⟨o, -, -, ho⟩ := two_other s hs x hx
  rcases ho y hy with h | h
  · exact absurd h hyx
  rcases ho z hz with h' | h'
  · exact absurd h' hzx
  rw [h, h']

/-! ### The Bethe value is 1 -/

lemma rpow_inv_mul_self (b : ℝ) (hb : 0 ≤ b) : (1 / b) ^ b * b ^ b = 1 := by
  rw [← Real.mul_rpow (by positivity) hb]
  rcases eq_or_lt_of_le hb with h | h
  · subst h; simp
  · rw [one_div_mul_cancel h.ne', Real.one_rpow]

lemma two_prod {ι : Type*} [Fintype ι] (hc : Fintype.card ι = 2) (x : ι → ℝ)
    (h0 : ∀ i, 0 ≤ x i) (h1 : ∑ i, x i = 1) :
    ∏ i, (1 / x i) ^ (x i) * (1 - x i) ^ (1 - x i) = 1 := by
  obtain ⟨i, j, hij, huniv⟩ := Finset.card_eq_two.mp (show (univ : Finset ι).card = 2 by simpa using hc)
  rw [huniv, prod_pair hij]
  rw [huniv, sum_pair hij] at h1
  have hi : 1 - x j = x i := by linarith
  have hj : x j = 1 - x i := by linarith
  have ha := h0 i
  have hb : 0 ≤ 1 - x i := by linarith [h0 j]
  rw [hi, hj]
  calc (1 / x i) ^ x i * (1 - x i) ^ (1 - x i) * ((1 / (1 - x i)) ^ (1 - x i) * x i ^ x i)
      = ((1 / x i) ^ x i * x i ^ x i) * ((1 / (1 - x i)) ^ (1 - x i) * (1 - x i) ^ (1 - x i)) := by
        ring
    _ = 1 := by rw [rpow_inv_mul_self _ ha, rpow_inv_mul_self _ hb]; ring

lemma card_fiberL (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ v, ((supportGraph A).neighborSet v).ncard = 2)
    (u : Fin n) : Fintype.card {e : Edge (supportEdges A) // e.1.1 = u} = 2 := by
  rw [← card_nbrL A h u, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun e => ⟨e.1.1.2, by
        simp only [nbrL, mem_filter, mem_univ, true_and]
        have := (mem_supp A _ _).mp e.1.2; rwa [e.2] at this⟩
      invFun := fun w => ⟨⟨(u, w.1), (mem_supp A _ _).mpr (by simpa [nbrL] using w.2)⟩, rfl⟩
      left_inv := fun e => by
        obtain ⟨⟨⟨a, b⟩, hm⟩, hu⟩ := e
        simp only at hu; subst hu; rfl
      right_inv := fun w => rfl }

lemma card_fiberR (A : Matrix (Fin n) (Fin n) ℝ) (h : ∀ v, ((supportGraph A).neighborSet v).ncard = 2)
    (w : Fin n) : Fintype.card {e : Edge (supportEdges A) // e.1.2 = w} = 2 := by
  rw [← card_nbrR A h w, ← Fintype.card_coe]
  refine Fintype.card_congr
    { toFun := fun e => ⟨e.1.1.1, by
        simp only [nbrR, mem_filter, mem_univ, true_and]
        have := (mem_supp A _ _).mp e.1.2; rwa [e.2] at this⟩
      invFun := fun u => ⟨⟨(u.1, w), (mem_supp A _ _).mpr (by simpa [nbrR] using u.2)⟩, rfl⟩
      left_inv := fun e => by
        obtain ⟨⟨⟨a, b⟩, hm⟩, hu⟩ := e
        simp only at hu; subst hu; rfl
      right_inv := fun w => rfl }

lemma card_incEdge (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v, ((supportGraph A).neighborSet v).ncard = 2) (v : Fin n ⊕ Fin n) :
    Fintype.card (IncEdge (supportEdges A) v) = 2 := by
  rcases v with u | w
  · rw [← card_fiberL A h u]; exact Fintype.card_congr (Equiv.refl _)
  · rw [← card_fiberR A h w]; exact Fintype.card_congr (Equiv.refl _)

lemma bethe_eq_one (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsZeroOne A)
    (h : ∀ v, ((supportGraph A).neighborSet v).ncard = 2) : bethe A = 1 := by
  have hne : (fracPM (supportEdges A)).Nonempty := by
    refine ⟨fun _ => 1 / 2, fun _ => by norm_num, fun v => ?_⟩
    rw [Finset.sum_const, Finset.card_univ, card_incEdge A h v]; norm_num
  have hval : ∀ p ∈ fracPM (supportEdges A), betheObjective A p = 1 := by
    intro p hp
    unfold betheObjective
    have hA1 : ∀ e : Edge (supportEdges A), A e.1.1 e.1.2 = 1 := by
      intro e
      have := (mem_supp A _ _).mp e.2
      rcases hA e.1.1 e.1.2 with h0 | h1
      · exact absurd h0 this
      · exact h1
    simp_rw [hA1]
    rw [← Fintype.prod_fiberwise (fun e : Edge (supportEdges A) => e.1.1)]
    refine Finset.prod_eq_one fun u _ => ?_
    have hs : ∑ e : {e : Edge (supportEdges A) // e.1.1 = u}, p e.1 = 1 := by
      have := hp.2 (Sum.inl u)
      refine Eq.trans ?_ this
      exact Fintype.sum_equiv (κ := IncEdge (supportEdges A) (Sum.inl u))
        (Equiv.refl {e : Edge (supportEdges A) // e.1.1 = u}) (fun e => p e.1) (fun e => p e.1)
        (fun _ => rfl)
    exact two_prod (card_fiberL A h u) (fun e => p e.1) (fun e => hp.1 _) hs
  unfold bethe
  rw [if_pos hne]
  have : betheObjective A '' fracPM (supportEdges A) = {1} := by
    rw [Set.image_congr hval]; exact hne.image_const 1
  rw [this, csSup_singleton]

/-! ### Counting perfect matchings -/

lemma hall_perm (A : Matrix (Fin n) (Fin n) ℝ)
    (h : ∀ v, ((supportGraph A).neighborSet v).ncard = 2) :
    ∃ σ0 : Equiv.Perm (Fin n), ∀ u, A u (σ0 u) ≠ 0 := by
  have hH : ∀ s : Finset (Fin n), s.card ≤ (s.biUnion (nbrL A)).card := by
    intro s
    set T := s.biUnion (nbrL A) with hT
    have key := Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := s) (t := T)
      (r := fun u w => A u w ≠ 0)
    have hl : ∀ u ∈ s, (T.bipartiteAbove (fun u w => A u w ≠ 0) u).card = 2 := by
      intro u hu
      have : T.bipartiteAbove (fun u w => A u w ≠ 0) u = nbrL A u := by
        ext w
        simp only [Finset.bipartiteAbove, mem_filter, hT, mem_biUnion, nbrL, mem_univ, true_and]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨⟨u, hu, h⟩, h⟩
      rw [this, card_nbrL A h u]
    have hr : ∀ w ∈ T, (s.bipartiteBelow (fun u w => A u w ≠ 0) w).card ≤ 2 := by
      intro w _
      rw [← card_nbrR A h w]
      apply card_le_card
      intro u; simp [Finset.bipartiteBelow, nbrR]
    rw [sum_congr rfl hl] at key
    have := sum_le_sum hr
    rw [← key] at this
    simp only [sum_const, smul_eq_mul] at this
    omega
  obtain ⟨f, hf, hfm⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective (nbrL A)).mp hH
  have hb := Finite.injective_iff_bijective.mp hf
  exact ⟨Equiv.ofBijective f hb, fun u => by simpa [nbrL] using hfm u⟩

structure Data (A : Matrix (Fin n) (Fin n) ℝ) where
  σ0 : Equiv.Perm (Fin n)
  oth : Fin n → Fin n
  hσ0 : ∀ u, A u (σ0 u) ≠ 0
  hoth : ∀ u, A u (oth u) ≠ 0
  hne : ∀ u, oth u ≠ σ0 u
  hcov : ∀ u w, A u w ≠ 0 → w = σ0 u ∨ w = oth u
  hR : ∀ w, (nbrR A w).card = 2

/-- agreement of `σ` with `σ0` at a vertex -/
def agr (σ σ0 : Equiv.Perm (Fin n)) : Fin n ⊕ Fin n → Bool
  | Sum.inl u => decide (σ u = σ0 u)
  | Sum.inr w => decide (σ.symm w = σ0.symm w)

lemma agr_edge {A : Matrix (Fin n) (Fin n) ℝ} (D : Data A) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ u, A u (σ u) ≠ 0) (u w : Fin n) (huw : A u w ≠ 0) :
    agr σ D.σ0 (Sum.inl u) = agr σ D.σ0 (Sum.inr w) := by
  simp only [agr]
  apply decide_eq_decide.mpr
  rcases D.hcov u w huw with rfl | rfl
  · rw [Equiv.symm_apply_apply, Equiv.symm_apply_eq, eq_comm]
  · constructor
    · intro h
      symm
      apply two_uniq (nbrR A (D.oth u)) (D.hR _) u
      · simp only [nbrR, mem_filter, mem_univ, true_and]; exact D.hoth u
      · simp only [nbrR, mem_filter, mem_univ, true_and]
        simpa using D.hσ0 (D.σ0.symm (D.oth u))
      · simp only [nbrR, mem_filter, mem_univ, true_and]
        simpa using hσ (σ.symm (D.oth u))
      · intro hc; rw [Equiv.symm_apply_eq] at hc; exact D.hne u hc
      · intro hc; rw [Equiv.symm_apply_eq] at hc; exact D.hne u (hc.trans h)
    · intro h
      by_contra hne
      rcases D.hcov u (σ u) (hσ u) with h1 | h1
      · exact hne h1
      · have : σ.symm (D.oth u) = u := by rw [← h1, Equiv.symm_apply_apply]
        rw [this, Equiv.eq_symm_apply] at h
        exact D.hne u h.symm

lemma agr_adj {A : Matrix (Fin n) (Fin n) ℝ} (D : Data A) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ u, A u (σ u) ≠ 0) :
    ∀ x y, (supportGraph A).Adj x y → agr σ D.σ0 x = agr σ D.σ0 y := by
  rintro (u|w) (u'|w') hxy
  · exact absurd hxy (not_adj_ll A u u')
  · exact agr_edge D σ hσ u w' ((adj_lr A u w').mp hxy)
  · exact (agr_edge D σ hσ u' w ((adj_rl A u' w).mp hxy)).symm
  · exact absurd hxy (not_adj_rr A w w')

lemma agr_walk {A : Matrix (Fin n) (Fin n) ℝ} (D : Data A) (σ : Equiv.Perm (Fin n))
    (hσ : ∀ u, A u (σ u) ≠ 0) {x y : Fin n ⊕ Fin n} (p : (supportGraph A).Walk x y) :
    agr σ D.σ0 x = agr σ D.σ0 y := by
  induction p with
  | nil => rfl
  | cons h p ih => exact (agr_adj D σ hσ _ _ h).trans ih

/-- the component labelling of a perfect matching -/
noncomputable def Phi {A : Matrix (Fin n) (Fin n) ℝ} (D : Data A)
    (σ : {σ : Equiv.Perm (Fin n) // ∀ u, A u (σ u) ≠ 0}) :
    (supportGraph A).ConnectedComponent → Bool :=
  SimpleGraph.ConnectedComponent.lift (agr σ.1 D.σ0) (fun _ _ p _ => agr_walk D σ.1 σ.2 p)

lemma Phi_inj {A : Matrix (Fin n) (Fin n) ℝ} (D : Data A) : Function.Injective (Phi D) := by
  rintro ⟨σ, hσ⟩ ⟨τ, hτ⟩ hst
  apply Subtype.ext
  refine Equiv.ext fun u => ?_
  have := congrFun hst ((supportGraph A).connectedComponentMk (Sum.inl u))
  simp only [Phi, SimpleGraph.ConnectedComponent.lift_mk, agr, decide_eq_decide] at this
  rcases D.hcov u (σ u) (hσ u) with h1 | h1 <;> rcases D.hcov u (τ u) (hτ u) with h2 | h2
  · rw [h1, h2]
  · exact absurd (this.mp h1) (by rw [h2]; exact D.hne u)
  · exact absurd (this.mpr h2) (by rw [h1]; exact D.hne u)
  · rw [h1, h2]

lemma Phi_surj {A : Matrix (Fin n) (Fin n) ℝ} (D : Data A) : Function.Surjective (Phi D) := by
  intro f
  let cc := (supportGraph A).connectedComponentMk
  let τf : Fin n → Fin n := fun u => if f (cc (Sum.inl u)) then D.σ0 u else D.oth u
  have hτA : ∀ u, A u (τf u) ≠ 0 := by
    intro u; simp only [τf]; split_ifs
    · exact D.hσ0 u
    · exact D.hoth u
  have e1 : ∀ u, cc (Sum.inl u) = cc (Sum.inr (D.σ0 u)) := fun u =>
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ((adj_lr A _ _).mpr (D.hσ0 u))
  have e2 : ∀ u, cc (Sum.inl u) = cc (Sum.inr (D.oth u)) := fun u =>
    SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj ((adj_lr A _ _).mpr (D.hoth u))
  have hinj : Function.Injective τf := by
    intro u1 u2 h
    simp only [τf] at h
    by_cases h1 : f (cc (Sum.inl u1)) = true <;> by_cases h2 : f (cc (Sum.inl u2)) = true
    · rw [if_pos h1, if_pos h2] at h; exact D.σ0.injective h
    · rw [if_pos h1, if_neg h2] at h
      exfalso; rw [e1, h, ← e2] at h1; exact h2 h1
    · rw [if_neg h1, if_pos h2] at h
      exfalso; rw [e1, ← h, ← e2] at h2; exact h1 h2
    · rw [if_neg h1, if_neg h2] at h
      apply two_uniq (nbrR A (D.oth u1)) (D.hR _) (D.σ0.symm (D.oth u1))
      · simp only [nbrR, mem_filter, mem_univ, true_and]
        simpa using D.hσ0 (D.σ0.symm (D.oth u1))
      · simp only [nbrR, mem_filter, mem_univ, true_and]; exact D.hoth u1
      · simp only [nbrR, mem_filter, mem_univ, true_and]; rw [h]; exact D.hoth u2
      · intro hc; exact D.hne u1 ((Equiv.eq_symm_apply _).mp hc).symm
      · intro hc; apply D.hne u2; rw [(Equiv.eq_symm_apply _).mp hc, h]
  let σ : Equiv.Perm (Fin n) := Equiv.ofBijective τf (Finite.injective_iff_bijective.mp hinj)
  have hσ : ∀ u, A u (σ u) ≠ 0 := hτA
  refine ⟨⟨σ, hσ⟩, ?_⟩
  have hl : ∀ u, agr σ D.σ0 (Sum.inl u) = f (cc (Sum.inl u)) := by
    intro u
    simp only [agr]
    show decide (τf u = D.σ0 u) = _
    by_cases h1 : f (cc (Sum.inl u)) = true
    · simp only [τf, if_pos h1, h1, decide_true]
    · simp only [τf, if_neg h1]
      rw [Bool.not_eq_true] at h1
      rw [h1, decide_eq_false_iff_not]; exact D.hne u
  funext C
  refine C.ind fun v => ?_
  simp only [Phi, SimpleGraph.ConnectedComponent.lift_mk]
  rcases v with u | w
  · exact hl u
  · have hu0 := D.hσ0 (D.σ0.symm w)
    rw [Equiv.apply_symm_apply] at hu0
    rw [← agr_edge D σ hσ _ _ hu0, hl]
    show f (cc (Sum.inl (D.σ0.symm w))) = f (cc (Sum.inr w))
    rw [e1, Equiv.apply_symm_apply]

lemma perm_eq_card (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsZeroOne A) :
    A.permanent = Fintype.card {σ : Equiv.Perm (Fin n) // ∀ u, A u (σ u) ≠ 0} := by
  rw [← Matrix.permanent_transpose]
  unfold Matrix.permanent
  simp only [Matrix.transpose_apply]
  have : ∀ σ : Equiv.Perm (Fin n),
      ∏ u, A u (σ u) = if ∀ u, A u (σ u) ≠ 0 then 1 else 0 := by
    intro σ
    split_ifs with h
    · refine prod_eq_one fun u _ => ?_
      rcases hA u (σ u) with h0 | h1
      · exact absurd h0 (h u)
      · exact h1
    · push Not at h
      obtain ⟨u, hu⟩ := h
      exact prod_eq_zero (mem_univ u) hu
  rw [sum_congr rfl (fun σ _ => this σ), sum_boole, Fintype.card_subtype]

lemma comp_count (A : Matrix (Fin n) (Fin n) ℝ) (g : ℕ)
    (hD : ∀ v, ((supportGraph A).connectedComponentMk v).supp.ncard = g) :
    Fintype.card (supportGraph A).ConnectedComponent * g = 2 * n := by
  have h1 : (univ : Finset (Fin n ⊕ Fin n)).card =
      ∑ C : (supportGraph A).ConnectedComponent,
        (univ.filter fun v => (supportGraph A).connectedComponentMk v = C).card :=
    Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_coe.mpr (mem_univ _))
  have h2 : ∀ C : (supportGraph A).ConnectedComponent,
      (univ.filter fun v => (supportGraph A).connectedComponentMk v = C).card = g := by
    intro C
    refine C.ind fun v => ?_
    rw [← hD v, ← Set.ncard_coe_finset]
    congr 1
    ext x
    simp [SimpleGraph.ConnectedComponent.mem_supp_iff]
  rw [sum_congr rfl (fun C _ => h2 C), sum_const, card_univ, smul_eq_mul, card_univ,
    Fintype.card_sum, Fintype.card_fin] at h1
  linarith

lemma per_eq (A : Matrix (Fin n) (Fin n) ℝ) (hA : IsZeroOne A) (g : ℕ) (hg : 0 < g)
    (hD : IsDisjointUnionOfCycles (supportGraph A) g) :
    A.permanent = (2 : ℝ) ^ ((2 * n : ℝ) / g) * bethe A := by
  obtain ⟨hdeg, hcc⟩ := hD
  obtain ⟨σ0, hσ0⟩ := hall_perm A hdeg
  have hex : ∀ u, ∃ o, o ≠ σ0 u ∧ A u o ≠ 0 ∧ ∀ w, A u w ≠ 0 → w = σ0 u ∨ w = o := by
    intro u
    obtain ⟨o, ho1, ho2, ho3⟩ := two_other (nbrL A u) (card_nbrL A hdeg u) (σ0 u)
      (by simp only [nbrL, mem_filter, mem_univ, true_and]; exact hσ0 u)
    refine ⟨o, ho1, by simpa [nbrL] using ho2, fun w hw => ho3 w (by simpa [nbrL] using hw)⟩
  choose oth hne hoth hcov using hex
  let D : Data A := ⟨σ0, oth, hσ0, hoth, hne, hcov, card_nbrR A hdeg⟩
  have hc := comp_count A g hcc
  rw [perm_eq_card A hA, Fintype.card_congr (Equiv.ofBijective _ ⟨Phi_inj D, Phi_surj D⟩),
    Fintype.card_fun, Fintype.card_bool, bethe_eq_one A hA hdeg, mul_one]
  have : (2 * n : ℝ) / g = (Fintype.card (supportGraph A).ConnectedComponent : ℝ) := by
    rw [div_eq_iff (by positivity)]
    exact_mod_cast hc.symm
  rw [this, Real.rpow_natCast]
  push_cast; rfl

/-! ### Existence: block-circulant matrices -/

section exist

variable {k M : ℕ} (e : Fin n ≃ Fin k × Fin (M + 2))

/-- the successor map: rotate inside each block -/
def nxt : Equiv.Perm (Fin n) :=
  (e.trans ((Equiv.refl (Fin k)).prodCongr (finRotate (M + 2)))).trans e.symm

lemma e_nxt (u : Fin n) : e (nxt e u) = ((e u).1, finRotate (M + 2) (e u).2) := by
  simp only [nxt, Equiv.trans_apply, Equiv.apply_symm_apply]; rfl

lemma nxt_ne (u : Fin n) : nxt e u ≠ u := by
  intro h
  have h2 := congrArg (fun x => (e x).2) h
  simp only [e_nxt] at h2
  rw [finRotate_apply] at h2
  simp at h2

/-- the 0-1 matrix `I + P_nxt` -/
noncomputable def Amat : Matrix (Fin n) (Fin n) ℝ := fun i j => if j = i ∨ j = nxt e i then 1 else 0

lemma Amat_ne (u w : Fin n) : Amat e u w ≠ 0 ↔ (w = u ∨ w = nxt e u) := by
  unfold Amat; split_ifs with h <;> simp [h]

lemma Amat_01 : IsZeroOne (Amat e) := by
  intro i j; unfold Amat; split_ifs <;> simp

lemma nbrL_Amat (u : Fin n) : nbrL (Amat e) u = {u, nxt e u} := by
  ext w; simp [nbrL, Amat_ne]

lemma nbrR_Amat (w : Fin n) : nbrR (Amat e) w = {w, (nxt e).symm w} := by
  ext u
  simp only [nbrR, mem_filter, mem_univ, true_and, Amat_ne, mem_insert, mem_singleton]
  rw [Equiv.eq_symm_apply]
  constructor <;> rintro (h | h) <;> simp [h]

lemma deg_Amat : ∀ v, ((supportGraph (Amat e)).neighborSet v).ncard = 2 := by
  rintro (u | w)
  · rw [nbrSet_inl, Set.ncard_image_of_injective _ Sum.inr_injective, Set.ncard_coe_finset,
      nbrL_Amat, card_pair (nxt_ne e u).symm]
  · rw [nbrSet_inr, Set.ncard_image_of_injective _ Sum.inl_injective, Set.ncard_coe_finset,
      nbrR_Amat, card_pair]
    intro h
    apply nxt_ne e w
    rw [Equiv.eq_symm_apply] at h
    exact h

/-- the block of a vertex -/
def blk (x : Fin n ⊕ Fin n) : Fin k := (e (Sum.elim id id x)).1

lemma adj_blk (x y : Fin n ⊕ Fin n) (h : (supportGraph (Amat e)).Adj x y) : blk e x = blk e y := by
  rcases x with u | w <;> rcases y with u' | w'
  · exact absurd h (not_adj_ll _ _ _)
  · rcases (Amat_ne e _ _).mp ((adj_lr _ _ _).mp h) with h' | h'
    · simp [blk, h']
    · simp [blk, h', e_nxt]
  · rcases (Amat_ne e _ _).mp ((adj_rl _ _ _).mp h) with h' | h'
    · simp [blk, h']
    · simp [blk, h', e_nxt]
  · exact absurd h (not_adj_rr _ _ _)

lemma reach_blk {x y : Fin n ⊕ Fin n} (h : (supportGraph (Amat e)).Reachable x y) :
    blk e x = blk e y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | cons h p ih => exact (adj_blk e _ _ h).trans ih

lemma reach_pos (b : Fin k) : ∀ (j : ℕ) (hj : j < M + 2),
    (supportGraph (Amat e)).Reachable (Sum.inl (e.symm (b, 0))) (Sum.inl (e.symm (b, ⟨j, hj⟩)))
  | 0, _ => SimpleGraph.Reachable.refl _
  | j + 1, hj => by
    have ih := reach_pos b j (by omega)
    set a := e.symm (b, ⟨j, by omega⟩)
    have hna : nxt e a = e.symm (b, ⟨j + 1, hj⟩) := by
      apply e.injective
      rw [e_nxt, Equiv.apply_symm_apply]
      simp only [Equiv.apply_symm_apply, Prod.mk.injEq, true_and]
      apply Fin.ext
      rw [coe_finRotate_of_ne_last]
      intro hl
      have := congrArg Fin.val hl
      simp at this
      omega
    have h1 : (supportGraph (Amat e)).Adj (Sum.inl a) (Sum.inr (nxt e a)) :=
      (adj_lr _ _ _).mpr ((Amat_ne e _ _).mpr (Or.inr rfl))
    have h2 : (supportGraph (Amat e)).Adj (Sum.inr (nxt e a)) (Sum.inl (nxt e a)) :=
      (adj_rl _ _ _).mpr ((Amat_ne e _ _).mpr (Or.inl rfl))
    rw [← hna]
    exact ih.trans (h1.reachable.trans h2.reachable)

lemma reach_base (x : Fin n ⊕ Fin n) :
    (supportGraph (Amat e)).Reachable (Sum.inl (e.symm (blk e x, 0))) x := by
  have hl : ∀ u : Fin n,
      (supportGraph (Amat e)).Reachable (Sum.inl (e.symm ((e u).1, 0))) (Sum.inl u) := by
    intro u
    have := reach_pos e (e u).1 (e u).2.val (e u).2.isLt
    simp only [Fin.eta, Prod.mk.eta, Equiv.symm_apply_apply] at this
    exact this
  rcases x with u | w
  · exact hl u
  · have h2 : (supportGraph (Amat e)).Adj (Sum.inl w) (Sum.inr w) :=
      (adj_lr _ _ _).mpr ((Amat_ne e _ _).mpr (Or.inl rfl))
    exact (hl w).trans h2.reachable

lemma cc_iff (x y : Fin n ⊕ Fin n) :
    (supportGraph (Amat e)).connectedComponentMk x = (supportGraph (Amat e)).connectedComponentMk y
      ↔ blk e x = blk e y := by
  constructor
  · intro h; exact reach_blk e (SimpleGraph.ConnectedComponent.exact h)
  · intro h
    apply SimpleGraph.ConnectedComponent.sound
    have h1 := reach_base e x
    have h2 := reach_base e y
    rw [h] at h1
    exact h1.symm.trans h2

lemma ncard_Amat (v : Fin n ⊕ Fin n) :
    ((supportGraph (Amat e)).connectedComponentMk v).supp.ncard = 2 * (M + 2) := by
  set b := blk e v
  let F : Fin (M + 2) ⊕ Fin (M + 2) → Fin n ⊕ Fin n :=
    Sum.elim (fun r => Sum.inl (e.symm (b, r))) (fun r => Sum.inr (e.symm (b, r)))
  have hF : Function.Injective F := by
    rintro (r | r) (r' | r') h <;> simp [F] at h
    · rw [h]
    · rw [h]
  have hS : ((supportGraph (Amat e)).connectedComponentMk v).supp = Set.range F := by
    ext x
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff, cc_iff]
    rcases x with u | w
    · constructor
      · intro h
        refine ⟨Sum.inl (e u).2, ?_⟩
        simp only [F, Sum.elim_inl]
        have : (b, (e u).2) = e u := by
          show (blk e v, (e u).2) = e u
          rw [← h]; rfl
        rw [this, Equiv.symm_apply_apply]
      · rintro ⟨r | r, hr⟩ <;> simp [F] at hr
        rw [← hr]; simp [blk, b]
    · constructor
      · intro h
        refine ⟨Sum.inr (e w).2, ?_⟩
        simp only [F, Sum.elim_inr]
        have : (b, (e w).2) = e w := by
          show (blk e v, (e w).2) = e w
          rw [← h]; rfl
        rw [this, Equiv.symm_apply_apply]
      · rintro ⟨r | r, hr⟩ <;> simp [F] at hr
        rw [← hr]; simp [blk, b]
  rw [hS, Set.ncard_range_of_injective hF]
  simp
  ring

end exist

lemma exists_part (n : ℕ) (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g) (hdvd : g ∣ 2 * n) :
    ∃ A : Matrix (Fin n) (Fin n) ℝ, IsZeroOne A ∧ IsDisjointUnionOfCycles (supportGraph A) g := by
  obtain ⟨m, hm⟩ := hg
  obtain ⟨c, hc⟩ := hdvd
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 2 := ⟨m - 2, by omega⟩
  have hn' : n = c * (M + 2) := by subst hm; linarith
  let e : Fin n ≃ Fin c × Fin (M + 2) := (finCongr hn').trans finProdFinEquiv.symm
  refine ⟨Amat e, Amat_01 e, deg_Amat e, fun v => ?_⟩
  rw [ncard_Amat e v, hm]; ring

end GBx_SHARP

theorem solution (n : ℕ) (hn : 0 < n) (g : ℕ) (hg : Even g) (hg4 : 4 ≤ g)
    (hdvd : g ∣ 2 * n) :
    (∃ A : Matrix (Fin n) (Fin n) ℝ, IsZeroOne A ∧ IsDisjointUnionOfCycles (supportGraph A) g) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℝ, IsZeroOne A →
        IsDisjointUnionOfCycles (supportGraph A) g →
        A.permanent = (2 : ℝ) ^ ((2 * n : ℝ) / g) * bethe A :=
  ⟨GBx_SHARP.exists_part n g hg hg4 hdvd,
    fun A hA hD => GBx_SHARP.per_eq A hA g (by omega) hD⟩
