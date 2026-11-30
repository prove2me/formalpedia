-- Prove2me | solution 1 for AMPLowDeg.RankOne.core_decomp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:37.074225+00:00
-- url     : https://prove2.me/submissions/d8c4baa4-592d-4486-9254-311d8dfc0c3c

import Mathlib
import Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
open MeasureTheory ProbabilityTheory
open Classical
namespace AMPLD_FG
open AMPLowDeg.RankOne

lemma mkEdge_self_pair {n : ℕ} (e : Edge n) : mkEdge e.1.1 e.1.2 = e := by
  unfold mkEdge; rw [dif_pos e.2]

lemma mkEdge_comm {n : ℕ} (v w : Fin n) : mkEdge v w = mkEdge w v := by
  unfold mkEdge
  by_cases h1 : v ≤ w <;> by_cases h2 : w ≤ v
  · have : v = w := le_antisymm h1 h2
    subst this; rfl
  · rw [dif_pos h1, dif_neg h2]
  · rw [dif_neg h1, dif_pos h2]
  · exact absurd (le_of_lt (lt_of_not_ge h1)) h2

lemma incid_mkEdge {n : ℕ} (v w i : Fin n) :
    incid (mkEdge v w) i = (if v = i then 1 else 0) + (if w = i then 1 else 0) := by
  unfold incid mkEdge
  by_cases h : v ≤ w
  · rw [dif_pos h]
  · rw [dif_neg h]; simp only; omega

lemma sum_incid {n : ℕ} (e : Edge n) : ∑ i, incid e i = 2 := by
  simp [incid, Finset.sum_add_distrib]

lemma deg_add {n : ℕ} (α β : Edge n → ℕ) (i : Fin n) : deg (α + β) i = deg α i + deg β i := by
  simp [deg, add_mul, Finset.sum_add_distrib]

lemma absIdx_add {n : ℕ} (α β : Edge n → ℕ) : absIdx (α + β) = absIdx α + absIdx β := by
  simp [absIdx, Finset.sum_add_distrib]

lemma deg_edgeIdx {n : ℕ} (v w i : Fin n) : deg (edgeIdx v w) i = incid (mkEdge v w) i := by
  unfold deg edgeIdx; simp [ite_mul]

lemma absIdx_edgeIdx {n : ℕ} (v w : Fin n) : absIdx (edgeIdx v w) = 1 := by
  unfold absIdx edgeIdx; simp

lemma deg_zero {n : ℕ} (i : Fin n) : deg (0 : Edge n → ℕ) i = 0 := by simp [deg]

lemma absIdx_zero {n : ℕ} : absIdx (0 : Edge n → ℕ) = 0 := by simp [absIdx]

lemma incid_pos_iff {n : ℕ} (e : Edge n) (i : Fin n) : 0 < incid e i ↔ (e.1.1 = i ∨ e.1.2 = i) := by
  unfold incid; split_ifs <;> simp_all

lemma mem_vertexSet_iff {n : ℕ} (α : Edge n → ℕ) (i : Fin n) : i ∈ vertexSet α ↔ 0 < deg α i := by
  unfold vertexSet deg
  rw [Finset.mem_filter, Finset.sum_pos_iff]
  simp only [Finset.mem_univ, true_and, ]
  constructor
  · rintro ⟨e, h1, h2⟩; exact ⟨e, Nat.mul_pos h1 ((incid_pos_iff e i).2 h2)⟩
  · rintro ⟨e, h⟩
    exact ⟨e, Nat.pos_of_mul_pos_right h, (incid_pos_iff e i).1 (Nat.pos_of_mul_pos_left h)⟩

lemma vertexSet_add {n : ℕ} (α β : Edge n → ℕ) : vertexSet (α + β) = vertexSet α ∪ vertexSet β := by
  ext i; simp only [Finset.mem_union, mem_vertexSet_iff, deg_add]; omega

lemma vertexSet_zero {n : ℕ} : vertexSet (0 : Edge n → ℕ) = ∅ := by
  ext i; simp [mem_vertexSet_iff, deg_zero]

lemma vertexSet_edgeIdx {n : ℕ} (v w : Fin n) : vertexSet (edgeIdx v w) = {v, w} := by
  ext i; rw [mem_vertexSet_iff, deg_edgeIdx, incid_mkEdge]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  split_ifs <;> simp_all <;> omega

lemma deg_sum {n : ℕ} (α : Edge n → ℕ) : ∑ i, deg α i = 2 * absIdx α := by
  unfold deg absIdx
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, sum_incid, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun _ _ => by ring)

lemma deg_sum_vertexSet {n : ℕ} (α : Edge n → ℕ) : ∑ i ∈ vertexSet α, deg α i = 2 * absIdx α := by
  rw [← deg_sum]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro i _ hi; rw [mem_vertexSet_iff] at hi; omega

lemma adj_symm {n : ℕ} {α : Edge n → ℕ} {x y : Fin n} (h : adj α x y) : adj α y x := by
  obtain ⟨e, he, h⟩ := h; exact ⟨e, he, h.symm⟩

lemma adj_mem {n : ℕ} {α : Edge n → ℕ} {x y : Fin n} (h : adj α x y) : y ∈ vertexSet α := by
  obtain ⟨e, he, h⟩ := h
  unfold vertexSet; rw [Finset.mem_filter]
  refine ⟨Finset.mem_univ _, e, he, ?_⟩
  rcases h with h | h
  · exact Or.inr h.2
  · exact Or.inl h.1

lemma rtg_mem {n : ℕ} {α : Edge n → ℕ} {x y : Fin n} (h : Relation.ReflTransGen (adj α) x y)
    (hx : x ∈ vertexSet α) : y ∈ vertexSet α := by
  induction h with
  | refl => exact hx
  | tail _ hbc _ => exact adj_mem hbc

/-- Peeling a vertex of degree one. -/
lemma peel {n : ℕ} (α : Edge n → ℕ) (hc : IsConnected α) (v : Fin n) (hv : deg α v = 1) :
    ∃ (w : Fin n) (α' : Edge n → ℕ), v ≠ w ∧ α = α' + edgeIdx v w ∧ v ∉ vertexSet α' ∧
      IsConnected α' ∧ (α' = 0 ∨ w ∈ vertexSet α') ∧
      vertexSet α = insert v (insert w (vertexSet α')) := by
  have hpos : 0 < ∑ e, α e * incid e v := by unfold deg at hv; omega
  obtain ⟨e0, -, he0⟩ := Finset.sum_pos_iff.1 hpos
  have hle : ∀ e, α e * incid e v ≤ 1 := fun e => by
    have := Finset.single_le_sum (f := fun e => α e * incid e v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ e)
    unfold deg at hv; simpa [hv] using this
  have hother : ∀ e, e ≠ e0 → α e * incid e v = 0 := by
    intro e hne
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun e => α e * incid e v)
      (Finset.subset_univ {e, e0}) (fun _ _ _ => Nat.zero_le _)
    rw [Finset.sum_pair hne] at this
    unfold deg at hv; omega
  have h1 : α e0 * incid e0 v = 1 := le_antisymm (hle e0) he0
  have hα0 : α e0 = 1 := Nat.eq_one_of_mul_eq_one_right h1
  have hi0 : incid e0 v = 1 := Nat.eq_one_of_mul_eq_one_left h1
  -- the other endpoint
  obtain ⟨w, hvw, hew⟩ : ∃ w, v ≠ w ∧ mkEdge v w = e0 := by
    unfold incid at hi0
    by_cases ha : e0.1.1 = v
    · refine ⟨e0.1.2, ?_, ?_⟩
      · intro h; have h2 : e0.1.2 = v := h.symm; simp [ha, h2] at hi0
      · rw [← ha]; exact mkEdge_self_pair e0
    · have hb : e0.1.2 = v := by by_contra hb; simp [ha, hb] at hi0
      refine ⟨e0.1.1, ?_, ?_⟩
      · intro h; exact ha h.symm
      · rw [← hb, mkEdge_comm]; exact mkEdge_self_pair e0
  have hend : ∀ e, 0 < α e → (e.1.1 = v ∨ e.1.2 = v) → e = e0 := by
    intro e he hev
    by_contra hne
    have := hother e hne
    have := Nat.mul_pos he ((incid_pos_iff e v).2 hev); omega
  obtain ⟨α', hα'⟩ : ∃ α' : Edge n → ℕ, α' = fun e => if e = e0 then 0 else α e := ⟨_, rfl⟩
  have hαeq : α = α' + edgeIdx v w := by
    funext e; simp only [Pi.add_apply, hα', edgeIdx, hew]
    split_ifs with h
    · subst h; simp [hα0]
    · simp
  have hα'le : ∀ e, α' e ≤ α e := fun e => by simp only [hα']; split_ifs <;> omega
  have hvα' : v ∉ vertexSet α' := by
    rw [mem_vertexSet_iff]; unfold deg
    simp only [not_lt, Nat.le_zero]
    apply Finset.sum_eq_zero; intro e _
    simp only [hα']; split_ifs with h
    · simp
    · exact hother e h
  -- the endpoints of e0
  have he0ends : (e0.1.1 = v ∧ e0.1.2 = w) ∨ (e0.1.1 = w ∧ e0.1.2 = v) := by
    rw [← hew]; unfold mkEdge; split_ifs <;> simp
  have hadjv : ∀ y, adj α v y → y = w := by
    rintro y ⟨e, he, hey⟩
    have hee : e = e0 := hend e he (by rcases hey with h | h; exact Or.inl h.1; exact Or.inr h.2)
    subst hee
    rcases he0ends with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hey with ⟨c, d⟩ | ⟨c, d⟩
    · rw [← d, b]
    · exact (hvw (d.symm.trans b)).elim
    · exact (hvw (c.symm.trans a)).elim
    · rw [← c, a]
  have hadj' : ∀ x y, x ≠ v → y ≠ v → adj α x y → adj α' x y := by
    rintro x y hx hy ⟨e, he, hxy⟩
    have hne : e ≠ e0 := by
      intro h; subst h
      rcases he0ends with ⟨a, b⟩ | ⟨a, b⟩ <;> rcases hxy with ⟨c, d⟩ | ⟨c, d⟩
      · exact hx (c.symm.trans a)
      · exact hy (c.symm.trans a)
      · exact hy (d.symm.trans b)
      · exact hx (d.symm.trans b)
    exact ⟨e, by simp only [hα', if_neg hne]; exact he, hxy⟩
  have claim : ∀ x, x ≠ v → ∀ z, Relation.ReflTransGen (adj α) x z →
      (z ≠ v → Relation.ReflTransGen (adj α') x z) ∧ (z = v → Relation.ReflTransGen (adj α') x w) := by
    intro x hx z hz
    induction hz with
    | refl => exact ⟨fun _ => Relation.ReflTransGen.refl, fun h => absurd h hx⟩
    | @tail b c _ hbc ih =>
      constructor
      · intro hc
        by_cases hb : b = v
        · subst hb; rw [hadjv c hbc]; exact ih.2 rfl
        · exact Relation.ReflTransGen.tail (ih.1 hb) (hadj' b c hb hc hbc)
      · intro hc; subst hc
        by_cases hb : b = c
        · subst hb; exact ih.2 rfl
        · rw [← hadjv b (adj_symm hbc)]; exact ih.1 hb
  have hsub : ∀ x ∈ vertexSet α', x ∈ vertexSet α := by
    intro x hx; rw [mem_vertexSet_iff] at hx ⊢
    unfold deg at hx ⊢
    exact lt_of_lt_of_le hx (Finset.sum_le_sum fun e _ => Nat.mul_le_mul_right _ (hα'le e))
  have hvV : v ∈ vertexSet α := by rw [mem_vertexSet_iff, hv]; omega
  have hVα : vertexSet α = insert v (insert w (vertexSet α')) := by
    rw [show vertexSet α = vertexSet (α' + edgeIdx v w) from congrArg vertexSet hαeq,
      vertexSet_add, vertexSet_edgeIdx]
    ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; rw [or_comm, or_assoc]
  refine ⟨w, α', hvw, hαeq, hvα', ?_, ?_, hVα⟩
  · intro x hx y hy
    have hxv : x ≠ v := fun h => hvα' (h ▸ hx)
    have hyv : y ≠ v := fun h => hvα' (h ▸ hy)
    exact (claim x hxv y (hc x (hsub x hx) y (hsub y hy))).1 hyv
  · by_cases h0 : α' = 0
    · exact Or.inl h0
    · right
      obtain ⟨e, he⟩ : ∃ e, α' e ≠ 0 := by
        by_contra h; simp only [not_exists, not_not] at h; exact h0 (funext h)
      have hx : e.1.1 ∈ vertexSet α' := by
        unfold vertexSet; rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, e, Nat.pos_of_ne_zero he, Or.inl rfl⟩
      have hxv : e.1.1 ≠ v := fun h => hvα' (h ▸ hx)
      exact rtg_mem ((claim _ hxv v (hc _ (hsub _ hx) v hvV)).2 rfl) hx

lemma card_peel {n : ℕ} {α α' : Edge n → ℕ} {v w : Fin n} (hvw : v ≠ w) (hvα' : v ∉ vertexSet α')
    (h0 : α' = 0 ∨ w ∈ vertexSet α') (hV : vertexSet α = insert v (insert w (vertexSet α'))) :
    (α' = 0 ∧ (vertexSet α).card = 2) ∨ (α' ≠ 0 ∧ w ∈ vertexSet α' ∧
      vertexSet α = insert v (vertexSet α') ∧ (vertexSet α).card = (vertexSet α').card + 1) := by
  by_cases ha : α' = 0
  · left; refine ⟨ha, ?_⟩
    rw [hV, ha, vertexSet_zero]; simp [hvw]
  · right
    have hw : w ∈ vertexSet α' := h0.resolve_left ha
    have : vertexSet α = insert v (vertexSet α') := by rw [hV, Finset.insert_eq_of_mem hw]
    exact ⟨ha, hw, this, by rw [this, Finset.card_insert_of_notMem hvα']⟩

lemma conn_card_aux (m : ℕ) : ∀ {n : ℕ} (α : Edge n → ℕ), absIdx α = m → α ≠ 0 → IsConnected α →
    (vertexSet α).card ≤ absIdx α + 1 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n α hm hα hc
  by_cases hleaf : ∃ v ∈ vertexSet α, deg α v = 1
  · obtain ⟨v, -, hv⟩ := hleaf
    obtain ⟨w, α', hvw, hαeq, hvα', hc', h0, hV⟩ := peel α hc v hv
    have habs : absIdx α = absIdx α' + 1 := by rw [hαeq, absIdx_add, absIdx_edgeIdx]
    rcases card_peel hvw hvα' h0 hV with ⟨ha, hcard⟩ | ⟨ha, -, -, hcard⟩
    · rw [hcard, habs]; omega
    · have := ih (absIdx α') (by omega) α' rfl ha hc'
      omega
  · simp only [not_exists, not_and] at hleaf
    have h2 : ∀ v ∈ vertexSet α, 2 ≤ deg α v := by
      intro v hv
      have := (mem_vertexSet_iff α v).1 hv
      have := hleaf v hv; omega
    have := Finset.card_nsmul_le_sum (vertexSet α) (deg α) 2 h2
    rw [deg_sum_vertexSet, smul_eq_mul] at this
    omega

lemma conn_card' {n : ℕ} (α : Edge n → ℕ) (hα : α ≠ 0) (hc : IsConnected α) :
    (vertexSet α).card ≤ absIdx α + 1 := conn_card_aux _ α rfl hα hc

/-- A tree has a nonroot leaf. -/
lemma tree_leaf {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (hα : InTrees α) (hr : r ∈ vertexSet α) :
    ∃ v ∈ vertexSet α, v ≠ r ∧ deg α v = 1 := by
  by_contra hno
  simp only [not_exists, not_and] at hno
  have h2 : ∀ v ∈ (vertexSet α).erase r, 2 ≤ deg α v := by
    intro v hv
    obtain ⟨hvr, hv⟩ := Finset.mem_erase.1 hv
    have := (mem_vertexSet_iff α v).1 hv
    have := hno v hv hvr; omega
  have hs : ((vertexSet α).card - 1) * 2 ≤ ∑ x ∈ (vertexSet α).erase r, deg α x := by
    have := Finset.card_nsmul_le_sum _ (deg α) 2 h2
    rwa [smul_eq_mul, Finset.card_erase_of_mem hr] at this
  have hsum : ∑ x ∈ (vertexSet α).erase r, deg α x + deg α r = 2 * absIdx α := by
    rw [Finset.sum_erase_add _ _ hr, deg_sum_vertexSet]
  have hrpos := (mem_vertexSet_iff α r).1 hr
  have hT := hα.2.2
  have : 1 ≤ (vertexSet α).card := Finset.card_pos.2 ⟨r, hr⟩
  have e1 : ((vertexSet α).card - 1) * 2 = 2 * absIdx α := by omega
  omega

lemma tree_attached_aux (m : ℕ) : ∀ {n : ℕ} (r : Fin n) (α : Edge n → ℕ), absIdx α = m →
    InTrees α → r ∈ vertexSet α → Attached {r} α := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n r α hm hα hr
  obtain ⟨v, -, hvr, hv⟩ := tree_leaf r α hα hr
  obtain ⟨w, α', hvw, hαeq, hvα', hc', h0, hV⟩ := peel α hα.2.1 v hv
  have habs : absIdx α = absIdx α' + 1 := by rw [hαeq, absIdx_add, absIdx_edgeIdx]
  rw [hαeq]
  rcases card_peel hvw hvα' h0 hV with ⟨ha, hcard⟩ | ⟨ha, hw, hV', hcard⟩
  · subst ha
    have hrw : r = w := by
      rw [hV, vertexSet_zero] at hr; simp at hr
      rcases hr with h | h
      · exact absurd h.symm hvr
      · exact h
    subst hrw
    refine Attached.step v r Attached.zero (Or.inl (Finset.mem_singleton_self r)) ?_ ?_
    · simpa using hvr
    · rw [vertexSet_zero]; simp
  · have hr' : r ∈ vertexSet α' := by
      rw [hV'] at hr; rcases Finset.mem_insert.1 hr with h | h
      · exact absurd h.symm hvr
      · exact h
    have hT : InTrees α' := ⟨ha, hc', by have := hα.2.2; omega⟩
    have := ih (absIdx α') (by omega) r α' rfl hT hr'
    exact Attached.step v w this (Or.inr hw) (by simpa using hvr) hvα'

lemma core_decomp_aux (m : ℕ) : ∀ {n : ℕ} (r : Fin n) (α : Edge n → ℕ), absIdx α = m →
    InJ α → r ∈ vertexSet α → ∃ γ F : Edge n → ℕ, IsRootedCore r γ ∧
      Attached (vertexSet γ ∪ {r}) F ∧ α = γ + F ∧ excess γ = excess α := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro n r α hm hα hr
  by_cases hleaf : ∃ v ∈ vertexSet α, v ≠ r ∧ deg α v = 1
  · obtain ⟨v, -, hvr, hv⟩ := hleaf
    obtain ⟨w, α', hvw, hαeq, hvα', hc', h0, hV⟩ := peel α hα.2.1 v hv
    have habs : absIdx α = absIdx α' + 1 := by rw [hαeq, absIdx_add, absIdx_edgeIdx]
    rcases card_peel hvw hvα' h0 hV with ⟨ha, hcard⟩ | ⟨ha, hw, hV', hcard⟩
    · exfalso
      have := hα.2.2
      unfold excess at this
      rw [hcard, habs, ha, absIdx_zero] at this
      norm_num at this
    · have hex : excess α' = excess α := by
        unfold excess; rw [habs, hcard]; push_cast; ring
      have hr' : r ∈ vertexSet α' := by
        rw [hV'] at hr; rcases Finset.mem_insert.1 hr with h | h
        · exact absurd h.symm hvr
        · exact h
      obtain ⟨γ, F, hγ, hF, hαF, hexγ⟩ :=
        ih (absIdx α') (by omega) r α' rfl ⟨ha, hc', hex ▸ hα.2.2⟩ hr'
      have hVα' : vertexSet α' = vertexSet γ ∪ vertexSet F := by rw [hαF, vertexSet_add]
      refine ⟨γ, F + edgeIdx v w, hγ, ?_, ?_, hexγ.trans hex⟩
      · refine Attached.step v w hF ?_ ?_ ?_
        · have : w ∈ vertexSet γ ∪ vertexSet F := hVα' ▸ hw
          rcases Finset.mem_union.1 this with h | h
          · exact Or.inl (Finset.mem_union_left _ h)
          · exact Or.inr h
        · intro h
          rcases Finset.mem_union.1 h with h | h
          · exact hvα' (hVα' ▸ Finset.mem_union_left _ h)
          · exact hvr (Finset.mem_singleton.1 h)
        · intro h; exact hvα' (hVα' ▸ Finset.mem_union_right _ h)
      · rw [hαeq, hαF, add_assoc]
  · simp only [not_exists, not_and] at hleaf
    refine ⟨α, 0, ⟨hα.2.1, hr, ?_⟩, Attached.zero, by simp, rfl⟩
    intro i hi hir
    have := (mem_vertexSet_iff α i).1 hi
    have := hleaf i hi hir; omega

end AMPLD_FG

open AMPLowDeg.RankOne AMPLD_FG

theorem solution (n : ℕ) (r : Fin n) (α : Edge n → ℕ) (hα : InJ α) (hr : r ∈ vertexSet α) :
    ∃ γ F : Edge n → ℕ, IsRootedCore r γ ∧ Attached (vertexSet γ ∪ {r}) F ∧ α = γ + F ∧
      excess γ = excess α := core_decomp_aux _ r α rfl hα hr
