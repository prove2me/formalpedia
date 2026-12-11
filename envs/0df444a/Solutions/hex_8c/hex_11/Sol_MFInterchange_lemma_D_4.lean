-- Prove2me | solution 1 for MFInterchange.lemma_D_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T02:27:27.778849+00:00
-- url     : https://prove2.me/submissions/92b01eb8-3f18-40b0-b9b2-e0e5dfa47cd0

/- The row-length bound follows the Apache-2.0 PaperLib proof in
Combinatorics/Enumerative/PartitionCrank/Basic.lean. -/
import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy

namespace InterchangePort
open MFInterchange

private theorem row_bounded {d n : ℕ} (lam : Omega d n) (i : ℕ) :
    lam.val.rowLen i ≤ n := by
  calc
    _ = (lam.val.row i).card := lam.val.rowLen_eq_card
    _ ≤ lam.val.card := Finset.card_le_card (Finset.filter_subset _ _)
    _ = n := lam.property.1

/-- With the lower rows fixed, comparing top-row lengths compares the entire
shapes. Equal total size forces the two shapes to agree. -/
private theorem eq_of_lower_rows {d n : ℕ} (lam mu : Omega (d+1) n)
    (ht : lam.val.rowLen 0 ≤ mu.val.rowLen 0)
    (hr : ∀ i : Fin d, lam.val.rowLen (i.val+1) = mu.val.rowLen (i.val+1)) :
    lam = mu := by
  apply Subtype.ext
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le _ (by
    change mu.val.card ≤ lam.val.card
    rw [mu.property.1,lam.property.1])
  rintro ⟨i,j⟩ hij
  change (i,j) ∈ mu.val
  have hu : (i,j) ∈ lam.val := hij
  have hj := YoungDiagram.mem_iff_lt_rowLen.mp hu
  apply YoungDiagram.mem_iff_lt_rowLen.mpr
  cases i with
  | zero => exact hj.trans_le ht
  | succ k =>
    have h0 := YoungDiagram.mem_iff_lt_colLen.mp (lam.val.up_left_mem le_rfl (Nat.zero_le j) hu)
    have hd := lam.property.2
    exact (hr ⟨k,by omega⟩) ▸ hj

/-- The state-count bound in Lemma D.4, valid for every positive local
dimension and every number of boxes. Encode the lower rows in base n+1. -/
theorem young_graph_vertex_count (d n : ℕ) (hd : 1 ≤ d) :
    Fintype.card (Omega d n) ≤ (n+1)^(d-1) := by
  cases d with
  | zero => omega
  | succ d =>
    let f (lam : Omega (d+1) n) (i : Fin d) : Fin (n+1) :=
      ⟨lam.val.rowLen (i.val+1),Nat.lt_succ_of_le (row_bounded lam _)⟩
    have hf : Function.Injective f := by
      intro lam mu he
      have hr (i : Fin d) : lam.val.rowLen (i.val+1) = mu.val.rowLen (i.val+1) :=
        congrArg Fin.val (congrFun he i)
      rcases le_total (lam.val.rowLen 0) (mu.val.rowLen 0) with h | h
      · exact eq_of_lower_rows lam mu h hr
      · exact (eq_of_lower_rows mu lam h fun i => (hr i).symm).symm
    simpa using Fintype.card_le_of_injective f hf

private theorem shape_rows_ext {d n : ℕ} {lam mu : Omega d n}
    (h : ∀ i, lam.val.rowLen i = mu.val.rowLen i) : lam = mu := by
  apply Subtype.ext
  apply SetLike.ext
  rintro ⟨i,j⟩
  simp only [YoungDiagram.mem_iff_lt_rowLen, h i]

private theorem removal_row {d n : ℕ} (hn : 0 < n) {nu : Omega d (n-1)} {lam : Omega d n}
    (h : IsRemoval nu lam) : ∃ i : Fin d, ∀ k : ℕ,
    lam.val.rowLen k = nu.val.rowLen k + (if k = i.val then 1 else 0) := by
  classical
  obtain ⟨a,ha,he⟩ := Finset.exists_eq_insert_iff.mpr
    (show nu.val.cells ⊆ lam.val.cells ∧ nu.val.cells.card + 1 = lam.val.cells.card from
      ⟨h, by have h₁ := nu.property.1; have h₂ := lam.property.1; change nu.val.card + 1 = lam.val.card; omega⟩)
  have hal : a ∈ lam.val := by change a ∈ lam.val.cells; rw [←he]; simp
  have ham := YoungDiagram.mem_iff_lt_colLen.mp
    (lam.val.up_left_mem (le_refl a.1) (Nat.zero_le a.2) hal)
  refine ⟨⟨a.1,ham.trans_le lam.property.2⟩,fun k => ?_⟩
  rw [YoungDiagram.rowLen_eq_card,YoungDiagram.rowLen_eq_card]
  unfold YoungDiagram.row
  rw [←he,Finset.filter_insert]
  by_cases hk : a.1 = k
  · subst k
    simp [ha]
  · simp [hk, Ne.symm hk]

/-- A neighbor is encoded by the source and destination rows of its single
transferred box. These rows are distinct since the neighbor differs from the
original shape. -/
theorem young_graph_degree {d n : ℕ} (hn : 0 < n) (lam : Omega d n) :
    (neighbors lam).card ≤ d*(d-1) := by
  classical
  let R := (Finset.univ : Finset (Fin d)).offDiag
  have encode (mu : ↥(neighbors lam)) :
      ∃ q : ↥R, ∀ k : ℕ, mu.val.val.rowLen k + (if k = q.val.1.val then 1 else 0) =
          lam.val.rowLen k + (if k = q.val.2.val then 1 else 0) := by
    have hm := (Finset.mem_filter.mp mu.property).2
    obtain ⟨nu,h₁,h₂⟩ := hm.2
    obtain ⟨i,hi⟩ := removal_row hn h₁
    obtain ⟨j,hj⟩ := removal_row hn h₂
    have hne : i ≠ j := by
      rintro rfl
      exact hm.1 (shape_rows_ext fun k => (hj k).trans (hi k).symm)
    refine ⟨⟨(i,j),by simp [R,hne]⟩, fun k => ?_⟩
    change _ + (if k = i.val then 1 else 0) = _ + (if k = j.val then 1 else 0)
    rw [hi,hj]
    omega
  choose f hf using encode
  have hfin : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply shape_rows_ext
    intro k
    have hx := hf x k
    rw [h] at hx
    exact Nat.add_right_cancel (hx.trans (hf y k).symm)
  have h := Finset.card_le_card_of_injective hfin
  simpa [R,Finset.offDiag_card,Nat.mul_sub_left_distrib] using h


private theorem shape_sdiff_nonempty {d n : ℕ} {lam mu : Omega d n} (h : lam ≠ mu) :
    (lam.val.cells \ mu.val.cells).Nonempty := by
  classical
  apply Finset.sdiff_nonempty.mpr
  intro hsub
  apply h
  apply Subtype.ext
  apply YoungDiagram.ext
  apply Finset.eq_of_subset_of_card_le hsub
  change mu.val.card ≤ lam.val.card
  rw [mu.property.1,lam.property.1]

private theorem weight_strict {a b : ℕ × ℕ} (h : a ≤ b) (hne : a ≠ b) :
    a.1+a.2 < b.1+b.2 := by
  have h₁ := h.1
  have h₂ := h.2
  by_contra! h'
  exact hne (Prod.ext (by omega) (by omega))

private theorem height_of_cell_subset {d n : ℕ} (s : YoungDiagram) (lam mu : Omega d n)
    (h : ∀ c ∈ s, c ∈ lam.val ∨ c ∈ mu.val) : s.colLen 0 ≤ d := by
  by_contra! hh
  rcases h (d,0) (YoungDiagram.mem_iff_lt_colLen.mpr hh) with hl | hm
  · exact (Nat.not_lt_of_ge lam.property.2) (YoungDiagram.mem_iff_lt_colLen.mp hl)
  · exact (Nat.not_lt_of_ge mu.property.2) (YoungDiagram.mem_iff_lt_colLen.mp hm)

/-- Exchange a maximal excess cell for a minimal missing cell. Both
intermediate shapes remain lower sets in the product order. -/
private theorem young_step_toward {d n : ℕ} (lam mu : Omega d n) (hne : lam ≠ mu) :
    ∃ rho : Omega d n, lam ≠ rho ∧ Adj lam rho ∧
       (rho.val.cells \ mu.val.cells).card < (lam.val.cells \ mu.val.cells).card := by
  classical
  let weight (p : ℕ × ℕ) := p.1+p.2
  obtain ⟨a,ha,hmax⟩ := Finset.exists_max_image _ weight (shape_sdiff_nonempty hne)
  obtain ⟨b,hb,hmin⟩ := Finset.exists_min_image _ weight (shape_sdiff_nonempty hne.symm)
  obtain ⟨haL,haM⟩ := Finset.mem_sdiff.mp ha
  obtain ⟨hbM,hbL⟩ := Finset.mem_sdiff.mp hb
  let mid : YoungDiagram := {
    cells := lam.val.cells.erase a
    isLowerSet := by
      intro y x hxy hy
      obtain ⟨hyne,hyL⟩ := Finset.mem_erase.mp hy
      apply Finset.mem_erase.mpr
      refine ⟨?_,lam.val.isLowerSet hxy hyL⟩
      rintro rfl
      have hyM : y ∉ mu.val.cells := fun hy => haM (mu.val.isLowerSet hxy hy)
      exact (not_lt_of_ge (hmax y (Finset.mem_sdiff.mpr ⟨hyL,hyM⟩))) (weight_strict hxy hyne.symm) }
  have hmid (x) : x ∈ mid ↔ x ≠ a ∧ x ∈ lam.val := Finset.mem_erase
  let top : YoungDiagram := {
    cells := insert b mid.cells
    isLowerSet := by
      intro y x hxy hy
      rcases Finset.mem_insert.mp hy with hyb | hy
      · subst y
        by_cases hx : x = b
        · exact Finset.mem_insert.mpr (Or.inl hx)
        · have hxM := mu.val.isLowerSet hxy hbM
          have hxL : x ∈ lam.val.cells := by
            by_contra hxL
            exact (not_lt_of_ge (hmin x (Finset.mem_sdiff.mpr ⟨hxM,hxL⟩))) (weight_strict hxy hx)
          have hxa : x ≠ a := fun he => haM (he ▸ hxM)
          exact Finset.mem_insert.mpr (Or.inr ((hmid _).mpr ⟨hxa,hxL⟩))
      · exact Finset.mem_insert.mpr (Or.inr (mid.isLowerSet hxy hy)) }
  have htop (x) : x ∈ top ↔ x = b ∨ x ∈ mid := Finset.mem_insert
  have mid_card : mid.card = n-1 := (Finset.card_erase_of_mem haL).trans (congrArg (·-1) lam.property.1)
  have mid_height := height_of_cell_subset mid lam mu (fun x hx => Or.inl ((hmid x).mp hx).2)
  have hbmid : b ∉ mid.cells := fun hx => hbL ((hmid _).mp hx).2
  have top_card : top.card = n := by
    change (insert b mid.cells).card = n
    rw [Finset.card_insert_of_notMem hbmid]
    change mid.card + 1 = n
    have hp := Finset.card_pos.mpr ⟨a,haL⟩
    change 0 < lam.val.card at hp
    rw [lam.property.1] at hp
    omega
  have top_height := height_of_cell_subset top lam mu (by
    intro x hx
    rcases (htop _).mp hx with rfl | h
    · exact Or.inr hbM
    · exact Or.inl ((hmid _).mp h).2)
  let rho : Omega d n := ⟨top,top_card,top_height⟩
  have hsets : rho.val.cells \ mu.val.cells = (lam.val.cells \ mu.val.cells).erase a := by
    ext x
    change x ∈ insert b (lam.val.cells.erase a) \ mu.val.cells ↔ _
    simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_insert]
    grind
  have hcount : (rho.val.cells \ mu.val.cells).card < (lam.val.cells \ mu.val.cells).card := by
    rw [hsets]
    exact Finset.card_erase_lt_of_mem ha
  refine ⟨rho,fun he => (lt_irrefl _ (he ▸ hcount)),⟨⟨mid,mid_card,mid_height⟩,?_,?_⟩,hcount⟩
  · exact fun _ hx => ((hmid _).mp hx).2
  · exact fun _ hx => (htop _).mpr (Or.inr hx)

private theorem young_path {d n : ℕ} (lam mu : Omega d n) :
    ∃ (l : ℕ) (eta : ℕ → Omega d n), l ≤ (lam.val.cells \ mu.val.cells).card ∧
      eta 0 = lam ∧ eta l = mu ∧
      ∀ j < l, eta j ≠ eta (j+1) ∧ Adj (eta j) (eta (j+1)) := by
  classical
  by_cases h : lam = mu
  · exact ⟨0,fun _ => lam,Nat.zero_le _,rfl,h,by simp⟩
  · obtain ⟨rho,hne,ha,hdec⟩ := young_step_toward lam mu h
    obtain ⟨l,eta,hl,he0,hel,he⟩ := young_path rho mu
    refine ⟨l+1,(fun j => Nat.casesOn j lam eta),by omega,rfl,hel,?_⟩
    rintro (_ | j) hj
    · simpa [he0] using (show lam ≠ rho ∧ Adj lam rho from ⟨hne,ha⟩)
    · exact he j (by omega)
termination_by (lam.val.cells \ mu.val.cells).card
decreasing_by exact hdec

/-- The directed exchange path has length at most n, hence at most the
mission's stated 2n. -/
theorem young_graph_diameter {d n : ℕ} (lam mu : Omega d n) :
    ∃ (l : ℕ) (eta : ℕ → Omega d n), l ≤ n ∧ eta 0 = lam ∧ eta l = mu ∧
      ∀ j < l, eta j ≠ eta (j+1) ∧ Adj (eta j) (eta (j+1)) := by
  obtain ⟨l,eta,hl,hs,ht,he⟩ := young_path lam mu
  exact ⟨l,eta,hl.trans ((Finset.card_le_card Finset.sdiff_subset).trans_eq lam.property.1),hs,ht,he⟩

end InterchangePort

open MFInterchange InterchangePort

/-- Lemma D.4 in the exact mission coordinates. -/
theorem solution (d n : ℕ) (hd : 3 ≤ d) (hn : 2 ≤ n) :
    Fintype.card (Omega d n) ≤ (n + 1) ^ (d - 1) ∧
    (∀ lam : Omega d n, (neighbors lam).card ≤ d * (d - 1)) ∧
    ∀ lam μ : Omega d n, ∃ (ℓ : ℕ) (η : ℕ → Omega d n), ℓ ≤ 2 * n ∧ η 0 = lam ∧ η ℓ = μ ∧
      ∀ j < ℓ, η j ≠ η (j + 1) ∧ Adj (η j) (η (j + 1)) := by
  refine ⟨young_graph_vertex_count d n (by omega),young_graph_degree (by omega),?_⟩
  intro lam mu
  obtain ⟨l,eta,hl,hs,ht,he⟩ := young_graph_diameter lam mu
  exact ⟨l,eta,by omega,hs,ht,he⟩
