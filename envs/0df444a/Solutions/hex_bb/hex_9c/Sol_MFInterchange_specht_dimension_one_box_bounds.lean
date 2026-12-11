-- Prove2me | solution 1 for MFInterchange.specht_dimension_one_box_bounds
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:12:43.639749+00:00
-- url     : https://prove2.me/submissions/18178e06-6771-48ab-87ee-f081c745b043

import Definitions.hex_e3.hex_30.Def_MFInterchange_Model
import Theorems.hex_d5.hex_3b.Thm_MixedCloning_Optimal_spechtSpace_finrank

open MFInterchange QAlgorithms.Schur
noncomputable section
namespace InterchangePort
attribute [local instance] Classical.propDecidable

private abbrev Std (L : YoungDiagram) (n : ℕ) :=
  {T : L.cells → Fin n // Function.Bijective T ∧
    (∀ a b : ↥L.cells, a.val.1 = b.val.1 → a.val.2 < b.val.2 → T a < T b) ∧
    (∀ a b : ↥L.cells, a.val.2 = b.val.2 → a.val.1 < b.val.1 → T a < T b)}

/-- The Specht space is independent of the bound placed on the number of
rows. Transport MixedCloning's proved standard-tableau theorem along it. -/
private theorem dimW_std {d n : ℕ} (lam : Omega d n) :
    dimW lam = Fintype.card (Std lam.val n) := by
  let L : Omega n n := ⟨lam.val,lam.property.1,by
    calc
      _ = (lam.val.col 0).card := lam.val.colLen_eq_card
      _ ≤ lam.val.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ = n := lam.property.1⟩
  have h := MixedCloning.Optimal.spechtSpace_finrank n L
  change dimW lam = Fintype.card (Std lam.val lam.val.card) at h
  rw [lam.property.1] at h
  exact h

private theorem std_delete {m : ℕ} (A B : YoungDiagram) (hA : A.card = m)
    (inc : ↥A.cells → ↥B.cells) (hinc : ∀ u, (inc u).val = u.val)
    (a : ↥B.cells) (ha : a.val ∉ A.cells)
    (cover : ∀ c : ↥B.cells, c = a ∨ ∃ u, inc u = c) :
    Fintype.card (Std B (m+1)) ≤ (m+1) * Fintype.card (Std A m) := by
  classical
  have encode (T : Std B (m+1)) : ∃ y : Fin (m+1) × Std A m,
      y.1 = T.val a ∧ ∀ c, y.1.succAbove (y.2.val c) = T.val (inc c) := by
    let p := T.val a
    have hne (u : ↥A.cells) : T.val (inc u) ≠ p := by
      intro e
      have ec := congrArg Subtype.val (T.property.1.1 e)
      rw [hinc] at ec
      exact ha (ec ▸ u.property)
    let drop (u : ↥A.cells) : Fin m := (finSuccAboveEquiv p).symm ⟨T.val (inc u),hne u⟩
    have back (u : ↥A.cells) : p.succAbove (drop u) = T.val (inc u) :=
      congrArg Subtype.val ((finSuccAboveEquiv p).apply_symm_apply ⟨T.val (inc u),hne u⟩)
    refine ⟨⟨p,⟨drop,?_,?_,?_⟩⟩,rfl,back⟩
    · apply (Fintype.bijective_iff_injective_and_card _).2
      refine ⟨?_,by simpa using hA⟩
      intro c e he
      have h := congrArg p.succAbove he
      rw [back,back] at h
      exact Subtype.ext (by simpa only [hinc] using congrArg Subtype.val (T.property.1.1 h))
    · intro c e hr hc
      apply (Fin.succAbove_lt_succAbove_iff (p := p)).mp
      rw [back,back]
      exact T.property.2.1 _ _ (by simpa only [hinc] using hr) (by simpa only [hinc] using hc)
    · intro c e hc hr
      apply (Fin.succAbove_lt_succAbove_iff (p := p)).mp
      rw [back,back]
      exact T.property.2.2 _ _ (by simpa only [hinc] using hc) (by simpa only [hinc] using hr)
  choose f hf using encode
  have fi : Function.Injective f := by
    intro T U e
    apply Subtype.ext
    funext c
    rcases cover c with rfl | ⟨u,rfl⟩
    · exact (hf T).1.symm.trans ((congrArg Prod.fst e).trans (hf U).1)
    · rw [←(hf T).2,←(hf U).2,e]
  simpa using Fintype.card_le_of_injective f fi

/-- The opposite injection extends the old numbering by placing the largest
symbol in the added corner. -/
private theorem std_extend {m : ℕ} (A B : YoungDiagram) (hB : B.card = m+1)
    (inc : ↥A.cells → ↥B.cells) (hinc : ∀ u, (inc u).val = u.val)
    (a : ↥B.cells)
    (cover : ∀ c : ↥B.cells, c = a ∨ ∃ u, inc u = c) :
    Fintype.card (Std A m) ≤ Fintype.card (Std B (m+1)) := by
  classical
  have outside {c : ↥B.cells} (h : c.val ∉ A.cells) : c = a := by
    rcases cover c with h' | ⟨u,rfl⟩
    · exact h'
    · exact (h ((hinc u).symm ▸ u.property)).elim
  have encode (T : Std A m) : ∃ U : Std B (m+1), ∀ c, U.val (inc c) = (T.val c).castSucc := by
    let f (c : ↥B.cells) : Fin (m+1) :=
      if h : c.val ∈ A.cells then (T.val ⟨c.val,h⟩).castSucc else Fin.last m
    have ord {x y : ↥B.cells} (hne : x ≠ y) (hxy : x.val ≤ y.val)
        (o : ∀ hx hy, T.val ⟨x.val,hx⟩ < T.val ⟨y.val,hy⟩) : f x < f y := by
      by_cases hy : y.val ∈ A.cells
      · have hx : x.val ∈ A.cells := A.isLowerSet hxy hy
        simpa only [f,dif_pos hx,dif_pos hy,Fin.castSucc_lt_castSucc_iff] using o hx hy
      · have hx : x.val ∈ A.cells := by
          by_contra h
          exact hne ((outside h).trans (outside hy).symm)
        simpa only [f,dif_pos hx,dif_neg hy] using Fin.castSucc_lt_last (T.val ⟨x.val,hx⟩)
    refine ⟨⟨f,?_,?_,?_⟩,?_⟩
    · apply (Fintype.bijective_iff_injective_and_card _).2
      refine ⟨?_,by simpa using hB⟩
      intro x y h
      by_cases hx : x.val ∈ A.cells <;> by_cases hy : y.val ∈ A.cells
      · simp only [f,dif_pos hx,dif_pos hy,Fin.castSucc_inj] at h
        exact Subtype.ext (congrArg (fun u : ↥A.cells => u.val) (T.property.1.1 h))
      · simp only [f,dif_pos hx,dif_neg hy] at h
        exact ((Fin.castSucc_lt_last _).ne h).elim
      · simp only [f,dif_neg hx,dif_pos hy] at h
        exact ((Fin.castSucc_lt_last _).ne h.symm).elim
      · exact (outside hx).trans (outside hy).symm
    · intro x y hi hj
      exact ord (by rintro rfl; exact lt_irrefl _ hj) ⟨hi.le,hj.le⟩
        fun hx hy => T.property.2.1 _ _ hi hj
    · intro x y hj hi
      exact ord (by rintro rfl; exact lt_irrefl _ hi) ⟨hi.le,hj.le⟩
        fun hx hy => T.property.2.2 _ _ hj hi
    · intro u
      have hv : (inc u).val ∈ A.cells := (hinc u).symm ▸ u.property
      simp only [f,dif_pos hv,Fin.castSucc_inj]
      exact congrArg T.val (Subtype.ext (hinc u))
  choose f hf using encode
  apply Fintype.card_le_of_injective f
  intro T U e
  apply Subtype.ext
  funext c
  apply Fin.castSucc_injective m
  rw [←hf T,←hf U,e]

theorem specht_dimension_one_box_bounds {d n : ℕ} (hn : 0 < n) (nu : Omega d (n-1))
    (lam : Omega d n) (h : IsRemoval nu lam) :
    dimW nu ≤ dimW lam ∧ dimW lam ≤ n * dimW nu := by
  cases n with
  | zero => omega
  | succ m =>
    rw [dimW_std,dimW_std]
    obtain ⟨a,ha,he⟩ := Finset.exists_eq_insert_iff.mpr
      (show nu.val.cells ⊆ lam.val.cells ∧ nu.val.cells.card + 1 = lam.val.cells.card from
        ⟨h,by have hs := nu.property.1; have ht := lam.property.1; change nu.val.card + 1 = lam.val.card; omega⟩)
    let inc (u : ↥nu.val.cells) : ↥lam.val.cells := ⟨u.val,h u.property⟩
    let corner : ↥lam.val.cells := ⟨a,by rw [←he]; simp⟩
    have cover (c : ↥lam.val.cells) : c = corner ∨ ∃ u, inc u = c := by
      have hm : c.val ∈ insert a nu.val.cells := (congrArg (fun A : Finset (ℕ × ℕ) => c.val ∈ A) he).mpr c.property
      rcases Finset.mem_insert.mp hm with hc | hc
      · exact Or.inl (Subtype.ext hc)
      · exact Or.inr ⟨⟨c.val,hc⟩,rfl⟩
    exact ⟨std_extend nu.val lam.val lam.property.1 inc (fun _ => rfl) corner cover,
      std_delete nu.val lam.val nu.property.1 inc (fun _ => rfl) corner ha cover⟩

end InterchangePort

open InterchangePort in
theorem solution {d n : ℕ} (hn : 0 < n) (nu : Omega d (n-1)) (lam : Omega d n)
    (h : IsRemoval nu lam) : dimW nu ≤ dimW lam ∧ dimW lam ≤ n * dimW nu :=
  specht_dimension_one_box_bounds hn nu lam h
