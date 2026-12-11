-- Prove2me | solution 1 for MFInterchange.schur_dimension_one_box_bounds
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:07:41.969005+00:00
-- url     : https://prove2.me/submissions/f3d4067b-5502-4ff6-94b2-206b27b82e36

import Definitions.hex_e3.hex_30.Def_MFInterchange_Model
import Theorems.hex_d3.hex_f1.Thm_KWSpectrum_Estimator_eq_20

noncomputable section
open QAlgorithms QAlgorithms.Schur MFInterchange
namespace InterchangePort
attribute [local instance] Classical.propDecidable

/-- The physical Schur dimension is exactly the number of its semistandard
fillings. Evaluate the public Keyl–Werner character formula at the identity. -/
theorem dimV_tableaux {d n : ℕ} (lam : Omega d n) :
    dimV lam = (Finset.univ.filter (IsSemistandardFilling lam)).card := by
  classical
  have hk : piKron n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
    ext x y
    simp [piKron, Matrix.one_apply, Finset.prod_boole, funext_iff]
  have hp : polynomialRepresentation lam 1 = LinearMap.id := by
    apply LinearMap.ext
    intro v
    simp only [polynomialRepresentation,hk,LinearMap.comp_apply,Submodule.coe_subtype,
      ContinuousLinearMap.coe_coe,LinearMap.id_apply]
    have hlin : Matrix.toEuclideanLin (1 : Matrix (Fin n → Fin d) (Fin n → Fin d) ℂ) = LinearMap.id := by
      ext w i
      simp
    rw [hlin]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self v
  have h := KWSpectrum.Estimator.eq_20 lam 1 (one_mem _) (fun _ => 1)
  simp [hp, schurPolynomial, LinearMap.trace_id] at h
  exact_mod_cast h

/-- Removing a fixed corner from a semistandard tableau preserves its filling
conditions; the discarded symbol and the restricted tableau recover it. -/
theorem dimV_removal_upper {d n : ℕ} (hn : 0 < n) {nu : Omega d (n-1)}
    {lam : Omega d n} (h : IsRemoval nu lam) : dimV lam ≤ d * dimV nu := by
  classical
  obtain ⟨a,ha,he⟩ := Finset.exists_eq_insert_iff.mpr
    (show nu.val.cells ⊆ lam.val.cells ∧ nu.val.cells.card + 1 = lam.val.cells.card from
      ⟨h,by have hs := nu.property.1; have ht := lam.property.1; change nu.val.card + 1 = lam.val.card; omega⟩)
  let corner : lam.val.cells := ⟨a, by rw [←he]; simp⟩
  let incl (c : nu.val.cells) : lam.val.cells := ⟨c.val,h c.property⟩
  let S (p : ℕ) (L : Omega d p) := Finset.univ.filter (IsSemistandardFilling L)
  let f (T : ↥(S n lam)) : Fin d × ↥(S (n-1) nu) :=
    (T.val corner, ⟨fun c => T.val (incl c),Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,fun c e => (Finset.mem_filter.mp T.property).2 (incl c) (incl e)⟩⟩)
  have hf : Function.Injective f := by
    intro T U e
    apply Subtype.ext
    funext c
    by_cases hc : c.val = a
    · have hc' : c = corner := Subtype.ext hc
      exact hc' ▸ congrArg Prod.fst e
    · have hmem : c.val ∈ insert a nu.val.cells := (congrArg (fun A : Finset (ℕ × ℕ) => c.val ∈ A) he).mpr c.property
      rw [Finset.mem_insert] at hmem
      let k : nu.val.cells := ⟨c.val,hmem.resolve_left hc⟩
      exact congrFun (congrArg (fun z : Fin d × ↥(S (n-1) nu) => z.2.val) e) k
  rw [dimV_tableaux,dimV_tableaux]
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

end InterchangePort

namespace InterchangePort
/-- Insert the k-th entry of the left column into the right column at the
same row. Below that row the old entries move down by one. -/
def insertColumn (L R : ℕ → ℕ) (k i : ℕ) : ℕ :=
  if i < k then R i else if i = k then L k else R (i-1)

/-- Place a new entry in a strictly increasing column of length r. Weak row
order is maintained on its left, while none of its old rows increases.
Deleting entry k recovers the old column. -/
theorem exists_insertColumn {r : ℕ} (L R : ℕ → ℕ)
    (hL : ∀ i, i < r → L i < L (i+1)) (hR : ∀ i, i+1 < r → R i < R (i+1))
    (hLR : ∀ i, i < r → L i ≤ R i) :
    ∃ k ≤ r,
      (∀ i, i ≤ r → L i ≤ insertColumn L R k i) ∧
      (∀ i, i < r → insertColumn L R k i ≤ R i) ∧
      (∀ i, i < r → insertColumn L R k i < insertColumn L R k (i+1)) := by
  let bad := (Finset.range (r+1)).filter fun i => i = 0 ∨ R (i-1) < L i
  have h0 : 0 ∈ bad := by simp [bad]
  let k := bad.max' ⟨0,h0⟩
  have hk := Finset.mem_filter.mp (bad.max'_mem ⟨0,h0⟩)
  have hkr : k ≤ r := by simpa [k,Nat.lt_succ_iff] using Finset.mem_range.mp hk.1
  have after (i : ℕ) (hi : k < i) (hir : i ≤ r) : L i ≤ R (i-1) := by
    by_contra! hv
    have mem : i ∈ bad := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),Or.inr hv⟩
    exact Nat.not_le_of_lt hi (bad.le_max' i mem)
  refine ⟨k,hkr,?_,?_,?_⟩
  · intro i hi
    rcases lt_trichotomy i k with h | h | h
    · simpa [insertColumn,h] using hLR i (by omega)
    · simp [insertColumn,h]
    · simpa [insertColumn,Nat.not_lt_of_gt h,Nat.ne_of_gt h] using after i h hi
  · intro i hi
    rcases lt_trichotomy i k with h | h | h
    · simp [insertColumn,h]
    · simpa [insertColumn,h] using hLR i hi
    · have hs : i-1+1=i := by omega
      have hr := hR (i-1) (by omega)
      simpa [insertColumn,Nat.not_lt_of_gt h,Nat.ne_of_gt h,hs] using hr.le
  · intro i hi
    by_cases hb : i+1 < k
    · have hb' : i < k := by omega
      simpa [insertColumn,hb,hb'] using hR i (by omega)
    by_cases he : i+1 = k
    · have hb' : i < k := by omega
      have hcut : R i < L k := by
        rcases hk.2 with h | h
        · change k = 0 at h
          omega
        · change R (k-1) < L k at h
          simpa [←he] using h
      simpa [insertColumn,hb',he] using hcut
    by_cases he' : i = k
    · subst i
      have hnext := after (k+1) (by omega) (by omega)
      have hlt := hL k hi
      simpa [insertColumn] using hlt.trans_le (by simpa using hnext)
    · have hb' : k < i := by omega
      have hs : i-1+1=i := by omega
      have hr := hR (i-1) (by omega)
      simpa [insertColumn,Nat.not_lt_of_gt hb',he',hb,he,hs] using hr

end InterchangePort


namespace InterchangePort
attribute [local instance] Classical.propDecidable
open QAlgorithms.Schur

/-- A filling extended by zero outside its diagram. The values on the diagram
are the original alphabet indices. -/
private def entry {L : YoungDiagram} {d : ℕ} (T : L.cells → Fin d) (i j : ℕ) : ℕ :=
  if h : (i,j) ∈ L.cells then (T ⟨(i,j),h⟩).val else 0

private theorem entry_lt {L : YoungDiagram} {d : ℕ} (T : L.cells → Fin d)
    {i j : ℕ} (h : (i,j) ∈ L) : entry T i j < d := by
  simp [entry,h]

private theorem entry_row {d n : ℕ} {lam : Partition d n} {T : lam.val.cells → Fin d}
    (hT : IsSemistandardFilling lam T) {i j k : ℕ} (hj : j ≤ k) (hk : (i,k) ∈ lam.val) :
    entry T i j ≤ entry T i k := by
  have h := lam.val.up_left_mem (le_refl i) hj hk
  rcases eq_or_lt_of_le hj with rfl | hj
  · rfl
  · simpa [entry,h,hk] using
      (hT ⟨(i,j),h⟩ ⟨(i,k),hk⟩).1 rfl hj

private theorem entry_col {d n : ℕ} {lam : Partition d n} {T : lam.val.cells → Fin d}
    (hT : IsSemistandardFilling lam T) {i j k : ℕ} (hi : i < k) (hk : (k,j) ∈ lam.val) :
    entry T i j < entry T k j := by
  have h := lam.val.up_left_mem hi.le (le_refl j) hk
  simpa [entry,h,hk] using
    (hT ⟨(i,j),h⟩ ⟨(k,j),hk⟩).2 rfl hi

private theorem row_index_le_entry {d n : ℕ} {lam : Partition d n} {T : lam.val.cells → Fin d}
    (hT : IsSemistandardFilling lam T) {i j : ℕ} (h : (i,j) ∈ lam.val) : i ≤ entry T i j := by
  induction i with
  | zero => omega
  | succ i ih =>
    have hb := ih (lam.val.up_left_mem (Nat.le_succ _) (le_refl j) h)
    have hs := entry_col hT (Nat.lt_succ_self i) h
    exact Nat.succ_le_of_lt (hb.trans_lt hs)

/-- Coordinates and rectangle of the unique cell added by a one-box inclusion. -/
private theorem one_box_cells {d n : ℕ} (hn : 0 < n) {nu : Partition d (n-1)}
    {lam : Partition d n} (h : nu.val ≤ lam.val) :
    ∃ r s : ℕ, r < d ∧ (r,s) ∈ lam.val ∧
      (∀ i j, (i,j) ∈ nu.val ↔ (i,j) ∈ lam.val ∧ (i,j) ≠ (r,s)) ∧
      (∀ i, (i,s) ∈ lam.val → i ≤ r) ∧ (∀ j, (r,j) ∈ lam.val → j ≤ s) := by
  obtain ⟨⟨r,s⟩,ha,he⟩ := Finset.exists_eq_insert_iff.mpr
    (show nu.val.cells ⊆ lam.val.cells ∧ nu.val.cells.card + 1 = lam.val.cells.card from
      ⟨h,by have hs := nu.property.1; have ht := lam.property.1; change nu.val.card + 1 = lam.val.card; omega⟩)
  have ham : (r,s) ∈ lam.val := by change _ ∈ lam.val.cells; rw [←he]; simp
  have hr := (YoungDiagram.mem_iff_lt_colLen.mp (lam.val.up_left_mem (le_refl r) (Nat.zero_le s) ham)).trans_le lam.property.2
  have hd (i j : ℕ) : (i,j) ∈ nu.val ↔ (i,j) ∈ lam.val ∧ (i,j) ≠ (r,s) := by
    change _ ∈ nu.val.cells ↔ _ ∈ lam.val.cells ∧ _
    rw [←he,Finset.mem_insert]
    constructor
    · exact fun hi => ⟨Or.inr hi,fun eq => ha (eq ▸ hi)⟩
    · exact fun ⟨hi,hne⟩ => hi.resolve_left hne
  refine ⟨r,s,hr,ham,hd,?_,?_⟩
  · intro i hi
    by_contra! hlt
    have hm := (hd i s).2 ⟨hi,by simp [hlt.ne']⟩
    exact ha (nu.val.up_left_mem hlt.le (le_refl s) hm)
  · intro j hj
    by_contra! hlt
    have hm := (hd r j).2 ⟨hj,by simp [hlt.ne']⟩
    exact ha (nu.val.up_left_mem (le_refl r) hlt.le hm)


private theorem extend_single_column {d n : ℕ} {nu : Partition d (n-1)} {lam : Partition d n}
    {r s : ℕ} (hr : r < d) (ha : (r,s) ∈ lam.val)
    (hbox : ∀ i j, (i,j) ∈ nu.val ↔ (i,j) ∈ lam.val ∧ (i,j) ≠ (r,s))
    (hcol : ∀ i, (i,s) ∈ lam.val → i ≤ r)
    {T : nu.val.cells → Fin d} (hT : IsSemistandardFilling nu T) :
    ∃ k : Fin d, ∃ U : lam.val.cells → Fin d, IsSemistandardFilling lam U ∧
      ∀ i j, (i,j) ∈ nu.val →
        entry U (if j = s ∧ k.val ≤ i then i+1 else i) j = entry T i j := by
  classical
  let R (i : ℕ) := entry T i s
  let L (i : ℕ) := if s = 0 then i else entry T i (s-1)
  have old (i : ℕ) (hi : i < r) : (i,s) ∈ nu.val :=
    (hbox i s).2 ⟨lam.val.up_left_mem hi.le (le_refl s) ha,by simp [hi.ne]⟩
  have left (i : ℕ) (hi : i ≤ r) (hs : s ≠ 0) : (i,s-1) ∈ nu.val :=
    (hbox i (s-1)).2 ⟨lam.val.up_left_mem hi (Nat.sub_le _ _) ha,by
      intro e; have := congrArg Prod.snd e; simp only at this; omega⟩
  have hL (i : ℕ) (hi : i < r) : L i < L (i+1) := by
    by_cases hs : s = 0
    · simp [L,hs]
    · simpa [L,hs] using entry_col hT (Nat.lt_succ_self i) (left (i+1) hi hs)
  have hR (i : ℕ) (hi : i+1 < r) : R i < R (i+1) := entry_col hT (Nat.lt_succ_self _) (old _ hi)
  have hLR (i : ℕ) (hi : i < r) : L i ≤ R i := by
    by_cases hs : s = 0
    · simpa [L,R,hs] using row_index_le_entry hT (old i hi)
    · simpa [L,R,hs] using entry_row hT (Nat.sub_le s 1) (old i hi)
  obtain ⟨k,hkr,hdown,hup,hmono⟩ := exists_insertColumn L R hL hR hLR
  let Z := insertColumn L R k
  have hZ (i : ℕ) (hi : i ≤ r) : Z i < d := by
    rcases lt_trichotomy i k with hb | he | hb
    · simpa [Z,insertColumn,R,hb] using entry_lt T (old i (by omega))
    · subst i
      by_cases hs : s = 0
      · simpa [Z,insertColumn,L,hs] using hkr.trans_lt hr
      · simpa [Z,insertColumn,L,hs] using entry_lt T (left k hkr hs)
    · simpa [Z,insertColumn,R,Nat.not_lt_of_gt hb,hb.ne'] using entry_lt T (old (i-1) (by omega))
  let V (i j : ℕ) := if j = s then Z i else entry T i j
  have hV {i j : ℕ} (hc : (i,j) ∈ lam.val) : V i j < d := by
    by_cases hj : j = s
    · subst j; simpa [V] using hZ i (hcol i hc)
    · simpa [V,hj] using entry_lt T ((hbox i j).2 ⟨hc,by simp [hj]⟩)
  let U (x : lam.val.cells) : Fin d := ⟨V x.val.1 x.val.2,hV x.property⟩
  have hu {i j : ℕ} (hm : (i,j) ∈ lam.val) : entry U i j = V i j := by simp [entry,hm,U]
  refine ⟨⟨k,hkr.trans_lt hr⟩,U,?_,?_⟩
  · rintro ⟨⟨i,j⟩,ha₁⟩ ⟨⟨i',j'⟩,ha₂⟩
    change (i = i' → j < j' → V i j ≤ V i' j') ∧ (j = j' → i < i' → V i j < V i' j')
    constructor
    · rintro rfl hj
      by_cases hjs : j' = s
      · subst j'
        have hs : s ≠ 0 := by omega
        have hir := hcol i ha₂
        have hleft := entry_row hT (show j ≤ s-1 by omega) (left i hir hs)
        have low : L i ≤ Z i := hdown i hir
        rw [show L i = entry T i (s-1) by simp [L,hs]] at low
        simpa [V,hj.ne] using hleft.trans low
      · have hn' := (hbox i j').2 ⟨ha₂,by simp [hjs]⟩
        by_cases hjs' : j = s
        · subst j
          have hir : i < r := by
            have hsc := nu.val.up_left_mem (le_refl i) hj.le hn'
            obtain ⟨hsl,hne⟩ := (hbox i s).1 hsc
            have hle := hcol i hsl
            by_contra! hn
            exact hne (Prod.ext (by omega) rfl)
          have hright := entry_row hT hj.le hn'
          simpa [V,hjs,R] using (hup i hir).trans hright
        · simpa [V,hjs,hjs'] using entry_row hT hj.le hn'
    · rintro rfl hi
      by_cases hj : j = s
      · subst j
        have hs : StrictMonoOn Z (Set.Iic r) := strictMonoOn_Iic_of_lt_succ hmono
        simpa [V] using hs (hcol i ha₁) (hcol i' ha₂) hi
      · simpa [V,hj] using entry_col hT hi ((hbox i' j).2 ⟨ha₂,by simp [hj]⟩)
  · intro i j hc
    obtain ⟨hmem,hne⟩ := (hbox i j).1 hc
    by_cases hj : j = s
    · subst j
      have hir : i < r := lt_of_le_of_ne (hcol i hmem) (by intro e; exact hne (Prod.ext e rfl))
      by_cases hki : k ≤ i
      · have hs := lam.val.up_left_mem (show i+1 ≤ r by omega) (le_refl s) ha
        have hk' : k < i+1 := by omega
        simp [hki,hu hs,V,Z,insertColumn,Nat.not_lt_of_gt hk',hk'.ne',R]
      · simp [hki,hu hmem,V,Z,insertColumn,Nat.lt_of_not_ge hki,R]
    · simp [hj,hu hmem,V]

/-- Every tableau of the predecessor extends injectively to a tableau of the
larger diagram together with one row index in the alphabet. -/
theorem tableau_removal_lower {d n : ℕ} (hn : 0 < n) {nu : Partition d (n-1)}
    {lam : Partition d n} (h : nu.val ≤ lam.val) :
    (Finset.univ.filter (IsSemistandardFilling nu)).card ≤
      d * (Finset.univ.filter (IsSemistandardFilling lam)).card := by
  classical
  obtain ⟨r,s,hr,ha,hbox,hcol,_⟩ := one_box_cells hn h
  let S {p : ℕ} (L : Partition d p) := Finset.univ.filter (IsSemistandardFilling L)
  have extT (T : ↥(S nu)) : ∃ y : Fin d × ↥(S lam), ∀ i j, (i,j) ∈ nu.val →
      entry y.2.val (if j = s ∧ y.1.val ≤ i then i+1 else i) j = entry T.val i j := by
    obtain ⟨k,U,hU,he⟩ := extend_single_column hr ha hbox hcol (Finset.mem_filter.mp T.property).2
    exact ⟨⟨k,⟨U,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hU⟩⟩⟩,he⟩
  choose f hf using extT
  have hfi : Function.Injective f := by
    intro T U e
    apply Subtype.ext
    funext c
    apply Fin.ext
    obtain ⟨⟨i,j⟩,hm⟩ := c
    have hT := hf T i j hm
    have hU := hf U i j hm
    rw [e] at hT
    simpa [entry,hm] using hT.symm.trans hU
  have hc := Fintype.card_le_of_injective f hfi
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,Fintype.card_coe] at hc
  exact hc

end InterchangePort


open MFInterchange InterchangePort

/-- Each physical Schur dimension changes by at most a factor of d when one
box is removed. The multiplication form also applies to a single-box shape. -/
theorem solution {d n : ℕ} (hn : 0 < n) (nu : Omega d (n-1))
    (lam : Omega d n) (h : IsRemoval nu lam) :
    dimV lam ≤ d * dimV nu ∧ dimV nu ≤ d * dimV lam := by
  refine ⟨dimV_removal_upper hn h,?_⟩
  rw [dimV_tableaux,dimV_tableaux]
  exact tableau_removal_lower hn h
