-- Prove2me | solution 1 for P07MiddleRank
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-17T02:32:03.207485+00:00
-- url     : https://prove2.me/submissions/0eb5216f-87e9-46e0-a775-c8e0fa9e5fbc

module
public import Definitions.hex_da.hex_ab.Def_P07BridgeData
@[expose] public section

/-! A finite-support grid's infinite row-span rank equals the rank of its
finite matrix. This is the bridge used by P07's computational surrogate. -/

namespace P07GridRank

noncomputable section

abbrev F := ZMod 2
abbrev V := ℕ → F

/-- Restrict an infinite coordinate vector to the first m coordinates. -/
def restrictCoordinates (m : ℕ) : V →ₗ[F] (Fin m → F) where
  toFun x j := x j.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def finiteMatrix (n m : ℕ) (tab : ℕ → ℕ → F) : Matrix (Fin n) (Fin m) F :=
  fun i j => tab i.val j.val

/-- No truncation approximation: all omitted rows and coordinates are zero. -/
theorem finite_matrix_rank (n m : ℕ) (tab : ℕ → V)
    (hrow : ∀ i, n ≤ i → tab i = 0)
    (hcol : ∀ i j, m ≤ j → tab i j = 0) :
    Module.finrank F (Submodule.span F (Set.range tab)) =
      (finiteMatrix n m tab).rank := by
  classical
  let S : Submodule F V := Submodule.span F (Set.range tab)
  let finiteRows : Fin n → V := fun i => tab i.val
  have hS : S = Submodule.span F (Set.range finiteRows) := by
    apply le_antisymm
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      by_cases hi : i < n
      · exact Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩
      · rw [hrow i (by omega)]
        exact Submodule.zero_mem _
    · apply Submodule.span_le.mpr
      rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span ⟨i.val, rfl⟩
  have hcoords : ∀ v ∈ S, ∀ j, m ≤ j → v j = 0 := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, rfl⟩ := hv
      exact hcol i
    | zero => simp
    | add v w hv hw ihv ihw =>
      intro j hj
      simp [ihv j hj, ihw j hj]
    | smul a v hv ih =>
      intro j hj
      simp [ih j hj]
  let mapS : S →ₗ[F] (Fin m → F) := (restrictCoordinates m).comp S.subtype
  have hinj : Function.Injective mapS := by
    intro x y he
    apply Subtype.ext
    funext j
    by_cases hj : j < m
    · have h := congrFun he ⟨j, hj⟩
      exact h
    · rw [hcoords x.val x.property j (by omega), hcoords y.val y.property j (by omega)]
  have hrange : mapS.range = Submodule.span F (Set.range (finiteMatrix n m tab).row) := by
    have hm : mapS.range = S.map (restrictCoordinates m) := by
      ext v
      simp [mapS, LinearMap.mem_range, Submodule.mem_map]
    rw [hm, hS, Submodule.map_span, ← Set.range_comp]
    congr 1
  calc
    Module.finrank F S = Module.finrank F mapS.range :=
      (LinearMap.finrank_range_of_inj hinj).symm
    _ = (finiteMatrix n m tab).rank := by
      rw [hrange, Matrix.rank_eq_finrank_span_row]

end
end P07GridRank


/-! The row-span rank used by the existing P07 finite classification equals
an ordinary finite-matrix rank for each of its rectangular grids. -/

namespace P07GridBridge

open P07GridRank

noncomputable section

theorem rectangle_entry_outside (n m : ℕ) (f : ℕ → ℕ → ℕ) (i j : ℕ)
    (hout : n ≤ i ∨ m ≤ j) :
    PlaneProof.entry (PlaneProof.rectangle n m f) i j = 36 := by
  unfold PlaneProof.entry PlaneProof.rectangle
  rcases hout with hi | hj
  · have hr : ((List.range n).map fun i => (List.range m).map (f i)).getD i [] = [] :=
      List.getD_eq_default _ _ (by simp; exact hi)
    rw [hr]
    rfl
  · by_cases hi : i < n
    · have hr : ((List.range n).map fun i => (List.range m).map (f i)).getD i [] =
          (List.range m).map (f i) := by
        rw [List.getD_eq_getElem _ _ (by simp; exact hi)]
        simp
      have hc : ((List.range m).map (f i)).getD j 36 = 36 :=
        List.getD_eq_default _ _ (by simp; exact hj)
      rw [hr, hc]
    · have hr : ((List.range n).map fun i => (List.range m).map (f i)).getD i [] = [] :=
        List.getD_eq_default _ _ (by simp; omega)
      rw [hr]
      rfl

theorem rectangle_table_row_zero (n m : ℕ) (f : ℕ → ℕ → ℕ)
    (p s i : ℕ) (hi : n ≤ i) :
    PlaneProof.table (PlaneProof.rectangle n m f) p s i = 0 := by
  funext j
  simp [PlaneProof.table, rectangle_entry_outside n m f i j (Or.inl hi), PlaneProof.coeff]

theorem rectangle_table_col_zero (n m : ℕ) (f : ℕ → ℕ → ℕ)
    (p s i j : ℕ) (hj : m ≤ j) :
    PlaneProof.table (PlaneProof.rectangle n m f) p s i j = 0 := by
  simp [PlaneProof.table, rectangle_entry_outside n m f i j (Or.inr hj), PlaneProof.coeff]

theorem rectangle_rank_eq_finite (n m : ℕ) (f : ℕ → ℕ → ℕ) (p s : ℕ) :
    PlaneProof.rk (PlaneProof.rectangle n m f) p s =
      (finiteMatrix n m (PlaneProof.table (PlaneProof.rectangle n m f) p s)).rank := by
  exact finite_matrix_rank n m _ (rectangle_table_row_zero n m f p s)
    (rectangle_table_col_zero n m f p s)

end
end P07GridBridge


/-! Match the actual central (1,1)-input block with the M matrix. -/

set_option maxRecDepth 4000

namespace P07MiddleBridge

open P07BlockBridge P07RankUpper P07SupportRank P07GridRank P07GridBridge
open P07CoefficientBridge P07SideXBridge P07SideYBridge

noncomputable section

abbrev F := ZMod 2

def first (r : Fin 16) : Fin 4 := ⟨r.val / 4, by omega⟩
def second (r : Fin 16) : Fin 4 := ⟨r.val % 4, Nat.mod_lt _ (by decide)⟩
def outputM (r : Fin 16) : Support :=
  (allLeft \ leftOne (first r)) ∪ (allRight \ rightOne (second r))
def inputM (c : Fin 16) : Support := leftOne (first c) ∪ rightOne (second c)

abbrev OutM := {s : Support // s ∈ grade 3 3}
abbrev InM := {s : Support // s ∈ grade 1 1}
def rowM (r : Fin 16) : OutM := ⟨outputM r, by fin_cases r <;> decide⟩
def colM (c : Fin 16) : InM := ⟨inputM c, by fin_cases c <;> decide⟩

noncomputable def rowMEquiv : Fin 16 ≃ OutM := Equiv.ofBijective rowM (by
  apply (Fintype.bijective_iff_injective_and_card rowM).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

noncomputable def colMEquiv : Fin 16 ≃ InM := Equiv.ofBijective colM (by
  apply (Fintype.bijective_iff_injective_and_card colM).mpr
  constructor
  · decide
  · rw [Fintype.card_fin, Fintype.card_coe]
    decide)

theorem grid_M_entry (p s : ℕ) (r c : Fin 16) :
    finiteMatrix 16 16 (PlaneProof.table PlaneProof.M p s) r c =
      PlaneProof.coeff p s (PlaneProof.wire
        (PlaneProof.pairCode (first c).val (first r).val)
        (PlaneProof.pairCode (second c).val (second r).val)) := by
  fin_cases r <;> fin_cases c <;> rfl

theorem actual_M_entry (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val))
    (r c : Fin 16) :
    compressedBlock f (1, 1) (rowM r) (colM c) =
      PlaneProof.coeff p s (PlaneProof.wire
        (PlaneProof.pairCode (first c).val (first r).val)
        (PlaneProof.pairCode (second c).val (second r).val)) := by
  have hg : leftDegree (inputM c) = 1 ∧ rightDegree (inputM c) = 1 := by
    fin_cases c <;> decide
  have hs : inputM c ⊆ outputM r ↔ first c ≠ first r ∧ second c ≠ second r := by
    fin_cases r <;> fin_cases c <;> decide
  by_cases hleft : first c = first r
  · have hn : ¬ inputM c ⊆ outputM r := by simpa [hleft] using hs
    have hp : PlaneProof.pairCode (first c).val (first r).val = 6 := by
      rw [← hleft]
      generalize first c = i
      fin_cases i <;> rfl
    simp [compressedBlock, block, multiplication, P07GlobalUpper.multiplication,
      rowM, colM, hg.1, hg.2, hn, hp, PlaneProof.wire, PlaneProof.coeff]
  · by_cases hright : second c = second r
    · have hn : ¬ inputM c ⊆ outputM r := by simpa [hright] using hs
      have hp : PlaneProof.pairCode (second c).val (second r).val = 6 := by
        rw [← hright]
        generalize second c = i
        fin_cases i <;> rfl
      simp [compressedBlock, block, multiplication, P07GlobalUpper.multiplication,
        rowM, colM, hg.1, hg.2, hn, hp, PlaneProof.wire, PlaneProof.coeff]
    · have hd : outputM r \ inputM c =
          codedQuartic (pairIx (first c) (first r) hleft) (pairIx (second c) (second r) hright) := by
        fin_cases r <;> fin_cases c <;> first | contradiction | decide +revert
      have hcAll (a b : Fin 6) : (codedQuartic a b).card = 4 := by
        fin_cases a <;> fin_cases b <;> decide
      have hc := hcAll (pairIx (first c) (first r) hleft) (pairIx (second c) (second r) hright)
      have hin : inputM c ⊆ outputM r := hs.mpr ⟨hleft, hright⟩
      simp only [compressedBlock, Matrix.submatrix_apply, block, rowM, colM,
        hg.1, hg.2, true_and, if_true, multiplication, P07GlobalUpper.multiplication,
        hin, hc, hd]
      exact hcoeff (pairIx (first c) (first r) hleft) (pairIx (second c) (second r) hright)

theorem middle_M_rank_bridge (f : Support → F) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (compressedBlock f (1, 1)).rank = PlaneProof.rk PlaneProof.M p s := by
  have hmatrix : (compressedBlock f (1, 1)).submatrix rowMEquiv colMEquiv =
      finiteMatrix 16 16 (PlaneProof.table PlaneProof.M p s) := by
    ext r c
    change compressedBlock f (1, 1) (rowM r) (colM c) = _
    rw [actual_M_entry f p s hcoeff, grid_M_entry]
  have hrank := Matrix.rank_submatrix (compressedBlock f (1, 1)) rowMEquiv colMEquiv
  rw [hmatrix] at hrank
  have hgrid := rectangle_rank_eq_finite 16 16
    (fun r c => PlaneProof.wire (PlaneProof.pairCode (c/4) (r/4))
      (PlaneProof.pairCode (c%4) (r%4))) p s
  change PlaneProof.rk PlaneProof.M p s = _ at hgrid
  exact hrank.symm.trans hgrid.symm

end
end P07MiddleBridge

open P07BlockBridge P07SupportRank P07CoefficientBridge

theorem P07MiddleRankInternal (f : Support → ZMod 2) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (compressedBlock f (1, 1)).rank = PlaneProof.rk PlaneProof.M p s :=
  P07MiddleBridge.middle_M_rank_bridge f p s hcoeff

theorem solution (f : P07BlockBridge.Support → ZMod 2) (p s : ℕ)
    (hcoeff : ∀ i j : Fin 6,
      f (P07CoefficientBridge.codedQuartic i j) = PlaneProof.coeff p s (PlaneProof.wire i.val j.val)) :
    (P07SupportRank.compressedBlock f (1, 1)).rank = PlaneProof.rk PlaneProof.M p s :=
  P07MiddleRankInternal f p s hcoeff

#print axioms solution
