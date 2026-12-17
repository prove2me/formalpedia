-- Prove2me | solution 1 for Prove2MeLaplacianDiameter.spectral_count
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T16:45:59.133032+00:00
-- url     : https://prove2.me/submissions/8e1864a3-a30d-4b99-9352-2d29e519fb5e

import Definitions.hex_7e.hex_df.Def_Prove2MeLaplacianDiameter

/-
MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Adapted from https://github.com/1337isnot1337/solved-conjectures
(commit 523f5e19c44cc03b583527c1ba16bd55fa7207d7), files:
lean/Conjectures/XuZhouDistanceLayers.lean, lean/Conjectures/XuZhouSpectral.lean, lean/Conjectures/XuZhouLaplacianEnergy.lean, lean/Conjectures/XuZhouMarking.lean, lean/Conjectures/XuZhouTridiagonal.lean, lean/Conjectures/XuZhouLayerSums.lean, lean/Conjectures/XuZhouScaledQuotient.lean, lean/Conjectures/XuZhouThreshold.lean, lean/Conjectures/XuZhouQuotientEnergy.lean, lean/Conjectures/XuZhouQuotientInertia.lean, lean/Conjectures/XuZhouCliqueChain.lean, lean/Conjectures/XuZhouZeroExtension.lean, lean/Conjectures/XuZhouDiameter.lean.
Changes: files concatenated (module headers removed), toolchain fixes, bridge to platform definitions.
-/

-- Compatibility lemmas for names removed from the current toolchain.
theorem ite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : c) :
    (if c then a else b) = a := if_pos h
theorem ite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a b : α} (h : ¬ c) :
    (if c then a else b) = b := if_neg h
theorem dite_eq_left {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : c) :
    dite c a b = a h := dif_pos h
theorem dite_eq_right {α : Sort*} {c : Prop} [Decidable c] {a : c → α} {b : ¬ c → α} (h : ¬ c) :
    dite c a b = b h := dif_neg h

-- from Conjectures.XuZhouDistanceLayers.lean


namespace XuZhou
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph obtained by adding every edge inside a layer and between
consecutive layers. -/
def layerCliqueGraph {d : ℕ} (layer : V→Fin d) : SimpleGraph V where
  Adj i j := i≠j ∧ (layer i).val ≤ (layer j).val+1 ∧ (layer j).val ≤ (layer i).val+1
  symm.symm := by
    rintro i j ⟨hn,h1,h2⟩
    exact ⟨hn.symm,h2,h1⟩
  loopless.irrefl := by
    intro i h
    exact h.1 rfl

instance {d : ℕ} (layer : V→Fin d) : DecidableRel (layerCliqueGraph layer).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

omit [Fintype V] [DecidableEq V] in
theorem distance_levels_on_walk (G : SimpleGraph V) (root : V) {x y : V}
    (w : G.Walk x y) (k : ℕ) (hx : G.dist root x ≤ k) (hy : k ≤ G.dist root y) :
    ∃ z, G.dist root z = k := by
  induction w with
  | nil => exact ⟨_,le_antisymm hx hy⟩
  | @cons u v w adj walk ih =>
    by_cases hv : G.dist root v ≤ k
    · exact ih hv hy
    · have hd := adj.diff_dist_adj (u:=root)
      rcases hd with h | h | h
      · omega
      · exact ⟨u,by omega⟩
      · omega

omit [DecidableEq V] in
theorem exists_diameter_layering (G : SimpleGraph V) (hG : G.Connected) :
    ∃ layer : V→Fin (G.diam+1), Function.Surjective layer ∧ G ≤ layerCliqueGraph layer := by
  have : Nonempty V := hG.nonempty
  have hfinite : G.ediam ≠ ⊤ := G.connected_iff_ediam_ne_top.mp hG
  obtain ⟨u,v,huv⟩ := G.exists_dist_eq_diam
  let layer (x : V) : Fin (G.diam+1) := ⟨G.dist u x,Nat.lt_succ_of_le (G.dist_le_diam hfinite)⟩
  refine ⟨layer,?_,?_⟩
  · intro k
    obtain ⟨p,hp⟩ := hG.exists_walk_length_eq_dist u v
    have hk : k.val ≤ G.dist u v := by rw [huv]; exact Nat.le_of_lt_succ k.isLt
    obtain ⟨x,hx⟩ := distance_levels_on_walk G u p k.val (by simp) hk
    exact ⟨x,Fin.ext hx⟩
  · intro x y hxy
    refine ⟨hxy.ne,?_,?_⟩
    · have hh := hxy.diff_dist_adj (u:=u)
      rcases hh with h | h | h <;> (dsimp only [layer]; omega)
    · have hh := hxy.diff_dist_adj (u:=u)
      rcases hh with h | h | h <;> (dsimp only [layer]; omega)

/-- Keep exactly one representative per layer, then retain any prescribed
admissible number of further vertices. The restricted layers remain surjective. -/
theorem exists_retained_layers {d c : ℕ} (layer : V→Fin d) (hl : Function.Surjective layer)
    (hc : d+c ≤ Fintype.card V) :
    ∃ s : Finset V, s.card=d+c ∧ Function.Surjective (fun v : ↥s => layer v.val) := by
  classical
  let rep : Fin d→ V := Function.surjInv hl
  have hr : Function.RightInverse rep layer := Function.rightInverse_surjInv hl
  have hi : Function.Injective rep := hr.injective
  let s := (Finset.univ : Finset (Fin d)).map ⟨rep,hi⟩
  have hs : s.card=d := by simp [s]
  let rest := Finset.univ \ s
  have hrest : rest.card=Fintype.card V-d := by simp [rest,Finset.card_sdiff,hs]
  obtain ⟨t,ht,hct⟩ := Finset.exists_subset_card_eq (s:=rest) (n:=c) (by rw [hrest]; omega)
  have hst : Disjoint s t := by
    apply Finset.disjoint_left.mpr
    intro x hx htx
    exact (Finset.mem_sdiff.mp (ht htx)).2 hx
  refine ⟨s∪t,by rw [Finset.card_union_of_disjoint hst,hs,hct],?_⟩
  intro j
  have hh : rep j ∈ s := Finset.mem_map.mpr ⟨j,Finset.mem_univ _,rfl⟩
  exact ⟨⟨rep j,Finset.mem_union_left _ hh⟩,hr j⟩

end XuZhou
-- from Conjectures.XuZhouSpectral.lean


namespace XuZhou
open Matrix
open scoped Matrix InnerProductSpace BigOperators

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def quadraticEnergy (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  ⟪x, Matrix.toEuclideanLin M x⟫_ℝ

theorem matrix_apply_eigenvector {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (i : ι) :
    Matrix.toEuclideanLin M (hM.eigenvectorBasis i) =
      hM.eigenvalues i • hM.eigenvectorBasis i := by
  rw [Matrix.toEuclideanLin,Matrix.toLpLin_apply,hM.mulVec_eigenvectorBasis]
  rfl

omit [DecidableEq ι] in
theorem orthonormal_coords_norm (b : OrthonormalBasis ι ℝ (EuclideanSpace ℝ ι))
    (x : EuclideanSpace ℝ ι) :
    ‖x‖^2 = ∑ i, (b.repr x i)^2 := by
  calc
    _ = ⟪x, x⟫_ℝ := (real_inner_self_eq_norm_sq x).symm
    _ = ⟪x, ∑ i, (b.repr x i) • b i⟫_ℝ :=
      congrArg (fun z => ⟪x,z⟫_ℝ) (b.sum_repr x).symm
    _ = _ := by
      rw [inner_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_right,real_inner_comm (b i) x,← b.repr_apply_apply]
      ring

theorem matrix_apply_eigenbasis_sum {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    Matrix.toEuclideanLin M x = ∑ i,
      (hM.eigenvalues i * hM.eigenvectorBasis.repr x i) • hM.eigenvectorBasis i := by
  let b := hM.eigenvectorBasis
  calc
    _ = Matrix.toEuclideanLin M (∑ i,(b.repr x i) • b i) :=
      congrArg (Matrix.toEuclideanLin M) (b.sum_repr x).symm
    _ = _ := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      change Matrix.toEuclideanLin M ((b.repr x i) • hM.eigenvectorBasis i) = _
      rw [map_smul,matrix_apply_eigenvector hM,smul_smul,mul_comm]

theorem quadraticEnergy_eigenbasis {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x : EuclideanSpace ℝ ι) :
    quadraticEnergy M x = ∑ i,
      hM.eigenvalues i * (hM.eigenvectorBasis.repr x i)^2 := by
  rw [quadraticEnergy,matrix_apply_eigenbasis_sum hM,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_right,real_inner_comm (hM.eigenvectorBasis i) x,← OrthonormalBasis.repr_apply_apply]
  ring

theorem quadraticEnergy_ge_on_high {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (μ : ℝ) (x : EuclideanSpace ℝ ι)
    (hx : ∀ i, hM.eigenvalues i < μ → hM.eigenvectorBasis.repr x i = 0) :
    μ*‖x‖^2 ≤ quadraticEnergy M x := by
  rw [orthonormal_coords_norm hM.eigenvectorBasis,Finset.mul_sum,quadraticEnergy_eigenbasis hM]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : hM.eigenvalues i < μ
  · simp [hx i hi]
  · exact mul_le_mul_of_nonneg_right (le_of_not_gt hi) (sq_nonneg _)

theorem apply_eq_zero_of_nonnegative_energy_zero {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (x : EuclideanSpace ℝ ι)
    (hx : ∀ i, hM.eigenvalues i < 0 → hM.eigenvectorBasis.repr x i = 0)
    (hzero : quadraticEnergy M x = 0) : Matrix.toEuclideanLin M x = 0 := by
  rw [quadraticEnergy_eigenbasis hM] at hzero
  have hpos : ∀ i ∈ (Finset.univ : Finset ι),
      0 ≤ hM.eigenvalues i * (hM.eigenvectorBasis.repr x i)^2 := by
    intro i _
    by_cases hi : hM.eigenvalues i < 0
    · simp [hx i hi]
    · exact mul_nonneg (le_of_not_gt hi) (sq_nonneg _)
  have hparts := (Finset.sum_eq_zero_iff_of_nonneg hpos).mp hzero
  rw [matrix_apply_eigenbasis_sum hM]
  apply Finset.sum_eq_zero
  intro i hi
  rcases mul_eq_zero.mp (hparts i hi) with h | h
  · simp [h]
  · have hh : hM.eigenvectorBasis.repr x i * hM.eigenvectorBasis.repr x i = 0 := by simpa only [pow_two] using h
    have hc : hM.eigenvectorBasis.repr x i = 0 := (mul_eq_zero.mp hh).elim id id
    simp [hc]

/-- Any vector subspace with a strict upper Rayleigh bound injects into the
actual spectral coordinates strictly below that bound. -/
theorem finrank_le_card_lt_of_strict_quadratic {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (μ : ℝ) (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (hW : ∀ (x : W), x ≠ 0 → quadraticEnergy M x.val < μ*‖x.val‖^2) :
    Module.finrank ℝ W ≤ Fintype.card { i : ι // hM.eigenvalues i < μ } := by
  let L : W →ₗ[ℝ] ({i : ι // hM.eigenvalues i < μ} → ℝ) :=
    { toFun := fun x i => hM.eigenvectorBasis.repr x.val i.val
      map_add' := fun x y => funext fun i => by simp
      map_smul' := fun c x => funext fun i => by simp }
  have hL : Function.Injective L := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr (by
    intro x hzero
    by_contra hx
    have hz (i : ι) (hi : hM.eigenvalues i < μ) : hM.eigenvectorBasis.repr x.val i = 0 :=
      congrFun hzero ⟨i,hi⟩
    exact (not_lt_of_ge (quadraticEnergy_ge_on_high hM μ x.val hz)) (hW x hx)))
  have H := LinearMap.finrank_le_finrank_of_injective hL
  simpa using H

/-- Therefore the upper tail, including the cutoff itself, is bounded by the
complementary dimension. -/
theorem card_ge_le_sub_finrank {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (μ : ℝ) (W : Submodule ℝ (EuclideanSpace ℝ ι))
    (hW : ∀ (x : W), x ≠ 0 → quadraticEnergy M x.val < μ*‖x.val‖^2) :
    Fintype.card { i : ι // μ ≤ hM.eigenvalues i } ≤
      Fintype.card ι - Module.finrank ℝ W := by
  classical
  have h := Fintype.card_subtype_compl (fun i : ι => hM.eigenvalues i < μ)
  have h' : Fintype.card { i : ι // μ ≤ hM.eigenvalues i } =
      Fintype.card ι - Fintype.card { i : ι // hM.eigenvalues i < μ } := by
    simpa only [not_lt] using h
  rw [h']
  exact Nat.sub_le_sub_left (finrank_le_card_lt_of_strict_quadratic hM μ W hW) _

noncomputable def restrictedEigenExpansion {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (P : ι→Prop) [DecidablePred P] :
    ({i : ι // P i} → ℝ) →ₗ[ℝ] EuclideanSpace ℝ ι where
  toFun c := ∑ i : {i : ι // P i}, c i • hM.eigenvectorBasis i.val
  map_add' x y := by
    simp only [Pi.add_apply,add_smul,Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [Pi.smul_apply,smul_eq_mul,Finset.smul_sum,RingHom.id_apply]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_smul]

theorem restrictedEigenExpansion_coordinates {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (P : ι→Prop) [DecidablePred P] (c : {i : ι // P i} → ℝ) (j : ι) :
    hM.eigenvectorBasis.repr (restrictedEigenExpansion hM P c) j =
      if h : P j then c ⟨j,h⟩ else 0 := by
  classical
  rw [OrthonormalBasis.repr_apply_apply]
  change ⟪hM.eigenvectorBasis j, ∑ i : {i : ι // P i}, c i • hM.eigenvectorBasis i.val⟫_ℝ = _
  rw [inner_sum]
  simp_rw [real_inner_smul_right,orthonormal_iff_ite.mp hM.eigenvectorBasis.orthonormal]
  by_cases h : P j
  · rw [dite_eq_left h]
    rw [Finset.sum_eq_single (⟨j,h⟩ : {i : ι // P i})]
    · simp
    · intro i _ hne
      have hne' : j ≠ i.val := fun he => hne (Subtype.ext he.symm)
      simp [hne']
    · simp
  · rw [dite_eq_right h]
    apply Finset.sum_eq_zero
    intro i _
    have hne : j ≠ i.val := fun hi => h (hi.symm ▸ i.property)
    simp [hne]

/-- An observation of k scalar coordinates bounds the nonnegative spectrum
when its zero space is nonpositive and contains no nontrivial kernel vector.
The zero-eigenvalue case is not lost. -/
theorem card_nonnegative_le_observation {κ : Type*} [Fintype κ]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (L : EuclideanSpace ℝ ι →ₗ[ℝ] (κ→ℝ))
    (hL : ∀ x, L x=0 → quadraticEnergy M x ≤ 0)
    (hker : ∀ x, L x=0 → Matrix.toEuclideanLin M x=0 → x=0) :
    Fintype.card {i : ι // 0 ≤ hM.eigenvalues i} ≤ Fintype.card κ := by
  classical
  let P (i : ι) := 0 ≤ hM.eigenvalues i
  let T := restrictedEigenExpansion hM P
  have hI : Function.Injective (L.comp T) := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (by
      intro c hc
      change L (T c)=0 at hc
      have hz (i : ι) (hi : hM.eigenvalues i < 0) :
          hM.eigenvectorBasis.repr (T c) i = 0 := by
        change hM.eigenvectorBasis.repr (restrictedEigenExpansion hM P c) i = 0
        rw [restrictedEigenExpansion_coordinates hM P c i]
        exact dite_eq_right (not_le_of_gt hi)
      have hq : quadraticEnergy M (T c)=0 := le_antisymm (hL _ hc) (by
        simpa only [zero_mul] using quadraticEnergy_ge_on_high hM 0 (T c) hz)
      have hTc : T c=0 := hker _ hc (apply_eq_zero_of_nonnegative_energy_zero hM _ hz hq)
      funext i
      have hb := congrArg (fun x => hM.eigenvectorBasis.repr x i.val) hTc
      change hM.eigenvectorBasis.repr (restrictedEigenExpansion hM P c) i.val = _ at hb
      rw [restrictedEigenExpansion_coordinates hM P c i.val,dite_eq_left i.property] at hb
      simpa using hb))
  have H := LinearMap.finrank_le_finrank_of_injective hI
  simpa [P] using H

end XuZhou
-- from Conjectures.XuZhouLaplacianEnergy.lean


namespace XuZhou
open Matrix
open scoped Matrix BigOperators InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem quadraticEnergy_dotProduct (M : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticEnergy M x = x.ofLp ⬝ᵥ (M *ᵥ x.ofLp) := by
  simp [quadraticEnergy,EuclideanSpace.inner_eq_star_dotProduct,Matrix.toEuclideanLin,
    Matrix.toLpLin_apply]
  exact dotProduct_comm _ _

theorem quadraticEnergy_diagonal (d : ι→ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticEnergy (Matrix.diagonal d) x = ∑ i,d i*(x i)^2 := by
  rw [quadraticEnergy_dotProduct,dotProduct]
  simp_rw [Matrix.mulVec_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem quadraticEnergy_sub (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticEnergy (A-B) x = quadraticEnergy A x-quadraticEnergy B x := by
  simp only [quadraticEnergy,map_sub,LinearMap.sub_apply,inner_sub_right]

theorem quadraticEnergy_lapMatrix (G : SimpleGraph ι) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ ι) :
    quadraticEnergy (G.lapMatrix ℝ) x =
      (∑ i,∑ j,if G.Adj i j then (x i-x j)^2 else 0) / 2 := by
  rw [quadraticEnergy_dotProduct,← Matrix.toLinearMap₂'_apply']
  exact G.lapMatrix_toLinearMap₂' ℝ x.ofLp

theorem quadraticEnergy_lapMatrix_nonneg (G : SimpleGraph ι) [DecidableRel G.Adj]
    (x : EuclideanSpace ℝ ι) : 0 ≤ quadraticEnergy (G.lapMatrix ℝ) x := by
  rw [quadraticEnergy_lapMatrix]
  positivity

/-- Completing a graph along a layer partition can only increase its
Laplacian quadratic energy. -/
theorem quadraticEnergy_lapMatrix_mono (G H : SimpleGraph ι) [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : G ≤ H) (x : EuclideanSpace ℝ ι) :
    quadraticEnergy (G.lapMatrix ℝ) x ≤ quadraticEnergy (H.lapMatrix ℝ) x := by
  rw [quadraticEnergy_lapMatrix,quadraticEnergy_lapMatrix]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
  by_cases hij : G.Adj i j
  · simp [hij,h hij]
  · rw [ite_eq_right hij]
    split <;> positivity

end XuZhou
-- from Conjectures.XuZhouMarking.lean


namespace XuZhou
open Finset
open scoped BigOperators

variable {n : ℕ}

def leftNeighbor (j : Fin n) : Option (Fin n) :=
  if h : 0 < j.val then some ⟨j.val-1,by have := j.isLt; omega⟩ else none

def rightNeighbor (j : Fin n) : Option (Fin n) :=
  if h : j.val+1 < n then some ⟨j.val+1,h⟩ else none

def leftSize (a : Fin n→ℕ) (j : Fin n) : ℕ :=
  ((leftNeighbor j).map a).getD 0

def rightSize (a : Fin n→ℕ) (j : Fin n) : ℕ :=
  ((rightNeighbor j).map a).getD 0

def optionSet {α : Type*} (o : Option α) : Finset α :=
  match o with
  | none => ∅
  | some a => {a}

theorem optionSet_card_le_one {α : Type*} (o : Option α) : (optionSet o).card ≤ 1 := by
  cases o <;> simp [optionSet]

theorem leftNeighbor_of_succ {i j : Fin n} (h : i.val+1=j.val) :
    leftNeighbor j = some i := by
  have hp : 0 < j.val := by omega
  simp only [leftNeighbor,dite_eq_left hp,Option.some.injEq]
  apply Fin.ext
  change j.val-1=i.val
  omega

theorem rightNeighbor_of_succ {i j : Fin n} (h : i.val+1=j.val) :
    rightNeighbor i = some j := by
  have hp : i.val+1 < n := by rw [h]; exact j.isLt
  simp only [rightNeighbor,dite_eq_left hp,Option.some.injEq]
  exact Fin.ext h

/-- A large layer has two marking tokens. If both neighbors are size two,
its left token marks itself instead: the left neighbor already marks itself.
This implements duplicate-mark charging without counting duplicates. -/
def marksFrom (a : Fin n→ℕ) (i : Fin n) : Finset (Fin n) :=
  if a i=2 then {i} else if 3 ≤ a i then
    (if leftSize a i=2 ∧ rightSize a i=2 then {i} else optionSet (leftNeighbor i)) ∪
      optionSet (rightNeighbor i)
  else ∅

def marked (a : Fin n→ℕ) : Finset (Fin n) := Finset.univ.biUnion (marksFrom a)

theorem marksFrom_card_le (a : Fin n→ℕ) (i : Fin n) :
    (marksFrom a i).card ≤ a i-1 := by
  unfold marksFrom
  by_cases h : a i=2
  · simp [h]
  · by_cases hi : 3 ≤ a i
    · simp only [h,hi,ite_false,ite_true]
      refine (Finset.card_union_le _ _).trans ?_
      have hl : (if leftSize a i=2 ∧ rightSize a i=2 then ({i} : Finset (Fin n))
          else optionSet (leftNeighbor i)).card ≤ 1 := by
        split
        · simp
        · exact optionSet_card_le_one _
      have hr := optionSet_card_le_one (rightNeighbor i)
      omega
    · simp [h,hi]

theorem marked_card_le (a : Fin n→ℕ) :
    (marked a).card ≤ ∑ i,(a i-1) := by
  unfold marked
  exact Finset.card_biUnion_le.trans (Finset.sum_le_sum (fun i _ => marksFrom_card_le a i))

theorem mem_marked_of_mem_marksFrom {a : Fin n→ℕ} {i j : Fin n}
    (h : j ∈ marksFrom a i) : j ∈ marked a :=
  Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,h⟩

theorem marked_of_two {a : Fin n→ℕ} {i : Fin n} (hi : a i=2) : i ∈ marked a :=
  mem_marked_of_mem_marksFrom (i:=i) (by simp [marksFrom,hi])

theorem marked_right_of_large {a : Fin n→ℕ} {i j : Fin n}
    (hi : 3 ≤ a i) (hij : i.val+1=j.val) : j ∈ marked a := by
  apply mem_marked_of_mem_marksFrom (i:=i)
  have hneq : a i ≠ 2 := by omega
  simp only [marksFrom,hneq,hi,ite_false,ite_true]
  apply Finset.mem_union_right
  simp [rightNeighbor_of_succ hij,optionSet]

theorem marked_left_of_large {a : Fin n→ℕ} {i j : Fin n}
    (hi : 3 ≤ a i) (hji : j.val+1=i.val) : j ∈ marked a := by
  have hleft := leftNeighbor_of_succ hji
  by_cases h : leftSize a i=2 ∧ rightSize a i=2
  · apply marked_of_two
    simpa [leftSize,hleft] using h.1
  · apply mem_marked_of_mem_marksFrom (i:=i)
    have hneq : a i ≠ 2 := by omega
    simp only [marksFrom,hneq,hi,h,ite_false,ite_true]
    apply Finset.mem_union_left
    simp [hleft,optionSet]

theorem marked_of_large_with_two_neighbors {a : Fin n→ℕ} {i : Fin n}
    (hi : 3 ≤ a i) (h : leftSize a i=2 ∧ rightSize a i=2) : i ∈ marked a := by
  apply mem_marked_of_mem_marksFrom (i:=i)
  have hneq : a i ≠ 2 := by omega
  simp only [marksFrom,hneq,hi,h,ite_false,ite_true]
  exact Finset.mem_union_left _ (Finset.mem_singleton.mpr rfl)

theorem leftSize_le_two_of_unmarked {a : Fin n→ℕ} {i : Fin n}
    (hi : i ∉ marked a) : leftSize a i ≤ 2 := by
  unfold leftSize leftNeighbor
  split
  · next h =>
    let j : Fin n := ⟨i.val-1,by have := i.isLt; omega⟩
    change a j ≤ 2
    by_contra! hn
    exact hi (marked_right_of_large (show 3 ≤ a j by omega)
      (show j.val+1=i.val by dsimp [j]; omega))
  · change (0:ℕ) ≤ 2
    decide

theorem rightSize_le_two_of_unmarked {a : Fin n→ℕ} {i : Fin n}
    (hi : i ∉ marked a) : rightSize a i ≤ 2 := by
  unfold rightSize rightNeighbor
  split
  · next h =>
    let j : Fin n := ⟨i.val+1,h⟩
    change a j ≤ 2
    by_contra! hn
    exact hi (marked_left_of_large (show 3 ≤ a j by omega) rfl)
  · change (0:ℕ) ≤ 2
    decide

theorem large_unmarked_neighbor_sum_le_three {a : Fin n→ℕ} {i : Fin n}
    (hi : i ∉ marked a) (ha : 3 ≤ a i) : leftSize a i+rightSize a i ≤ 3 := by
  have hl := leftSize_le_two_of_unmarked hi
  have hr := rightSize_le_two_of_unmarked hi
  have hb : ¬ (leftSize a i=2 ∧ rightSize a i=2) :=
    fun h => hi (marked_of_large_with_two_neighbors ha h)
  omega

end XuZhou
-- from Conjectures.XuZhouTridiagonal.lean


namespace XuZhou
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace

variable {n : ℕ}

def consecutive (i j : Fin n) : Prop := i.val+1=j.val ∨ j.val+1=i.val

theorem consecutive_comm (i j : Fin n) : consecutive i j ↔ consecutive j i := by
  unfold consecutive
  exact or_comm

theorem not_consecutive_self (i : Fin n) : ¬consecutive i i := by
  unfold consecutive
  omega

instance : DecidableRel (@consecutive n) := by unfold consecutive; infer_instance

theorem leftNeighbor_eq_some_iff {i j : Fin n} :
    leftNeighbor i = some j ↔ j.val+1=i.val := by
  refine ⟨fun h => ?_,leftNeighbor_of_succ⟩
  unfold leftNeighbor at h
  split at h
  · next hp =>
    have he := congrArg Fin.val (Option.some.inj h)
    change i.val-1=j.val at he
    omega
  · simp at h

theorem rightNeighbor_eq_some_iff {i j : Fin n} :
    rightNeighbor i = some j ↔ i.val+1=j.val := by
  refine ⟨fun h => ?_,rightNeighbor_of_succ⟩
  unfold rightNeighbor at h
  split at h
  · exact congrArg Fin.val (Option.some.inj h)
  · simp at h

theorem optionSet_mem_iff {α : Type*} (o : Option α) (a : α) :
    a ∈ optionSet o ↔ o = some a := by
  cases o <;> simp [optionSet,eq_comm]

def unmarkedPath (a : Fin n→ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ∉ marked a ∧ j ∉ marked a ∧ consecutive i j
  symm.symm := by
    rintro i j ⟨hi,hj,hij⟩
    exact ⟨hj,hi,(consecutive_comm i j).mp hij⟩
  loopless.irrefl := by
    intro i h
    exact not_consecutive_self i h.2.2

instance (a : Fin n→ℕ) : DecidableRel (unmarkedPath a).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∧ _ ∧ _))

theorem unmarkedPath_neighbors (a : Fin n→ℕ) {i : Fin n} (hi : i ∉ marked a) :
    (unmarkedPath a).neighborFinset i =
      (optionSet (leftNeighbor i) \ marked a) ∪ (optionSet (rightNeighbor i) \ marked a) := by
  ext j
  rw [SimpleGraph.mem_neighborFinset]
  simp only [unmarkedPath,hi,Finset.mem_union,
    Finset.mem_sdiff,optionSet_mem_iff,leftNeighbor_eq_some_iff,rightNeighbor_eq_some_iff,consecutive]
  tauto

def leftCount (a : Fin n→ℕ) (i : Fin n) : ℕ :=
  ((optionSet (leftNeighbor i)) \ marked a).card

def rightCount (a : Fin n→ℕ) (i : Fin n) : ℕ :=
  ((optionSet (rightNeighbor i)) \ marked a).card

theorem unmarkedPath_degree_le (a : Fin n→ℕ) {i : Fin n} (hi : i ∉ marked a) :
    (unmarkedPath a).degree i ≤ leftCount a i+rightCount a i := by
  rw [SimpleGraph.degree,unmarkedPath_neighbors a hi]
  exact Finset.card_union_le _ _

theorem leftCount_eq_zero_of_large {a : Fin n→ℕ} {i : Fin n} (hi : 3 ≤ a i) :
    leftCount a i = 0 := by
  unfold leftCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hm,hbad⟩ := Finset.mem_sdiff.mp hj
  have h := (leftNeighbor_eq_some_iff).mp ((optionSet_mem_iff _ _).mp hm)
  exact hbad (marked_left_of_large hi h)

theorem rightCount_eq_zero_of_large {a : Fin n→ℕ} {i : Fin n} (hi : 3 ≤ a i) :
    rightCount a i = 0 := by
  unfold rightCount
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro j hj
  obtain ⟨hm,hbad⟩ := Finset.mem_sdiff.mp hj
  have h := (rightNeighbor_eq_some_iff).mp ((optionSet_mem_iff _ _).mp hm)
  exact hbad (marked_right_of_large hi h)

private theorem singleton_diff_eq {α : Type*} [DecidableEq α] (j : α) (s : Finset α) :
    ({j} : Finset α) \ s = if j∈s then ∅ else {j} := by
  ext x
  by_cases hx : x=j
  · subst x
    by_cases h : j∈s <;> simp [h]
  · by_cases h : j∈s <;> simp [h,hx]

theorem leftSize_add_count_le_two {a : Fin n→ℕ} {i : Fin n} (hi : i ∉ marked a) :
    leftSize a i+leftCount a i ≤ 2 := by
  have hs := leftSize_le_two_of_unmarked hi
  rcases hh : leftNeighbor i with _ | j
  · simp [leftSize,leftCount,hh,optionSet]
  · by_cases hj : j ∈ marked a
    · simpa [leftSize,leftCount,hh,optionSet,hj,singleton_diff_eq] using hs
    · have hav : a j≤2 := by simpa [leftSize,hh] using hs
      have hn : a j≠2 := fun h => hj (marked_of_two h)
      have he : a j+1 ≤ 2 := by omega
      simpa [leftSize,leftCount,hh,optionSet,hj,singleton_diff_eq] using he

theorem rightSize_add_count_le_two {a : Fin n→ℕ} {i : Fin n} (hi : i ∉ marked a) :
    rightSize a i+rightCount a i ≤ 2 := by
  have hs := rightSize_le_two_of_unmarked hi
  rcases hh : rightNeighbor i with _ | j
  · simp [rightSize,rightCount,hh,optionSet]
  · by_cases hj : j ∈ marked a
    · simpa [rightSize,rightCount,hh,optionSet,hj,singleton_diff_eq] using hs
    · have hav : a j≤2 := by simpa [rightSize,hh] using hs
      have hn : a j≠2 := fun h => hj (marked_of_two h)
      have he : a j+1 ≤ 2 := by omega
      simpa [rightSize,rightCount,hh,optionSet,hj,singleton_diff_eq] using he

noncomputable def chainDiag (a : Fin n→ℕ) (i : Fin n) : ℝ :=
  ((leftSize a i:ℝ)+(rightSize a i:ℝ)-4) / (a i:ℝ)

noncomputable def chainTridiagonal (a : Fin n→ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i=j then chainDiag a i else if consecutive i j then 1 else 0

theorem chainTridiagonal_hermitian (a : Fin n→ℕ) :
    (chainTridiagonal a).IsHermitian := by
  rw [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial]
  ext i j
  by_cases h : i=j
  · subst j
    rfl
  · simp only [Matrix.transpose_apply,chainTridiagonal,h,Ne.symm h,ite_false,consecutive_comm j i]

end XuZhou
-- from Conjectures.XuZhouLayerSums.lean


namespace XuZhou
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

def layerSize (layer : V→Fin n) (i : Fin n) : ℕ := Fintype.card {v : V // layer v=i}

omit [DecidableEq V] in
theorem layerSize_pos (layer : V→Fin n) (h : Function.Surjective layer) (i : Fin n) :
    0 < layerSize layer i := by
  obtain ⟨v,hv⟩ := h i
  let : Nonempty {v : V // layer v=i} := ⟨⟨v,hv⟩⟩
  exact Fintype.card_pos

omit [DecidableEq V] in
theorem card_eq_sum_layerSize (layer : V→Fin n) :
    Fintype.card V = ∑ i,layerSize layer i := by
  rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv layer),Fintype.card_sigma]
  rfl

omit [DecidableEq V] in
theorem sum_by_layer (layer : V→Fin n) (f : Fin n→ℝ) :
    (∑ v,f (layer v)) = ∑ i,(layerSize layer i:ℝ)*f i := by
  let e := Equiv.sigmaFiberEquiv layer
  rw [← Equiv.sum_comp e (fun v => f (layer v)),Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  have hi (v : {v : V // layer v=i}) : layer (e ⟨i,v⟩)=i := v.property
  simp only [hi,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,layerSize]

omit [DecidableEq V] in
theorem sum_pair_by_layer (layer : V→Fin n) (f : Fin n→Fin n→ℝ) :
    (∑ u,∑ v,f (layer u) (layer v)) =
      ∑ i,∑ j,(layerSize layer i:ℝ)*(layerSize layer j:ℝ)*f i j := by
  have h (i : Fin n) : (∑ v,f i (layer v)) = ∑ j,(layerSize layer j:ℝ)*f i j :=
    sum_by_layer layer (f i)
  simp_rw [h]
  rw [sum_by_layer layer (fun i => ∑ j,(layerSize layer j:ℝ)*f i j)]
  simp only [Finset.mul_sum,mul_assoc]

omit [Fintype V] [DecidableEq V] in
theorem layerCliqueGraph_adj_of_consecutive {layer : V→Fin n} {u v : V}
    (h : consecutive (layer u) (layer v)) : (layerCliqueGraph layer).Adj u v := by
  have hne : u≠v := fun he => (not_consecutive_self (layer u)) (he ▸ h)
  unfold consecutive at h
  exact ⟨hne,by omega,by omega⟩

omit [Fintype V] [DecidableEq V] in
theorem consecutive_of_layerCliqueGraph_adj {layer : V→Fin n} {u v : V}
    (h : (layerCliqueGraph layer).Adj u v) (hne : layer u≠layer v) :
    consecutive (layer u) (layer v) := by
  have hv : (layer u).val≠(layer v).val := fun he => hne (Fin.ext he)
  obtain ⟨_,h1,h2⟩ := h
  unfold consecutive
  omega

theorem layerCliqueGraph_energy (layer : V→Fin n) (v : Fin n→ℝ)
    (x : EuclideanSpace ℝ V) (hx : ∀ u,x u=v (layer u)) :
    quadraticEnergy ((layerCliqueGraph layer).lapMatrix ℝ) x =
      (∑ i,∑ j,if consecutive i j then
        (layerSize layer i:ℝ)*(layerSize layer j:ℝ)*(v i-v j)^2 else 0)/2 := by
  rw [quadraticEnergy_lapMatrix]
  have h (r s : V) :
      (if (layerCliqueGraph layer).Adj r s then (x r-x s)^2 else 0) =
        if consecutive (layer r) (layer s) then (v (layer r)-v (layer s))^2 else 0 := by
    rw [hx,hx]
    by_cases hcon : consecutive (layer r) (layer s)
    · simp [hcon,layerCliqueGraph_adj_of_consecutive hcon]
    · by_cases he : layer r=layer s
      · simp [he,not_consecutive_self]
      · have hn : ¬(layerCliqueGraph layer).Adj r s :=
          fun hh => hcon (consecutive_of_layerCliqueGraph_adj hh he)
        simp [hcon,hn]
  simp_rw [h]
  rw [sum_pair_by_layer layer (fun i j => if consecutive i j then (v i-v j)^2 else 0)]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases hcon : consecutive i j <;> simp [hcon]

omit [DecidableEq V] in
theorem layerCliqueGraph_norm (layer : V→Fin n) (v : Fin n→ℝ)
    (x : EuclideanSpace ℝ V) (hx : ∀ u,x u=v (layer u)) :
    ‖x‖^2 = ∑ i,(layerSize layer i:ℝ)*(v i)^2 := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial,dotProduct,hx]
  simpa [pow_two] using sum_by_layer layer (fun i => v i*v i)

end XuZhou
-- from Conjectures.XuZhouScaledQuotient.lean


namespace XuZhou
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace
variable {n : ℕ}

def phase (i : Fin n) : ℝ := (-1:ℝ)^i.val

theorem phase_square (i : Fin n) : (phase i)^2=1 := by
  unfold phase
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  norm_num

theorem phase_nonzero (i : Fin n) : phase i ≠ 0 := by unfold phase; positivity

theorem phase_opposite {i j : Fin n} (h : consecutive i j) : phase j= -phase i := by
  rcases h with h | h
  · simp [phase,← h,pow_succ,mul_neg]
  · have he : phase i= -phase j := by simp [phase,← h,pow_succ,mul_neg]
    linarith

noncomputable def scaledCoordinate (a : Fin n→ℕ) (z : Fin n→ℝ) (i : Fin n) :=
  phase i*z i/(a i:ℝ)

theorem scaled_norm_term (a : Fin n→ℕ) (z : Fin n→ℝ) (i : Fin n) (hi : 0<a i) :
    (a i:ℝ)*(scaledCoordinate a z i)^2=(z i)^2/(a i:ℝ) := by
  have h : (a i:ℝ)≠0 := Nat.cast_ne_zero.mpr hi.ne'
  calc
    _ = (phase i)^2 * ((z i)^2/(a i:ℝ)) := by
      unfold scaledCoordinate
      field_simp [h]
    _ = _ := by rw [phase_square,one_mul]

theorem scaled_pair_term (a : Fin n→ℕ) (z : Fin n→ℝ) (i j : Fin n)
    (hi : 0<a i) (hj : 0<a j) (hc : consecutive i j) :
    (a i:ℝ)*(a j:ℝ)*(scaledCoordinate a z i-scaledCoordinate a z j)^2 =
      (a j:ℝ)*(z i)^2/(a i:ℝ)+(a i:ℝ)*(z j)^2/(a j:ℝ)+2*z i*z j := by
  have h₁ : (a i:ℝ)≠0 := Nat.cast_ne_zero.mpr hi.ne'
  have h₂ : (a j:ℝ)≠0 := Nat.cast_ne_zero.mpr hj.ne'
  calc
    _ = (phase i)^2*((a i:ℝ)*(a j:ℝ)*(z i/(a i:ℝ)+z j/(a j:ℝ))^2) := by
      unfold scaledCoordinate
      rw [phase_opposite hc]
      ring
    _ = _ := by
      rw [phase_square,one_mul]
      field_simp [h₁,h₂]
      ring

private theorem sum_option_entry (o : Option (Fin n)) (f : Fin n→ℝ) :
    (∑ j,if o=some j then f j else 0)=(o.map f).getD 0 := by
  cases o with
  | none => simp
  | some i => simp

theorem consecutive_weight_sum (a : Fin n→ℕ) (i : Fin n) :
    (∑ j,if consecutive i j then (a j:ℝ) else 0) =
      (leftSize a i:ℝ)+(rightSize a i:ℝ) := by
  have h (j : Fin n) :
      (if consecutive i j then (a j:ℝ) else 0) =
        (if leftNeighbor i=some j then (a j:ℝ) else 0) +
        (if rightNeighbor i=some j then (a j:ℝ) else 0) := by
    simp only [leftNeighbor_eq_some_iff,rightNeighbor_eq_some_iff]
    unfold consecutive
    by_cases h1 : i.val+1=j.val
    · have h2 : ¬ j.val+1=i.val := by omega
      simp [h1,h2]
    · by_cases h2 : j.val+1=i.val <;> simp [h1,h2]
  simp_rw [h]
  rw [Finset.sum_add_distrib,sum_option_entry,sum_option_entry]
  unfold leftSize rightSize
  cases leftNeighbor i <;> cases rightNeighbor i <;> simp

theorem chainEnergy_explicit (a : Fin n→ℕ) (z : EuclideanSpace ℝ (Fin n)) :
    quadraticEnergy (chainTridiagonal a) z =
      (∑ i,chainDiag a i*(z i)^2) +
      (∑ i,∑ j,if consecutive i j then z i*z j else 0) := by
  rw [quadraticEnergy_dotProduct]
  simp only [Matrix.mulVec,dotProduct,Finset.mul_sum]
  have h (i j : Fin n) : z i*(chainTridiagonal a i j*z j) =
      (if i=j then chainDiag a i*(z i)^2 else 0) +
      (if consecutive i j then z i*z j else 0) := by
    by_cases hij : i=j
    · subst j
      simp [chainTridiagonal,not_consecutive_self]
      ring
    · by_cases hh : consecutive i j <;> simp [chainTridiagonal,hij,hh]
  simp_rw [h]
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem weighted_adjacent_energy (a : Fin n→ℕ) (ha : ∀ i,0<a i)
    (z : Fin n→ℝ) :
    (∑ i,∑ j,if consecutive i j then
      (a i:ℝ)*(a j:ℝ)*(scaledCoordinate a z i-scaledCoordinate a z j)^2 else 0)/2 =
      (∑ i,((leftSize a i:ℝ)+(rightSize a i:ℝ))*(z i)^2/(a i:ℝ)) +
        (∑ i,∑ j,if consecutive i j then z i*z j else 0) := by
  let D (i j : Fin n) := if consecutive i j then (a j:ℝ)*(z i)^2/(a i:ℝ) else 0
  let C (i j : Fin n) := if consecutive i j then z i*z j else 0
  have h (i j : Fin n) :
      (if consecutive i j then
        (a i:ℝ)*(a j:ℝ)*(scaledCoordinate a z i-scaledCoordinate a z j)^2 else 0) =
      D i j + D j i + 2*C i j := by
    by_cases hc : consecutive i j
    · have hc' := (consecutive_comm i j).mp hc
      simp only [D,C,hc,hc',ite_true]
      simpa only [mul_assoc] using scaled_pair_term a z i j (ha i) (ha j) hc
    · have hc' : ¬consecutive j i := fun hh => hc ((consecutive_comm j i).mp hh)
      simp [D,C,hc,hc']
  simp_rw [h]
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  rw [show (∑ i,∑ j,D j i)=(∑ i,∑ j,D i j) from Finset.sum_comm]
  have hD : (∑ i,∑ j,D i j) =
      ∑ i,((leftSize a i:ℝ)+(rightSize a i:ℝ))*(z i)^2/(a i:ℝ) := by
    apply Finset.sum_congr rfl
    intro i _
    have hh (j : Fin n) : D i j =
        (if consecutive i j then (a j:ℝ) else 0)*((z i)^2/(a i:ℝ)) := by
      by_cases hc : consecutive i j <;> simp [D,hc,mul_div_assoc]
    simp_rw [hh]
    rw [← Finset.sum_mul,consecutive_weight_sum]
    exact (mul_div_assoc _ _ _).symm
  rw [hD]
  change (_+_+2*(∑ i,∑ j,C i j))/2 = _+(∑ i,∑ j,C i j)
  ring

end XuZhou
-- from Conjectures.XuZhouThreshold.lean


namespace XuZhou
open Matrix
open scoped Matrix BigOperators InnerProductSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem spectral_gap_expansion {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (μ : ℝ) (x : EuclideanSpace ℝ ι) :
    quadraticEnergy M x - μ*‖x‖^2 =
      ∑ i,(hM.eigenvalues i - μ)*(hM.eigenvectorBasis.repr x i)^2 := by
  rw [quadraticEnergy_eigenbasis hM,orthonormal_coords_norm hM.eigenvectorBasis,
    Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem apply_eq_smul_of_high_gap_zero {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (μ : ℝ) (x : EuclideanSpace ℝ ι)
    (hx : ∀ i,hM.eigenvalues i < μ → hM.eigenvectorBasis.repr x i=0)
    (hQ : quadraticEnergy M x=μ*‖x‖^2) :
    Matrix.toEuclideanLin M x=μ • x := by
  have hr := spectral_gap_expansion hM μ x
  rw [hQ,sub_self] at hr
  have hn : ∀ i∈(Finset.univ : Finset ι),
      0 ≤ (hM.eigenvalues i-μ)*(hM.eigenvectorBasis.repr x i)^2 := by
    intro i _
    by_cases hi : hM.eigenvalues i < μ
    · simp [hx i hi]
    · exact mul_nonneg (sub_nonneg.mpr (le_of_not_gt hi)) (sq_nonneg _)
  have hs := (Finset.sum_eq_zero_iff_of_nonneg hn).mp hr.symm
  conv_rhs => rw [← hM.eigenvectorBasis.sum_repr x]
  rw [Finset.smul_sum,matrix_apply_eigenbasis_sum hM]
  apply Finset.sum_congr rfl
  intro i hi
  rcases mul_eq_zero.mp (hs i hi) with he | he
  · rw [sub_eq_zero.mp he,smul_smul]
  · have he' : hM.eigenvectorBasis.repr x i * hM.eigenvectorBasis.repr x i=0 := by
      simpa only [pow_two] using he
    have hc : hM.eigenvectorBasis.repr x i=0 := (mul_eq_zero.mp he').elim id id
    simp [hc]

theorem restrictedEigenExpansion_injective {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (P : ι→Prop) [DecidablePred P] :
    Function.Injective (restrictedEigenExpansion hM P) := by
  intro c d h
  funext i
  have he := congrArg (fun x => hM.eigenvectorBasis.repr x i.val) h
  simpa only [restrictedEigenExpansion_coordinates,dite_eq_left i.property] using he

theorem card_ge_le_observation {κ : Type*} [Fintype κ] {M : Matrix ι ι ℝ}
    (hM : M.IsHermitian) (μ : ℝ) (L : EuclideanSpace ℝ ι →ₗ[ℝ] (κ→ℝ))
    (hL : ∀ x, L x=0 → quadraticEnergy M x ≤ μ*‖x‖^2)
    (hker : ∀ x, L x=0 → Matrix.toEuclideanLin M x=μ • x → x=0) :
    Fintype.card {i : ι // μ ≤ hM.eigenvalues i} ≤ Fintype.card κ := by
  classical
  let P (i : ι) := μ ≤ hM.eigenvalues i
  let T := restrictedEigenExpansion hM P
  have hI : Function.Injective (L.comp T) := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (by
      intro c hc
      change L (T c)=0 at hc
      have hz (i : ι) (hi : hM.eigenvalues i < μ) : hM.eigenvectorBasis.repr (T c) i=0 := by
        change hM.eigenvectorBasis.repr (restrictedEigenExpansion hM P c) i=0
        rw [restrictedEigenExpansion_coordinates hM P c i]
        exact dite_eq_right (not_le_of_gt hi)
      have hq := le_antisymm (hL _ hc) (quadraticEnergy_ge_on_high hM μ (T c) hz)
      have ht := hker _ hc (apply_eq_smul_of_high_gap_zero hM μ _ hz hq)
      apply restrictedEigenExpansion_injective hM P
      change T c=T 0
      rw [ht,map_zero]))
  have H := LinearMap.finrank_le_finrank_of_injective hI
  simpa [P] using H

noncomputable def strictlyLowSpace {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (μ : ℝ) : Submodule ℝ (EuclideanSpace ℝ ι) :=
  (restrictedEigenExpansion hM (fun i=>hM.eigenvalues i<μ)).range

theorem strictlyLowSpace_finrank {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (μ : ℝ) :
    Module.finrank ℝ (strictlyLowSpace hM μ) =
      Fintype.card {i : ι // hM.eigenvalues i<μ} := by
  unfold strictlyLowSpace
  rw [LinearMap.finrank_range_of_inj (restrictedEigenExpansion_injective hM _)]
  simp

theorem strictlyLowSpace_energy {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (μ : ℝ)
    (x : strictlyLowSpace hM μ) (hx : x≠0) : quadraticEnergy M x.val < μ*‖x.val‖^2 := by
  classical
  obtain ⟨c,hc⟩ := x.property
  have hz : x.val ≠ 0 := fun h => hx (Subtype.ext h)
  have hterms : ∀ i∈(Finset.univ : Finset ι),
      (hM.eigenvalues i-μ)*(hM.eigenvectorBasis.repr x.val i)^2 ≤ 0 := by
    intro i _
    by_cases hi : hM.eigenvalues i<μ
    · exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hi.le) (sq_nonneg _)
    · have hzero : hM.eigenvectorBasis.repr x.val i=0 := by
        rw [← hc,restrictedEigenExpansion_coordinates,dite_eq_right hi]
      simp [hzero]
  have hex : ∃ i,hM.eigenvectorBasis.repr x.val i≠0 := by
    by_contra! hn
    apply hz
    rw [← hM.eigenvectorBasis.sum_repr x.val]
    simp [hn]
  obtain ⟨i,hi⟩ := hex
  have hi' : hM.eigenvalues i<μ := by
    by_contra hn
    apply hi
    rw [← hc,restrictedEigenExpansion_coordinates,dite_eq_right hn]
  have hlt : (∑ i,(hM.eigenvalues i-μ)*(hM.eigenvectorBasis.repr x.val i)^2)<0 := by
    calc
      _ < ∑ _ : ι,(0:ℝ) := Finset.sum_lt_sum hterms
        ⟨i,Finset.mem_univ _,mul_neg_of_neg_of_pos (sub_neg.mpr hi') (by positivity)⟩
      _ = 0 := by simp
  rw [← spectral_gap_expansion hM μ x.val] at hlt
  exact sub_neg.mp hlt

end XuZhou
-- from Conjectures.XuZhouQuotientEnergy.lean


namespace XuZhou
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace

variable {n : ℕ}

noncomputable def chainResidual (a : Fin n→ℕ) (i : Fin n) : ℝ :=
  chainDiag a i + ((unmarkedPath a).degree i:ℝ)

theorem chainResidual_nonpositive {a : Fin n→ℕ} (ha : ∀ i,0 < a i)
    {i : Fin n} (hi : i ∉ marked a) : chainResidual a i ≤ 0 := by
  have hd := unmarkedPath_degree_le a hi
  have hn : a i≠2 := fun h => hi (marked_of_two h)
  by_cases h1 : a i=1
  · have hl : (leftSize a i:ℝ) + leftCount a i ≤ 2 := by
      exact_mod_cast leftSize_add_count_le_two hi
    have hr : (rightSize a i:ℝ) + rightCount a i ≤ 2 := by
      exact_mod_cast rightSize_add_count_le_two hi
    have hdeg : ((unmarkedPath a).degree i:ℝ) ≤ leftCount a i+rightCount a i := by
      exact_mod_cast hd
    simp [chainResidual,chainDiag,h1]
    linarith
  · have hb : 3 ≤ a i := by have := ha i; omega
    rw [leftCount_eq_zero_of_large hb,rightCount_eq_zero_of_large hb] at hd
    have hdeg : (unmarkedPath a).degree i=0 := by omega
    have hsum : (leftSize a i:ℝ)+rightSize a i ≤ 3 := by
      exact_mod_cast large_unmarked_neighbor_sum_le_three hi hb
    simp [chainResidual,chainDiag,hdeg]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

theorem chainResidual_negative_of_first {a : Fin n→ℕ} (ha : ∀ i,0 < a i)
    {i : Fin n} (hi : i ∉ marked a) (hf : i.val=0) : chainResidual a i < 0 := by
  have hleft : leftNeighbor i = none := by simp [leftNeighbor,hf]
  have lh : leftSize a i=0 := by simp [leftSize,hleft]
  have lc : leftCount a i=0 := by simp [leftCount,hleft,optionSet]
  have hd := unmarkedPath_degree_le a hi
  have hr : (rightSize a i:ℝ)+rightCount a i ≤ 2 := by
    exact_mod_cast rightSize_add_count_le_two hi
  have hn : a i≠2 := fun h => hi (marked_of_two h)
  by_cases h1 : a i=1
  · have hdeg : ((unmarkedPath a).degree i:ℝ) ≤ rightCount a i := by
      rw [lc,zero_add] at hd
      exact_mod_cast hd
    simp [chainResidual,chainDiag,h1,lh]
    linarith
  · have hb : 3 ≤ a i := by have := ha i; omega
    rw [leftCount_eq_zero_of_large hb,rightCount_eq_zero_of_large hb] at hd
    have hdeg : (unmarkedPath a).degree i=0 := by omega
    have hpos : (0:ℝ)< a i := Nat.cast_pos.mpr (ha i)
    simp [chainResidual,chainDiag,lh,hdeg]
    exact div_neg_of_neg_of_pos (by linarith [Nat.cast_nonneg (α:=ℝ) (rightCount a i)]) hpos

theorem quadraticEnergy_congr_on_support {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (x : EuclideanSpace ℝ ι)
    (h : ∀ i j, x i≠0 → x j≠0 → A i j=B i j) :
    quadraticEnergy A x = quadraticEnergy B x := by
  rw [quadraticEnergy_dotProduct,quadraticEnergy_dotProduct]
  simp only [Matrix.mulVec,dotProduct]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : x i=0
  · simp [hi]
  · congr 1
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : x j=0
    · simp [hj]
    · rw [h i j hi hj]

theorem chainTridiagonal_eq_laplacian_on_support {a : Fin n→ℕ}
    {i j : Fin n} (hi : i ∉ marked a) (hj : j ∉ marked a) :
    chainTridiagonal a i j =
      (Matrix.diagonal (chainResidual a) - (unmarkedPath a).lapMatrix ℝ) i j := by
  by_cases h : i=j
  · subst j
    simp [chainTridiagonal,chainResidual,SimpleGraph.lapMatrix,SimpleGraph.degMatrix]
  · by_cases hc : consecutive i j
    · simp [chainTridiagonal,SimpleGraph.lapMatrix,SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix, h, hc, unmarkedPath,hi,hj]
    · simp [chainTridiagonal,SimpleGraph.lapMatrix,SimpleGraph.degMatrix,
        SimpleGraph.adjMatrix, h, hc, unmarkedPath,hi,hj]

theorem chainEnergy_on_unmarked {a : Fin n→ℕ} (x : EuclideanSpace ℝ (Fin n))
    (hx : ∀ i∈ marked a,x i=0) :
    quadraticEnergy (chainTridiagonal a) x =
      (∑ i,chainResidual a i*(x i)^2) -
        quadraticEnergy ((unmarkedPath a).lapMatrix ℝ) x := by
  rw [← quadraticEnergy_diagonal,← quadraticEnergy_sub]
  apply quadraticEnergy_congr_on_support
  intro i j hi hj
  exact chainTridiagonal_eq_laplacian_on_support (fun h => hi (hx i h)) (fun h => hj (hx j h))

theorem chainEnergy_nonpositive {a : Fin n→ℕ} (ha : ∀ i,0 < a i)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i∈ marked a,x i=0) :
    quadraticEnergy (chainTridiagonal a) x ≤ 0 := by
  rw [chainEnergy_on_unmarked x hx]
  have hs : (∑ i,chainResidual a i*(x i)^2) ≤ 0 := by
    apply Finset.sum_nonpos
    intro i _
    by_cases hi : i∈marked a
    · simp [hx i hi]
    · exact mul_nonpos_of_nonpos_of_nonneg (chainResidual_nonpositive ha hi) (sq_nonneg _)
  linarith [quadraticEnergy_lapMatrix_nonneg (unmarkedPath a) x]

end XuZhou
-- from Conjectures.XuZhouQuotientInertia.lean


namespace XuZhou
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace

variable {n : ℕ}

theorem chainKernel_eq_zero_of_first {a : Fin n→ℕ} (x : Fin n→ℝ)
    (hMx : chainTridiagonal a *ᵥ x=0)
    (hfirst : ∀ i : Fin n,i.val=0 → x i=0) : x=0 := by
  have H (k : ℕ) : ∀ hk : k<n, x ⟨k,hk⟩=0 := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro hk
      by_cases h0 : k=0
      · exact hfirst ⟨k,hk⟩ h0
      · let i : Fin n := ⟨k-1,by omega⟩
        let j : Fin n := ⟨k,hk⟩
        have hji : i.val+1=j.val := by change k-1+1=k; omega
        have hne : i≠j := fun he => by
          have hh : i.val=j.val := congrArg Fin.val he
          omega
        have hsum : (∑ r,chainTridiagonal a i r*x r)=x j := by
          calc
            _ = chainTridiagonal a i j*x j := by
              apply Finset.sum_eq_single j
              · intro r _ hr
                by_cases hlt : r.val < k
                · have hz : x r=0 := ih r.val hlt r.isLt
                  simp [hz]
                · have hrk : r.val≠k := fun he => hr (Fin.ext he)
                  have hgr : k < r.val := by omega
                  have hri : i≠r := fun he => by
                    have hh : i.val=r.val := congrArg Fin.val he
                    change k-1=r.val at hh
                    omega
                  have hnc : ¬consecutive i r := by
                    unfold consecutive
                    change ¬(k-1+1=r.val ∨ r.val+1=k-1)
                    omega
                  simp [chainTridiagonal,hri,hnc]
              · simp
            _ = x j := by
              have hc : consecutive i j := Or.inl hji
              simp [chainTridiagonal,hne,hc]
        have hm := congrFun hMx i
        change (∑ r,chainTridiagonal a i r*x r)=0 at hm
        rw [hsum] at hm
        exact hm
  funext i
  exact H i.val i.isLt

theorem chainEnergy_zero_first_coordinate {a : Fin n→ℕ} (ha : ∀ i,0 < a i)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i∈marked a,x i=0)
    (hQ : quadraticEnergy (chainTridiagonal a) x=0)
    (i : Fin n) (hf : i.val=0) : x i=0 := by
  by_cases hi : i∈marked a
  · exact hx i hi
  · by_contra hn
    have hl := chainResidual_negative_of_first ha hi hf
    have hsq : 0 < (x i)^2 := by positivity
    have ht : (∑ j,chainResidual a j*(x j)^2) < 0 := by
      calc
        _ < ∑ _ : Fin n,(0:ℝ) := by
          apply Finset.sum_lt_sum
          · intro j _
            by_cases hj : j∈marked a
            · simp [hx j hj]
            · exact mul_nonpos_of_nonpos_of_nonneg (chainResidual_nonpositive ha hj) (sq_nonneg _)
          · exact ⟨i,Finset.mem_univ _,mul_neg_of_neg_of_pos hl hsq⟩
        _ = _ := by simp
    rw [chainEnergy_on_unmarked x hx] at hQ
    linarith [quadraticEnergy_lapMatrix_nonneg (unmarkedPath a) x]

theorem chainKernel_eq_zero_of_unmarked {a : Fin n→ℕ} (ha : ∀ i,0 < a i)
    (x : EuclideanSpace ℝ (Fin n)) (hx : ∀ i∈marked a,x i=0)
    (hk : Matrix.toEuclideanLin (chainTridiagonal a) x=0) : x=0 := by
  have hQ : quadraticEnergy (chainTridiagonal a) x=0 := by simp [quadraticEnergy,hk]
  have hm : chainTridiagonal a *ᵥ x.ofLp=0 := by
    have h := congrArg WithLp.ofLp hk
    simpa [Matrix.toEuclideanLin,Matrix.toLpLin_apply] using h
  have hz := chainKernel_eq_zero_of_first x.ofLp hm (fun i hi =>
    chainEnergy_zero_first_coordinate ha x hx hQ i hi)
  exact congrArg (WithLp.toLp 2) hz

/-- The quotient matrix has at most one nonnegative eigenvalue per unit of
layer surplus. This includes all zero eigenvalues. -/
theorem chainTridiagonal_nonnegative_count {a : Fin n→ℕ} (ha : ∀ i,0 < a i) :
    Fintype.card {i : Fin n // 0 ≤ (chainTridiagonal_hermitian a).eigenvalues i} ≤
      ∑ i,(a i-1) := by
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (↥(marked a)→ℝ) :=
    { toFun := fun x i => x i.val
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hL (x : EuclideanSpace ℝ (Fin n)) (hx : L x=0) : ∀ i∈marked a,x i=0 :=
    fun i hi => congrFun hx ⟨i,hi⟩
  have h := card_nonnegative_le_observation (chainTridiagonal_hermitian a) L
    (fun x hx => chainEnergy_nonpositive ha x (hL x hx))
    (fun x hx hk => chainKernel_eq_zero_of_unmarked ha x (hL x hx) hk)
  rw [Fintype.card_coe] at h
  exact h.trans (marked_card_le a)

end XuZhou
-- from Conjectures.XuZhouCliqueChain.lean


namespace XuZhou
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V] {n : ℕ}

noncomputable def layerLift (layer : V→Fin n) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun z := WithLp.toLp 2 (fun v => scaledCoordinate (layerSize layer) z.ofLp (layer v))
  map_add' z w := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [scaledCoordinate,mul_add,add_div]
  map_smul' c x := by
    apply WithLp.ofLp_injective 2
    funext i
    simp [scaledCoordinate,div_eq_mul_inv]
    ring

omit [DecidableEq V] in
@[simp] theorem layerLift_apply (layer : V→Fin n) (z : EuclideanSpace ℝ (Fin n)) (v : V) :
    layerLift layer z v = scaledCoordinate (layerSize layer) z.ofLp (layer v) := by
  unfold layerLift
  rfl

omit [DecidableEq V] in
theorem layerLift_injective (layer : V→Fin n) (h : Function.Surjective layer) :
    Function.Injective (layerLift layer) := by
  intro x y hxy
  apply WithLp.ofLp_injective 2
  funext i
  obtain ⟨v,hv⟩ := h i
  have he := congrArg (fun z : EuclideanSpace ℝ V => z v) hxy
  simp only [layerLift_apply,hv,scaledCoordinate] at he
  have hn : (layerSize layer i:ℝ)≠0 := Nat.cast_ne_zero.mpr (layerSize_pos layer h i).ne'
  field_simp [hn] at he
  exact mul_left_cancel₀ (phase_nonzero i) he

/-- The quotient congruence for the graph Laplacian shifted by four. -/
theorem layerCliqueGraph_shifted_energy (layer : V→Fin n) (h : Function.Surjective layer)
    (z : EuclideanSpace ℝ (Fin n)) :
    quadraticEnergy ((layerCliqueGraph layer).lapMatrix ℝ) (layerLift layer z) -
      4*‖layerLift layer z‖^2 = quadraticEnergy (chainTridiagonal (layerSize layer)) z := by
  let a := layerSize layer
  let v := scaledCoordinate a z.ofLp
  have ha := layerSize_pos layer h
  have hx (i : V) : layerLift layer z i = v (layer i) := layerLift_apply layer z i
  rw [layerCliqueGraph_energy layer v _ hx,layerCliqueGraph_norm layer v _ hx]
  change (∑ i,∑ j,if consecutive i j then
      (a i:ℝ)*(a j:ℝ)*(scaledCoordinate a z.ofLp i-scaledCoordinate a z.ofLp j)^2 else 0)/2 -
    4*(∑ i,(a i:ℝ)*(scaledCoordinate a z.ofLp i)^2) = _
  rw [weighted_adjacent_energy a ha,chainEnergy_explicit]
  have hn (i : Fin n) : (a i:ℝ)*(scaledCoordinate a z.ofLp i)^2 = (z i)^2/(a i:ℝ) :=
    scaled_norm_term a z.ofLp i (ha i)
  simp_rw [hn]
  have hd : (∑ i,((leftSize a i:ℝ)+(rightSize a i:ℝ))*(z i)^2/(a i:ℝ)) -
      4*(∑ i,(z i)^2/(a i:ℝ)) = ∑ i,chainDiag a i*(z i)^2 := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    unfold chainDiag
    ring
  linarith only [hd]

omit [DecidableEq V] in
theorem card_eq_layer_count_add_surplus (layer : V→Fin n) (h : Function.Surjective layer) :
    Fintype.card V = n+∑ i,(layerSize layer i-1) := by
  have ha := layerSize_pos layer h
  rw [card_eq_sum_layerSize layer]
  have hh : (∑ _ : Fin n,(1:ℕ)) = n := by simp
  calc
    _ = (∑ _ : Fin n,(1:ℕ)) + ∑ i,(layerSize layer i-1) := by
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      have hi := ha i
      omega
    _ = _ := by rw [hh]

/-- At most twice the total layer surplus contributes eigenvalues at least four.
The count includes equality at the cutoff. -/
theorem cliqueChain_card_eigenvalues_ge_four (layer : V→Fin n) (h : Function.Surjective layer) :
    Fintype.card {i : V // (4:ℝ) ≤ ((layerCliqueGraph layer).isHermitian_lapMatrix ℝ).eigenvalues i} ≤
      2*∑ i,(layerSize layer i-1) := by
  classical
  let a := layerSize layer
  let hM := chainTridiagonal_hermitian a
  let W := strictlyLowSpace hM 0
  let L : W →ₗ[ℝ] EuclideanSpace ℝ V := (layerLift layer).comp W.subtype
  let Z := L.range
  have hf : Function.Injective L := (layerLift_injective layer h).comp Subtype.val_injective
  have hdim : Module.finrank ℝ Z = Fintype.card {i : Fin n // hM.eigenvalues i<0} := by
    change Module.finrank ℝ L.range = _
    rw [LinearMap.finrank_range_of_inj hf]
    exact strictlyLowSpace_finrank hM 0
  have hQ := chainTridiagonal_nonnegative_count (layerSize_pos layer h)
  have hcompl : Fintype.card {i : Fin n // (0:ℝ) ≤ hM.eigenvalues i} =
      n-Fintype.card {i : Fin n // hM.eigenvalues i<0} := by
    simpa only [not_lt,Fintype.card_fin] using Fintype.card_subtype_compl
      (fun i : Fin n => hM.eigenvalues i<0)
  have hlow : n - ∑ i,(a i-1) ≤ Module.finrank ℝ Z := by
    rw [hdim]
    have hQ' : Fintype.card {i : Fin n // 0 ≤ hM.eigenvalues i} ≤ ∑ i,(a i-1) := hQ
    rw [hcompl] at hQ'
    omega
  have hZ (x : Z) (hx : x≠0) :
      quadraticEnergy ((layerCliqueGraph layer).lapMatrix ℝ) x.val < 4*‖x.val‖^2 := by
    obtain ⟨y,hy⟩ := x.property
    have hn : y≠0 := fun hy0 => hx (Subtype.ext (by
      rw [← hy,hy0,map_zero]; rfl))
    have hW := strictlyLowSpace_energy hM 0 y hn
    simp only [zero_mul] at hW
    rw [← hy]
    change quadraticEnergy ((layerCliqueGraph layer).lapMatrix ℝ) (layerLift layer y.val) <
      4*‖layerLift layer y.val‖^2
    rw [← sub_lt_zero,layerCliqueGraph_shifted_energy layer h]
    exact hW
  have ht := card_ge_le_sub_finrank ((layerCliqueGraph layer).isHermitian_lapMatrix ℝ) 4 Z hZ
  have hcard : Fintype.card V = n+∑ i,(a i-1) := card_eq_layer_count_add_surplus layer h
  change _ ≤ 2*(∑ i,(a i-1))
  omega

end XuZhou
-- from Conjectures.XuZhouZeroExtension.lean


namespace XuZhou
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def zeroExtend (s : Finset V) :
    EuclideanSpace ℝ (↥s) →ₗ[ℝ] EuclideanSpace ℝ V where
  toFun x := WithLp.toLp 2 (fun i => if h : i∈s then x ⟨i,h⟩ else 0)
  map_add' x y := by
    apply WithLp.ofLp_injective 2
    funext i
    by_cases hi : i∈s <;> simp [hi]
  map_smul' r x := by
    apply WithLp.ofLp_injective 2
    funext i
    by_cases hi : i∈s <;> simp [hi]

omit [Fintype V] in
@[simp] theorem zeroExtend_apply (s : Finset V) (x : EuclideanSpace ℝ (↥s)) (i : V) :
    zeroExtend s x i = if hi : i∈s then x ⟨i,hi⟩ else 0 := by
  unfold zeroExtend
  rfl

omit [Fintype V] in
theorem zeroExtend_injective (s : Finset V) : Function.Injective (zeroExtend s) := by
  intro x y h
  apply WithLp.ofLp_injective 2
  funext i
  have he := congrArg (fun z : EuclideanSpace ℝ V => z i.val) h
  simpa [i.property] using he

theorem sum_mem_subtype {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α)
    (f : ↥s→ℝ) :
    (∑ i : α,if hi : i∈s then f ⟨i,hi⟩ else 0) = ∑ i : ↥s,f i := by
  let g (i : α) := if hi : i∈s then f ⟨i,hi⟩ else 0
  calc
    _ = ∑ i∈s,g i := by
      symm
      exact Finset.sum_subset (fun _ _ => Finset.mem_univ _)
        (fun i _ hi => by simp [g,hi])
    _ = ∑ i : ↥s,g i.val := Finset.sum_subtype _ (by simp) _
    _ = _ := Finset.sum_congr rfl (fun i _ => by simp [g,i.property])

theorem euclidean_norm_square {ι : Type*} [Fintype ι] (x : EuclideanSpace ℝ ι) :
    ‖x‖^2 = ∑ i,(x i)^2 := by
  rw [← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct,pow_two]

theorem zeroExtend_norm_square (s : Finset V) (x : EuclideanSpace ℝ (↥s)) :
    ‖zeroExtend s x‖^2=‖x‖^2 := by
  rw [euclidean_norm_square,euclidean_norm_square]
  simp only [zeroExtend_apply]
  have h (i : V) : ((if hi : i∈s then x ⟨i,hi⟩ else 0):ℝ)^2 =
      if hi : i∈s then (x ⟨i,hi⟩)^2 else 0 := by
    by_cases hi : i∈s <;> simp [hi]
  simp_rw [h]
  exact sum_mem_subtype s (fun i => (x i)^2)

theorem zeroExtend_energy_submatrix (s : Finset V) (M : Matrix V V ℝ)
    (x : EuclideanSpace ℝ (↥s)) :
    quadraticEnergy M (zeroExtend s x) =
      quadraticEnergy (M.submatrix Subtype.val Subtype.val) x := by
  rw [quadraticEnergy_dotProduct,quadraticEnergy_dotProduct]
  simp only [Matrix.mulVec,dotProduct,Matrix.submatrix_apply]
  have hinner (i : V) : (∑ j : V,M i j*zeroExtend s x j) =
      ∑ j : ↥s,M i j.val*x j := by
    have he (j : V) : M i j*zeroExtend s x j =
        if hj : j∈s then M i j*x ⟨j,hj⟩ else 0 := by
      by_cases hj : j∈s <;> simp [hj]
    simp_rw [he]
    exact sum_mem_subtype s (fun j => M i j.val*x j)
  change (∑ i : V,zeroExtend s x i*(∑ j : V,M i j*zeroExtend s x j)) = _
  simp_rw [hinner]
  have he (i : V) : zeroExtend s x i * (∑ j : ↥s,M i j.val*x j) =
      if hi : i∈s then x ⟨i,hi⟩*(∑ j : ↥s,M i j.val*x j) else 0 := by
    by_cases hi : i∈s <;> simp [hi]
  simp_rw [he]
  exact sum_mem_subtype s (fun i => x i * (∑ j : ↥s,M i.val j.val*x j))

theorem quadraticEnergy_add (A B : Matrix V V ℝ) (x : EuclideanSpace ℝ V) :
    quadraticEnergy (A+B) x=quadraticEnergy A x+quadraticEnergy B x := by
  simp only [quadraticEnergy,map_add,LinearMap.add_apply,inner_add_right]

/-- The literal induced graph, written on the finset subtype so that all
Euclidean and finite counting instances use the same carrier. -/
def inducedGraph (G : SimpleGraph V) (s : Finset V) : SimpleGraph (↥s) :=
  G.induce (↑s : Set V)

instance (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    DecidableRel (inducedGraph G s).Adj := fun i j => inferInstanceAs (Decidable (G.Adj i.val j.val))

theorem map_inducedGraph_neighbors (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (i : ↥s) :
    ((inducedGraph G s).neighborFinset i).map
      ⟨Subtype.val,Subtype.val_injective⟩ = G.neighborFinset i.val ∩ s := by
  ext v
  constructor
  · intro h
    obtain ⟨j,hj,rfl⟩ := Finset.mem_map.mp h
    have hAdj : (inducedGraph G s).Adj i j := by simpa only [SimpleGraph.mem_neighborFinset] using hj
    have hp : G.Adj i.val j.val := hAdj
    have hmem : j.val ∈ G.neighborFinset i.val := by simpa only [SimpleGraph.mem_neighborFinset] using hp
    exact Finset.mem_inter.mpr ⟨hmem,j.property⟩
  · intro h
    obtain ⟨h1,h2⟩ := Finset.mem_inter.mp h
    have hAdj : G.Adj i.val v := by simpa only [SimpleGraph.mem_neighborFinset] using h1
    have hp : (inducedGraph G s).Adj i ⟨v,h2⟩ := hAdj
    exact Finset.mem_map.mpr ⟨⟨v,h2⟩,by simpa only [SimpleGraph.mem_neighborFinset] using hp,rfl⟩

theorem induce_degree_lower (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (i : ↥s) : (inducedGraph G s).degree i ≤ G.degree i.val := by
  have h := map_inducedGraph_neighbors G s i
  have hc := congrArg Finset.card h
  simp only [Finset.card_map] at hc
  unfold SimpleGraph.degree
  exact hc.le.trans (Finset.card_le_card Finset.inter_subset_left)

theorem induce_degree_upper (G : SimpleGraph V) [DecidableRel G.Adj]
    (s : Finset V) (i : ↥s) :
    G.degree i.val ≤ (inducedGraph G s).degree i + (Fintype.card V-s.card) := by
  have h := map_inducedGraph_neighbors G s i
  have hc := congrArg Finset.card h
  simp only [Finset.card_map] at hc
  have H := Finset.card_sdiff_add_card_inter (G.neighborFinset i.val) s
  have hs : (G.neighborFinset i.val \ s).card ≤ Fintype.card V-s.card := by
    have hsub : (G.neighborFinset i.val \ s) ⊆ Finset.univ \ s := by
      intro v hv
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hv).2⟩
    simpa [Finset.card_sdiff] using Finset.card_le_card hsub
  unfold SimpleGraph.degree
  rw [hc]
  omega

noncomputable def lostDegree (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (i : ↥s) : ℝ := (G.degree i.val:ℝ)-((inducedGraph G s).degree i:ℝ)

theorem lapMatrix_restriction (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V) :
    (G.lapMatrix ℝ).submatrix Subtype.val Subtype.val =
      (inducedGraph G s).lapMatrix ℝ + Matrix.diagonal (lostDegree G s) := by
  ext i j
  by_cases h : i=j
  · subst j
    simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,lostDegree,inducedGraph]
  · have hv : i.val≠j.val := fun he => h (Subtype.ext he)
    simp [SimpleGraph.lapMatrix,SimpleGraph.degMatrix,SimpleGraph.adjMatrix,h,hv,inducedGraph]

/-- Restrict to a retained vertex set, then extend by zero. The energy
increase is at most the number of discarded vertices times squared norm. -/
theorem zeroExtend_energy_le (G : SimpleGraph V) [DecidableRel G.Adj] (s : Finset V)
    (x : EuclideanSpace ℝ (↥s)) :
    quadraticEnergy (G.lapMatrix ℝ) (zeroExtend s x) ≤
      quadraticEnergy ((inducedGraph G s).lapMatrix ℝ) x +
        ((Fintype.card V-s.card:ℕ):ℝ)*‖x‖^2 := by
  rw [zeroExtend_energy_submatrix,lapMatrix_restriction G s,quadraticEnergy_add,
    quadraticEnergy_diagonal,euclidean_norm_square,Finset.mul_sum]
  apply add_le_add_right
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hh := induce_degree_upper G s i
  have hr : (G.degree i.val:ℝ) ≤ ((inducedGraph G s).degree i:ℝ)+
      ((Fintype.card V-s.card:ℕ):ℝ) := by exact_mod_cast hh
  unfold lostDegree
  linarith

end XuZhou
-- from Conjectures.XuZhouDiameter.lean


namespace XuZhou
open Matrix Finset
open scoped Matrix BigOperators InnerProductSpace

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem induce_layerCliqueGraph {d : ℕ} (layer : V→Fin d) (s : Finset V) :
    inducedGraph (layerCliqueGraph layer) s =
      layerCliqueGraph (fun u : ↥s => layer u.val) := by
  ext u v
  change (u.val≠v.val ∧ (layer u.val).val ≤ (layer v.val).val+1 ∧
      (layer v.val).val ≤ (layer u.val).val+1) ↔ _
  change _ ↔ (u≠v ∧ (layer u.val).val ≤ (layer v.val).val+1 ∧
      (layer v.val).val ≤ (layer u.val).val+1)
  constructor
  · rintro ⟨hn,h1,h2⟩
    exact ⟨fun h => hn (congrArg Subtype.val h),h1,h2⟩
  · rintro ⟨hn,h1,h2⟩
    exact ⟨fun h => hn (Subtype.ext h),h1,h2⟩

theorem lapMatrix_congr {A B : SimpleGraph V} [dA : DecidableRel A.Adj]
    [dB : DecidableRel B.Adj] (h : A=B) : A.lapMatrix ℝ=B.lapMatrix ℝ := by
  subst B
  have hdec : dB=dA := Subsingleton.elim _ _
  cases hdec
  rfl

noncomputable def laplacianCount (G : SimpleGraph V) [DecidableRel G.Adj]
    (lo hi : ℝ) : ℕ :=
  Fintype.card {i : V // lo ≤ (G.isHermitian_lapMatrix ℝ).eigenvalues i ∧
    (G.isHermitian_lapMatrix ℝ).eigenvalues i ≤ hi}

/-- Xu–Zhou's Conjecture 1.1 (preprint Conjecture 5.1), with multiplicity and
the original closed interval. -/
theorem diameter_laplacian_conjecture (G : SimpleGraph V) [DecidableRel G.Adj]
    (connected : G.Connected) (c : ℕ)
    (hd : 2 ≤ G.diam) (hc : c ≤ G.diam-2)
    (hsize : G.diam ≤ Fintype.card V-2-c) :
    laplacianCount G ((Fintype.card V-G.diam+2-c:ℕ):ℝ) (Fintype.card V:ℝ) ≤
      Fintype.card V-G.diam+c := by
  classical
  let d := G.diam
  let n := Fintype.card V
  have hd' : 2 ≤ d := hd
  have hc' : c ≤ d-2 := hc
  have hn : d+1+(c+1) ≤ n := by
    have hh : d ≤ n-2-c := hsize
    omega
  obtain ⟨layer,hsurj,hG⟩ := exists_diameter_layering G connected
  obtain ⟨s,hs,hsurj'⟩ := exists_retained_layers layer hsurj hn
  let K := layerCliqueGraph layer
  let J := layerCliqueGraph (fun u : ↥s => layer u.val)
  let hJ := J.isHermitian_lapMatrix ℝ
  let hM := G.isHermitian_lapMatrix ℝ
  let W := strictlyLowSpace hJ 4
  let L : W →ₗ[ℝ] EuclideanSpace ℝ V := (zeroExtend s).comp W.subtype
  let Z := L.range
  have hf : Function.Injective L := (zeroExtend_injective s).comp Subtype.val_injective
  have hs' : s.card=d+1+(c+1) := hs
  have hnum : Fintype.card (↥s)=d+1+(c+1) := Fintype.card_coe s |>.trans hs'
  have hsurplus : (∑ i,(layerSize (fun u : ↥s => layer u.val) i-1))=c+1 := by
    have hh := card_eq_layer_count_add_surplus (fun u : ↥s => layer u.val) hsurj'
    change Fintype.card (↥s)=d+1+_ at hh
    rw [hnum] at hh
    omega
  have hhigh : Fintype.card {i : ↥s // (4:ℝ) ≤ hJ.eigenvalues i} ≤ 2*(c+1) := by
    have H := cliqueChain_card_eigenvalues_ge_four (fun u : ↥s => layer u.val) hsurj'
    rw [hsurplus] at H
    exact H
  have hcompl : Fintype.card {i : ↥s // (4:ℝ) ≤ hJ.eigenvalues i} =
      s.card-Fintype.card {i : ↥s // hJ.eigenvalues i < (4:ℝ)} := by
    simpa only [not_lt,Fintype.card_coe] using
      Fintype.card_subtype_compl (fun i : ↥s => hJ.eigenvalues i<(4:ℝ))
  have hdim : Module.finrank ℝ Z=Fintype.card {i : ↥s // hJ.eigenvalues i<(4:ℝ)} := by
    change Module.finrank ℝ L.range=_
    rw [LinearMap.finrank_range_of_inj hf]
    exact strictlyLowSpace_finrank hJ 4
  have hlow : d-c ≤ Module.finrank ℝ Z := by
    rw [hcompl] at hhigh
    omega
  let cutoff : ℝ := (4:ℝ)+((n-s.card:ℕ):ℝ)
  have hJliteral : inducedGraph K s=J := induce_layerCliqueGraph layer s
  have hZ (x : Z) (hx : x≠0) : quadraticEnergy (G.lapMatrix ℝ) x.val < cutoff*‖x.val‖^2 := by
    obtain ⟨y,hy⟩ := x.property
    have hnz : y≠0 := fun he => hx (Subtype.ext (by
      rw [← hy,he,map_zero]; rfl))
    have hlowE := strictlyLowSpace_energy hJ 4 y hnz
    rw [← hy]
    change quadraticEnergy (G.lapMatrix ℝ) (zeroExtend s y.val) <
      cutoff*‖zeroExtend s y.val‖^2
    have hmono := quadraticEnergy_lapMatrix_mono G K hG (zeroExtend s y.val)
    have hzero := zeroExtend_energy_le K s y.val
    rw [lapMatrix_congr hJliteral] at hzero
    rw [zeroExtend_norm_square]
    unfold cutoff n
    linarith
  have H := card_ge_le_sub_finrank hM cutoff Z hZ
  have hcutN : 4+(n-s.card)=n-d+2-c := by omega
  have hcut : cutoff=((n-d+2-c:ℕ):ℝ) := by
    unfold cutoff
    exact_mod_cast hcutN
  rw [hcut] at H
  calc
    _ ≤ Fintype.card {i : V // ((n-d+2-c:ℕ):ℝ) ≤ hM.eigenvalues i} := by
      unfold laplacianCount
      apply Fintype.card_le_of_injective
        (fun i => ⟨i.val,i.property.1⟩)
      intro u v huv
      apply Subtype.ext
      exact congrArg (fun x : { i : V // ((n-d+2-c:ℕ):ℝ) ≤ hM.eigenvalues i } => x.val) huv
    _ ≤ n-d+c := by
      exact H.trans (by omega)

end XuZhou

namespace XuZhouBridge

theorem herm_eig₀_congr {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

theorem lap_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    Prove2MeLaplacianDiameter.laplacian G = G.lapMatrix ℝ := by
  classical
  ext i j
  have hdeg : Prove2MeLaplacianDiameter.degree G i = (G.degree i : ℝ) := by
    unfold Prove2MeLaplacianDiameter.degree Prove2MeLaplacianDiameter.adjacency
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter,
      Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun v _ => ?_)
    by_cases hv : G.Adj i v <;> simp [hv]
  simp only [Prove2MeLaplacianDiameter.laplacian, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
    Matrix.sub_apply, Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, hdeg]
  unfold Prove2MeLaplacianDiameter.adjacency
  by_cases hij : i = j
  · subst hij; simp
  · by_cases ha : G.Adj i j <;> simp [hij, ha]

theorem count_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (a b : ℝ) :
    Prove2MeLaplacianDiameter.countSpectrum G a b = XuZhou.laplacianCount G a b := by
  classical
  unfold Prove2MeLaplacianDiameter.countSpectrum XuZhou.laplacianCount
  rw [herm_eig₀_congr (lap_eq G) (Prove2MeLaplacianDiameter.laplacianHermitian G)
    (G.isHermitian_lapMatrix ℝ)]
  rw [← Fintype.card_subtype]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Fintype.equivOfCardEq (Fintype.card_fin _)) ?_
  intro j
  simp only [Matrix.IsHermitian.eigenvalues, Equiv.symm_apply_apply, Set.mem_Icc]

end XuZhouBridge

theorem solution (n d c : ℕ) (G : SimpleGraph (Fin n)) (hG : G.Connected)
    (diameter : G.diam = d) (hc : c ≤ d - 2) (hd : max 2 c ≤ d)
    (hn : d ≤ n - 2 - c) :
    Prove2MeLaplacianDiameter.countSpectrum G ((n : ℝ) - d + 2 - c) n ≤ n - d + c := by
  classical
  have h2 : 2 ≤ d := le_trans (le_max_left _ _) hd
  have H := XuZhou.diameter_laplacian_conjecture G hG c (by rw [diameter]; exact h2)
    (by rw [diameter]; exact hc) (by rw [diameter, Fintype.card_fin]; exact hn)
  rw [diameter, Fintype.card_fin] at H
  rw [XuZhouBridge.count_eq]
  obtain ⟨k, rfl⟩ : ∃ k, n = d + c + 2 + k := ⟨n - (d + c + 2), by omega⟩
  have hcast : (((d + c + 2 + k) - d + 2 - c : ℕ) : ℝ) = ((d + c + 2 + k : ℕ) : ℝ) - d + 2 - c := by
    rw [show (d + c + 2 + k) - d + 2 - c = k + 4 by omega]; push_cast; ring
  rw [hcast] at H
  exact H
