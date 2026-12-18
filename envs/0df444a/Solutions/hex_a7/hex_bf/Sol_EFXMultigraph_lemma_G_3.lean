-- Prove2me | solution 1 for EFXMultigraph.lemma_G_3
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-12-18T07:22:36.347762+00:00
-- url     : https://prove2.me/submissions/88ee5674-dd9e-47ec-99de-703345130799

import Mathlib
import Definitions.hex_0a.hex_83.Def_EFXMultigraph_Model
import Definitions.hex_01.hex_93.Def_EFXMultigraph_UnitBundles
import Definitions.hex_1f.hex_23.Def_EFXMultigraph_ResentGraph
import Definitions.hex_bb.hex_43.Def_EFXMultigraph_Dumping
import Definitions.hex_3c.hex_47.Def_EFXMultigraph_MainCases

set_option autoImplicit false

open Classical

namespace EFXMultigraph.GBcex

open EFXMultigraph

def ends3 : Fin 6 → Sym2 (Fin 3) := ![s(0,1), s(0,1), s(1,2), s(1,2), s(0,2), s(0,2)]

def Γ : Multigraph 3 6 := ⟨ends3, by intro g; fin_cases g <;> decide⟩

noncomputable def w : Fin 3 → Fin 6 → ℝ :=
  ![![1, 1, 0, 0, 1, 1/2], ![1, 1/2, 2, 1, 0, 0], ![0, 0, 2, 1, 1/2, 1]]

noncomputable def val (x : Fin 3) (S : Finset (Fin 6)) : ℝ := ∑ g ∈ S, w x g

lemma w_nonneg (x : Fin 3) (g : Fin 6) : 0 ≤ w x g := by
  fin_cases x <;> fin_cases g <;> simp [w, Matrix.cons_val] <;> norm_num

lemma w_zero (x : Fin 3) (g : Fin 6) (h : x ∉ Γ.ends g) : w x g = 0 := by
  fin_cases x <;> fin_cases g <;> simp_all [w, Γ, ends3, Matrix.cons_val]


lemma val_nonneg (x : Fin 3) (S : Finset (Fin 6)) : 0 ≤ val x S :=
  Finset.sum_nonneg fun g _ => w_nonneg x g

lemma val_mono (x : Fin 3) (S T : Finset (Fin 6)) (h : S ⊆ T) : val x S ≤ val x T :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun g _ _ => w_nonneg x g

lemma val_supp (x : Fin 3) (S : Finset (Fin 6)) : val x S = val x (S ∩ Γ.E x) := by
  unfold val
  symm
  apply Finset.sum_subset Finset.inter_subset_left
  intro g hg hn
  apply w_zero
  intro hx
  exact hn (Finset.mem_inter.2 ⟨hg, by simp [Multigraph.E, hx]⟩)

noncomputable def Inst : MultigraphInstance 3 6 where
  v := val
  nonneg := fun x S => val_nonneg x S
  mono := fun x S T h => val_mono x S T h
  graph := Γ
  supported := val_supp

lemma Inst_canc : Inst.Cancelable := by
  intro x S T g hg h
  have h1 : g ∉ S := fun h' => hg (Finset.mem_union_left _ h')
  have h2 : g ∉ T := fun h' => hg (Finset.mem_union_right _ h')
  change val x (insert g T) < val x (insert g S) at h
  change val x T < val x S
  unfold val at *
  rw [Finset.sum_insert h1, Finset.sum_insert h2] at h
  linarith

def A : Fin 3 → Fin 3 → Finset (Fin 6) := ![![∅, {0}, {4}], ![{0}, ∅, {2}], ![{5}, {2}, ∅]]
def B : Fin 3 → Fin 3 → Finset (Fin 6) := ![![∅, {1}, {5}], ![{1}, ∅, {3}], ![{4}, {3}, ∅]]

lemma card_le (S T : Finset (Fin 6)) (x : Fin 3) (hT : T.card ≤ 1) :
    ¬ StronglyEnviesBundle (val x) S T := by
  rintro ⟨g, hg, hlt⟩
  have : T.erase g = ∅ := by
    rw [← Finset.card_eq_zero, Finset.card_erase_of_mem hg]; omega
  rw [this] at hlt
  have := val_nonneg x S
  simp only [val, Finset.sum_empty] at hlt this; linarith

lemma A_card (i j : Fin 3) : (A i j).card ≤ 1 := by fin_cases i <;> fin_cases j <;> decide
lemma B_card (i j : Fin 3) : (B i j).card ≤ 1 := by fin_cases i <;> fin_cases j <;> decide

noncomputable def U : UnitBundles Inst where
  a := A
  b := B
  disjoint := by intro i j; fin_cases i <;> fin_cases j <;> decide
  cover := by intro i j; fin_cases i <;> fin_cases j <;> decide
  feasible := fun i j => ⟨card_le _ _ _ (B_card i j), card_le _ _ _ (A_card i j)⟩
  a_ge_b := by
    intro i j; change val i (B i j) ≤ val i (A i j)
    fin_cases i <;> fin_cases j <;> simp [val, A, B, w, Matrix.cons_val] <;> norm_num
  balanced := by
    intro i j; change max (val i (A j i)) (val i (B j i)) ≤ val i (A i j) ∧
      val i (B i j) ≤ min (val i (A j i)) (val i (B j i))
    fin_cases i <;> fin_cases j <;> simp [val, A, B, w, Matrix.cons_val] <;> norm_num

def X0 : Alloc 3 6 := ![{1}, {3}, {2}]

lemma res_X (x y : Fin 3) : Resents U X0 x y ↔ (x = 1 ∧ y = 2) := by
  unfold Resents
  change x ≠ y ∧ val x (X0 x) < val x (A x y) ↔ _
  fin_cases x <;> fin_cases y <;> simp [val, A, X0, w, Matrix.cons_val] <;> norm_num


lemma Ua : U.a = A := rfl
lemma Ub : U.b = B := rfl
lemma Iv : Inst.v = val := rfl
lemma Ig : Inst.graph = Γ := rfl

lemma acyc_of_rank {n : ℕ} {R : Fin n → Fin n → Prop} (f : Fin n → ℕ)
    (hf : ∀ u w, R u w → f w < f u)
    (hin : ∀ w u u', R u w → R u' w → u = u') : (SimpleGraph.fromRel R).IsAcyclic := by
  intro v c hc
  obtain ⟨x, hx, hmin⟩ := c.support.toFinset.exists_min_image f ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  have hc' : (c.rotate x hx).IsCycle := hc.rotate hx
  set d := c.rotate x hx
  have hmin' : ∀ y ∈ d.support, f x ≤ f y := by
    intro y hy
    exact hmin y (List.mem_toFinset.2 ((c.mem_support_rotate_iff x hx).1 hy))
  have hnn := hc'.not_nil
  have hy := SimpleGraph.Walk.adj_snd hnn
  have hz := SimpleGraph.Walk.adj_penultimate hnn
  have hne := hc'.snd_ne_penultimate
  have hfy := hmin' _ (d.getVert_mem_support 1)
  have hfz := hmin' _ (d.getVert_mem_support (d.length - 1))
  rw [SimpleGraph.fromRel_adj] at hy hz
  have ry : R d.snd x := by
    rcases hy.2 with h | h
    · exact absurd (hf _ _ h) (not_lt.2 hfy)
    · exact h
  have rz : R d.penultimate x := by
    rcases hz.2 with h | h
    · exact h
    · exact absurd (hf _ _ h) (not_lt.2 hfz)
  exact hne (hin x _ _ ry rz)

lemma isRes_X (y : Fin 3) : IsResented U X0 y ↔ y = 2 := by
  constructor
  · rintro ⟨x, h⟩; exact ((res_X x y).1 h).2
  · rintro rfl; exact ⟨1, (res_X 1 2).2 ⟨rfl, rfl⟩⟩

lemma orient_X : IsOrientation Inst.graph X0 := by
  rw [Ig]
  refine ⟨?_, ?_⟩
  · intro x y hxy
    fin_cases x <;> fin_cases y <;> first | exact absurd rfl hxy | decide
  · intro x; fin_cases x <;> decide

lemma unitary_X : IsUnitary U X0 := by
  intro x
  refine ⟨?_, ?_⟩
  · intro j hj
    rw [Ua, Ub, Ig]; unfold Holds
    fin_cases x <;> fin_cases j <;> first | exact absurd rfl hj | decide
  · rintro C ⟨p, q, hpq, hC⟩ hd
    rw [Iv]
    rw [Ua, Ub] at hC
    fin_cases p <;> fin_cases q <;> (first | exact absurd rfl hpq | skip) <;>
      rcases hC with rfl | rfl <;> fin_cases x <;>
      first
        | exact absurd hd (by decide)
        | (simp [val, A, B, X0, w, Matrix.cons_val]; try norm_num)

lemma forest_X : ResentForest U X0 := by
  have hR : Resents U X0 = fun x y => x = 1 ∧ y = 2 := by
    funext x y; exact propext (res_X x y)
  unfold ResentForest
  rw [hR]
  refine ⟨acyc_of_rank (fun x => if x = 1 then 1 else 0) ?_ ?_, ?_⟩
  · rintro u w ⟨rfl, rfl⟩; decide
  · rintro w u u' ⟨rfl, rfl⟩ ⟨h, -⟩; exact h.symm
  · rintro u w ⟨rfl, rfl⟩ ⟨h, -⟩; exact absurd h (by decide)

lemma hX0 : IsHeightOne U X0 := by
  refine ⟨⟨orient_X, unitary_X, forest_X, ?_⟩, ?_⟩
  · intro i j h
    obtain ⟨rfl, rfl⟩ := (res_X i j).1 h
    rw [Ua]; decide
  · intro u w z h1 h2
    obtain ⟨-, rfl⟩ := (res_X _ _).1 h1
    exact absurd ((res_X _ _).1 h2).1 (by decide)

def Y0 : Alloc 3 6 := ![{0, 4}, {2}, ∅]
def Y1 : Alloc 3 6 := ![{0, 4}, {2}, {5}]

lemma f1_eq : f1Assign U X0 2 1 0 = Y0 := by
  funext r
  fin_cases r <;> simp only [f1Assign, Ua, Ig] <;> decide

lemma upd_eq : Function.update Y0 2 {5} = Y1 := by
  funext r; fin_cases r <;> decide

lemma res_Y1 (x y : Fin 3) : Resents U Y1 x y ↔ (x = 2 ∧ y = 1) := by
  unfold Resents
  change x ≠ y ∧ val x (Y1 x) < val x (A x y) ↔ _
  fin_cases x <;> fin_cases y <;> simp [val, A, Y1, w, Matrix.cons_val] <;> norm_num

lemma choose_ok : IsChoose U Y0 2 {5} := by
  have hc : FreeCandidate U Y0 2 {5} := ⟨⟨0, by decide, Or.inl (by rw [Ua]; decide)⟩, by decide⟩
  refine ⟨fun _ => ⟨hc, ?_⟩, fun h => absurd ⟨_, hc⟩ h⟩
  rintro C ⟨⟨j, hj, hC⟩, hd⟩
  rw [Ua, Ub] at hC
  rw [Iv]
  fin_cases j <;> (first | exact absurd rfl hj | skip) <;> rcases hC with rfl | rfl <;>
    first
      | exact absurd hd (by decide)
      | (simp [val, A, B, w, Matrix.cons_val]; try norm_num)

lemma resSet_X : resentedSet U X0 = {2} := by
  ext y; simp [resentedSet, isRes_X]

lemma Dset_X : Dset U X0 0 = {4} := by
  unfold Dset; rw [resSet_X, Ub]; decide

lemma Aset_X : Aset U X0 1 = {0} := by
  unfold Aset; rw [Ua, Ig]; decide

theorem disproof : ¬ (∀ {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsHeightOne U X) (i j k : Fin n)
    (hk : ¬ IsResented U X k) (hone : ∀ x, x ≠ k → HoldsAtMostOneUnit U X x)
    (hprop : ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q))
    (X' : Alloc n m) (hF1 : F1Result U X i j k X'),
    FP1to5 U X' k j i) := by
  intro h
  have hk0 : ¬ IsResented U X0 0 := fun h => absurd ((isRes_X 0).1 h) (by decide)
  have hone0 : ∀ x, x ≠ (0 : Fin 3) → HoldsAtMostOneUnit U X0 x := by
    intro x hx
    right
    fin_cases x
    · exact absurd rfl hx
    · exact ⟨2, by decide, Or.inr (by rw [Ub]; decide)⟩
    · exact ⟨1, by decide, Or.inl (by rw [Ua]; decide)⟩
  have hres12 : Resents U X0 1 2 := (res_X 1 2).2 ⟨rfl, rfl⟩
  have hmost : MostResents U X0 1 2 := by
    refine ⟨hres12, fun l hl => ?_⟩
    rw [Iv, Ua]
    fin_cases l
    · simp [val, A, w, Matrix.cons_val] <;> try norm_num
    · exact absurd rfl hl
    · exact le_refl _
  have hprop0 : ∀ p q, Resents U X0 p q → p ≠ 0 → MostResents U X0 p q →
      Inst.v p (Aset U X0 p ∪ X0 p) ≤ Inst.v p (U.a p q) := by
    intro p q hpq _ _
    obtain ⟨rfl, rfl⟩ := (res_X p q).1 hpq
    rw [Aset_X, Iv, Ua]
    simp [val, A, X0, w, Matrix.cons_val] <;> try norm_num
  have hpre : F1Pre U X0 2 1 0 := by
    refine ⟨hX0, by decide, hres12, hk0, ?_, ?_, hone0, hmost⟩
    · rw [Dset_X, Iv, Ua]
      simp [val, A, X0, w, Matrix.cons_val] <;> try norm_num
    · unfold Possesses Holds; rw [Ua, Ig]; decide
  have hF1 : F1Result U X0 2 1 0 (Function.update (f1Assign U X0 2 1 0) 2 {5}) := by
    refine ⟨hpre, {5}, by rw [f1_eq]; exact choose_ok, 0, fun _ => _, fun _ => 2,
      ⟨rfl, rfl, fun s hs => absurd hs (Nat.not_lt_zero s)⟩, ?_, rfl⟩
    rw [f1_eq, upd_eq]
    rintro ⟨x, y, z, -, h1, h2⟩
    obtain ⟨-, rfl⟩ := (res_Y1 _ _).1 h1
    exact absurd ((res_Y1 _ _).1 h2).1 (by decide)
  have h3 := (h Inst Inst_canc U X0 hX0 2 1 0 hk0 hone0 hprop0 _ hF1).2.2.1 2 (by decide)
  apply h3
  rw [f1_eq, upd_eq, Ua, Ig]
  unfold Possesses Holds
  decide

end EFXMultigraph.GBcex

open EFXMultigraph in
theorem solution : ¬ (∀ {n m : ℕ} (I : MultigraphInstance n m) (hI : I.Cancelable) (U : UnitBundles I)
    (X : Alloc n m) (hX : IsHeightOne U X) (i j k : Fin n)
    (hk : ¬ IsResented U X k) (hone : ∀ x, x ≠ k → HoldsAtMostOneUnit U X x)
    (hprop : ∀ p q, Resents U X p q → p ≠ k → MostResents U X p q →
      I.v p (Aset U X p ∪ X p) ≤ I.v p (U.a p q))
    (X' : Alloc n m) (hF1 : F1Result U X i j k X'),
    FP1to5 U X' k j i) :=
  EFXMultigraph.GBcex.disproof
