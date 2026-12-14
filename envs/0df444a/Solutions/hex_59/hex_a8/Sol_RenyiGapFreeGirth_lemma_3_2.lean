-- Prove2me | solution 1 for RenyiGapFreeGirth.lemma_3_2
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T16:03:42.476538+00:00
-- url     : https://prove2.me/submissions/b6ae6ad4-9f2a-4923-a990-1bf5286e1212

import Mathlib
import Definitions.hex_45.hex_a3.Def_RenyiGapFreeGirth_Quantum
import Definitions.hex_30.hex_1a.Def_RenyiGapFreeGirth_Graph

open Matrix
open scoped ComplexOrder

open RenyiGapFreeGirth

namespace P2M_59a88414

section rhsSec
variable {R : Type*} [CommRing R]

/-- Right-hand side of the incidence equation at position `pos`. -/
def rhs (P L : ℕ → R) (pos : ℕ) : R :=
  if pos = 2 then L 1 * P 1
  else if pos = 3 then L 2 * P 1
  else if pos = 4 then L 1 * P 2
  else
    if (pos + 3) % 4 = 0 then L 1 * P (posUp ((pos + 3) / 4 - 1))
    else if (pos + 3) % 4 = 1 then L (posDown ((pos + 3) / 4 - 1)) * P 1
    else if (pos + 3) % 4 = 2 then L (posDiag ((pos + 3) / 4)) * P 1
    else L 1 * P (posDiag' ((pos + 3) / 4))

theorem incEq_iff (P L : ℕ → R) (pos : ℕ) : incEq P L pos ↔ L pos - P pos = rhs P L pos := by
  unfold incEq rhs
  split_ifs <;> subst_vars <;> exact Iff.rfl

theorem posUp_lt (pos : ℕ) (h5 : 5 ≤ pos) (hm : (pos + 3) % 4 = 0) :
    1 ≤ posUp ((pos + 3) / 4 - 1) ∧ posUp ((pos + 3) / 4 - 1) < pos := by
  unfold posUp; split_ifs <;> omega

theorem posDown_lt (pos : ℕ) (h5 : 5 ≤ pos) (hm : (pos + 3) % 4 = 1) :
    1 ≤ posDown ((pos + 3) / 4 - 1) ∧ posDown ((pos + 3) / 4 - 1) < pos := by
  unfold posDown; split_ifs <;> omega

theorem posDiag_lt (pos : ℕ) (h5 : 5 ≤ pos) (hm : (pos + 3) % 4 = 2) :
    1 ≤ posDiag ((pos + 3) / 4) ∧ posDiag ((pos + 3) / 4) < pos := by
  unfold posDiag; split_ifs <;> omega

theorem posDiag'_lt (pos : ℕ) (h5 : 5 ≤ pos) (hm : (pos + 3) % 4 = 3) :
    1 ≤ posDiag' ((pos + 3) / 4) ∧ posDiag' ((pos + 3) / 4) < pos := by
  unfold posDiag'; split_ifs <;> omega

theorem rhs_congr_L (P L L' : ℕ → R) (pos : ℕ) (hpos : 2 ≤ pos)
    (h : ∀ m, 1 ≤ m → m < pos → L m = L' m) : rhs P L pos = rhs P L' pos := by
  unfold rhs
  split_ifs
  · rw [h 1 (by omega) (by omega)]
  · rw [h 2 (by omega) (by omega)]
  · rw [h 1 (by omega) (by omega)]
  · rw [h 1 (by omega) (by omega)]
  · have := posDown_lt pos (by omega) (by omega); rw [h _ this.1 this.2]
  · have := posDiag_lt pos (by omega) (by omega); rw [h _ this.1 this.2]
  · rw [h 1 (by omega) (by omega)]

theorem rhs_congr_P (P P' L : ℕ → R) (pos : ℕ) (hpos : 2 ≤ pos)
    (h : ∀ m, 1 ≤ m → m < pos → P m = P' m) : rhs P L pos = rhs P' L pos := by
  unfold rhs
  split_ifs
  · rw [h 1 (by omega) (by omega)]
  · rw [h 1 (by omega) (by omega)]
  · rw [h 2 (by omega) (by omega)]
  · have := posUp_lt pos (by omega) (by omega); rw [h _ this.1 this.2]
  · rw [h 1 (by omega) (by omega)]
  · rw [h 1 (by omega) (by omega)]
  · have := posDiag'_lt pos (by omega) (by omega); rw [h _ this.1 this.2]

/-- Residual of the incidence system at position `pos` (position `1` records the colour). -/
def res (P L : ℕ → R) (pos : ℕ) : R :=
  if pos = 1 then L 1 + P 1 else L pos - P pos - rhs P L pos

end rhsSec

section resVecSec
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ν : ℕ}

theorem cv_succ (x : Fin ν → F) (j : Fin ν) : cv (id : F → F) x (j.val + 1) = x j := by
  simp [cv]

theorem cv_out (x : Fin ν → F) (m : ℕ) (hm : ¬ (0 < m ∧ m ≤ ν)) : cv (id : F → F) x m = 0 := by
  simp only [cv, dif_neg hm]

def resVec (p l : Fin ν → F) : Fin ν → F :=
  fun j => res (cv id p) (cv id l) (j.val + 1)

theorem resVec_inj_L (p : Fin ν → F) : Function.Injective (fun l => resVec p l) := by
  intro l l' h
  simp only at h
  have key : ∀ m, cv (id : F → F) l m = cv id l' m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : 0 < m ∧ m ≤ ν
      · have hj := congrFun h ⟨m - 1, by omega⟩
        simp only [resVec, res] at hj
        rw [show m - 1 + 1 = m by omega] at hj
        by_cases h1 : m = 1
        · subst h1
          rw [if_pos rfl, if_pos rfl] at hj
          exact add_right_cancel hj
        · rw [if_neg h1, if_neg h1] at hj
          have hr := rhs_congr_L (cv id p) (cv id l) (cv id l') m (by omega)
            (fun k _ hk2 => ih k hk2)
          rw [hr] at hj
          exact sub_left_inj.mp (sub_left_inj.mp hj)
      · rw [cv_out _ _ hm, cv_out _ _ hm]
  funext j
  have := key (j.val + 1)
  rwa [cv_succ, cv_succ] at this

theorem resVec_inj_P (l : Fin ν → F) : Function.Injective (fun p => resVec p l) := by
  intro p p' h
  simp only at h
  have key : ∀ m, cv (id : F → F) p m = cv id p' m := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      by_cases hm : 0 < m ∧ m ≤ ν
      · have hj := congrFun h ⟨m - 1, by omega⟩
        simp only [resVec, res] at hj
        rw [show m - 1 + 1 = m by omega] at hj
        by_cases h1 : m = 1
        · subst h1
          rw [if_pos rfl, if_pos rfl] at hj
          exact add_left_cancel hj
        · rw [if_neg h1, if_neg h1] at hj
          have hr := rhs_congr_P (cv id p) (cv id p') (cv id l) m (by omega)
            (fun k _ hk2 => ih k hk2)
          rw [hr] at hj
          exact sub_right_inj.mp (sub_left_inj.mp hj)
      · rw [cv_out _ _ hm, cv_out _ _ hm]
  funext j
  have := key (j.val + 1)
  rwa [cv_succ, cv_succ] at this

def tgt (c : F) : Fin ν → F := fun j => if j.val = 0 then c else 0

theorem incid_iff (hν : 1 ≤ ν) (p l : Fin ν → F) (c : F) :
    (Incid id p l ∧ cv (id : F → F) p 1 + cv id l 1 = c) ↔ resVec p l = tgt c := by
  constructor
  · rintro ⟨hI, hc⟩
    funext j
    simp only [resVec, res, tgt]
    by_cases hj : j.val = 0
    · rw [if_pos (by omega), if_pos hj, ← hc, add_comm]
    · rw [if_neg (by omega), if_neg hj]
      have := hI (j.val + 1) (by omega) (by omega)
      rw [incEq_iff] at this
      rw [this]; ring
  · intro h
    refine ⟨fun pos h2 hν' => ?_, ?_⟩
    · have := congrFun h ⟨pos - 1, by omega⟩
      simp only [resVec, res, tgt] at this
      rw [show pos - 1 + 1 = pos by omega, if_neg (by omega), if_neg (by omega)] at this
      rw [incEq_iff]; linear_combination this
    · have := congrFun h ⟨0, by omega⟩
      simp only [resVec, res, tgt] at this
      rw [if_pos trivial, if_pos trivial] at this
      rw [← this, add_comm]

end resVecSec

section JSec
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ν : ℕ}

noncomputable def lineOf (p : Fin ν → F) : (Fin ν → F) ≃ (Fin ν → F) :=
  Equiv.ofBijective (fun l => resVec p l)
    ⟨resVec_inj_L p, Finite.injective_iff_surjective.mp (resVec_inj_L p)⟩

noncomputable def ptOf (l : Fin ν → F) : (Fin ν → F) ≃ (Fin ν → F) :=
  Equiv.ofBijective (fun p => resVec p l)
    ⟨resVec_inj_P l, Finite.injective_iff_surjective.mp (resVec_inj_P l)⟩

/-- The neighbour of colour `c`. -/
noncomputable def J (c : F) : Vtx ν F → Vtx ν F
  | (PL.P, p) => (PL.L, (lineOf p).symm (tgt c))
  | (PL.L, l) => (PL.P, (ptOf l).symm (tgt c))

theorem resVec_J_P (c : F) (p : Fin ν → F) : resVec p (J c (PL.P, p)).2 = tgt c := by
  show (lineOf p) ((lineOf p).symm (tgt c)) = tgt c
  exact Equiv.apply_symm_apply _ _

theorem resVec_J_L (c : F) (l : Fin ν → F) : resVec (J c (PL.L, l)).2 l = tgt c := by
  show (ptOf l) ((ptOf l).symm (tgt c)) = tgt c
  exact Equiv.apply_symm_apply _ _

theorem adj_iff (v w : Vtx ν F) : (coordGraph (id : F → F) ν).Adj v w ↔
    (v.1 = PL.P ∧ w.1 = PL.L ∧ Incid id v.2 w.2) ∨
      (w.1 = PL.P ∧ v.1 = PL.L ∧ Incid id w.2 v.2) := by
  unfold coordGraph
  rw [SimpleGraph.fromRel_adj]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rintro rfl
    rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1] at h2 <;> exact PL.noConfusion h2

theorem adj_fst_ne {v w : Vtx ν F} (h : (coordGraph (id : F → F) ν).Adj v w) : w.1 ≠ v.1 := by
  rw [adj_iff] at h
  rcases h with ⟨h1, h2, _⟩ | ⟨h1, h2, _⟩ <;> rw [h1, h2] <;> decide

theorem colour_comm (v w : Vtx ν F) : colour (id : F → F) v w = colour id w v := by
  unfold colour; ring

theorem J_spec (hν : 1 ≤ ν) (c : F) (v : Vtx ν F) :
    (coordGraph (id : F → F) ν).Adj v (J c v) ∧ colour (id : F → F) v (J c v) = c := by
  rcases v with ⟨_ | _, x⟩
  · have h := (incid_iff hν x _ c).mpr (resVec_J_P c x)
    exact ⟨(adj_iff _ _).mpr (Or.inl ⟨rfl, rfl, h.1⟩), h.2⟩
  · have h := (incid_iff hν _ x c).mpr (resVec_J_L c x)
    refine ⟨(adj_iff _ _).mpr (Or.inr ⟨rfl, rfl, h.1⟩), ?_⟩
    rw [colour_comm]; exact h.2

theorem J_unique (hν : 1 ≤ ν) (c : F) (v w : Vtx ν F)
    (hadj : (coordGraph (id : F → F) ν).Adj v w) (hc : colour (id : F → F) v w = c) :
    w = J c v := by
  rcases v with ⟨_ | _, x⟩ <;> rcases w with ⟨_ | _, y⟩ <;> rw [adj_iff] at hadj
  · rcases hadj with ⟨_, h, _⟩ | ⟨_, h, _⟩ <;> exact PL.noConfusion h
  · rcases hadj with ⟨_, _, hI⟩ | ⟨_, h, _⟩
    · have h1 := (incid_iff hν x y c).mp ⟨hI, hc⟩
      have h2 := resVec_J_P c x
      have := resVec_inj_L x (h1.trans h2.symm)
      exact Prod.ext rfl this
    · exact PL.noConfusion h
  · rcases hadj with ⟨h, _, _⟩ | ⟨_, _, hI⟩
    · exact PL.noConfusion h
    · rw [colour_comm] at hc
      have h1 := (incid_iff hν y x c).mp ⟨hI, hc⟩
      have h2 := resVec_J_L c x
      have := resVec_inj_P x (h1.trans h2.symm)
      exact Prod.ext rfl this
  · rcases hadj with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> exact PL.noConfusion h

theorem J_invol (hν : 1 ≤ ν) (c : F) (v : Vtx ν F) : J c (J c v) = v := by
  have h := J_spec hν c v
  exact (J_unique hν c (J c v) v h.1.symm (by rw [colour_comm]; exact h.2)).symm

theorem J_fst_P (c : F) (x : Fin ν → F) : (J c (PL.P, x)).1 = PL.L := rfl
theorem J_fst_L (c : F) (x : Fin ν → F) : (J c (PL.L, x)).1 = PL.P := rfl

/-- The paired-colour permutation. -/
noncomputable def uperm (hν : 1 ≤ ν) (α β : F) : Equiv.Perm (Vtx ν F) where
  toFun v := J (if v.1 = PL.P then α else β) v
  invFun v := J (if v.1 = PL.P then β else α) v
  left_inv v := by
    rcases v with ⟨_ | _, x⟩
    · show J (if (J (if PL.P = PL.P then α else β) (PL.P, x)).1 = PL.P then β else α)
        (J (if PL.P = PL.P then α else β) (PL.P, x)) = (PL.P, x)
      rw [if_pos rfl, J_fst_P, if_neg (show ¬ (PL.L = PL.P) by decide)]
      exact J_invol hν α _
    · show J (if (J (if PL.L = PL.P then α else β) (PL.L, x)).1 = PL.P then β else α)
        (J (if PL.L = PL.P then α else β) (PL.L, x)) = (PL.L, x)
      rw [if_neg (show ¬ (PL.L = PL.P) by decide), J_fst_L, if_pos rfl]
      exact J_invol hν β _
  right_inv v := by
    rcases v with ⟨_ | _, x⟩
    · show J (if (J (if PL.P = PL.P then β else α) (PL.P, x)).1 = PL.P then α else β)
        (J (if PL.P = PL.P then β else α) (PL.P, x)) = (PL.P, x)
      rw [if_pos rfl, J_fst_P, if_neg (show ¬ (PL.L = PL.P) by decide)]
      exact J_invol hν β _
    · show J (if (J (if PL.L = PL.P then β else α) (PL.L, x)).1 = PL.P then α else β)
        (J (if PL.L = PL.P then β else α) (PL.L, x)) = (PL.L, x)
      rw [if_neg (show ¬ (PL.L = PL.P) by decide), J_fst_L, if_pos rfl]
      exact J_invol hν α _

theorem uperm_apply (hν : 1 ≤ ν) (α β : F) (v : Vtx ν F) :
    uperm hν α β v = J (if v.1 = PL.P then α else β) v := rfl

theorem uperm_inv_apply (hν : 1 ≤ ν) (α β : F) (v : Vtx ν F) :
    (uperm hν α β)⁻¹ v = J (if v.1 = PL.P then β else α) v := rfl

end JSec

section MatSec
variable {V : Type*} [Fintype V] [DecidableEq V]

def pm (σ : Equiv.Perm V) : Matrix V V ℝ := fun w v => if w = σ v then 1 else 0

theorem pm_mul (σ τ : Equiv.Perm V) : pm σ * pm τ = pm (σ * τ) := by
  ext w v
  simp only [pm, Matrix.mul_apply, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (τ v)]
  · simp only [if_true, mul_one]
    rfl
  · intro b _ hb; simp [hb]
  · simp

theorem pm_one : pm (1 : Equiv.Perm V) = 1 := by
  ext w v
  simp only [pm, Matrix.one_apply, Equiv.Perm.one_apply]
  rfl

theorem pm_inv (σ : Equiv.Perm V) : (pm σ)⁻¹ = pm σ⁻¹ :=
  Matrix.inv_eq_right_inv (by rw [pm_mul, mul_inv_cancel, pm_one])

def pmHom : Equiv.Perm V →* Matrix V V ℝ where
  toFun := pm
  map_one' := pm_one
  map_mul' σ τ := (pm_mul σ τ).symm

theorem trace_pm (σ : Equiv.Perm V) :
    (pm σ).trace = ((Finset.univ.filter (fun v => σ v = v)).card : ℝ) := by
  simp only [Matrix.trace, Matrix.diag, pm]
  rw [Finset.sum_boole]
  congr 2
  ext v
  simp [eq_comm]

theorem wordEval_pm {ι : Type*} [DecidableEq ι] (u : ι → Equiv.Perm V) (w : FreeGroup ι) :
    wordEval (fun i => pm (u i)) w =
      pm ((w.toWord.map fun a => if a.2 then u a.1 else (u a.1)⁻¹).prod) := by
  unfold wordEval
  have : (fun a : ι × Bool => if a.2 then pm (u a.1) else (pm (u a.1))⁻¹) =
      (pmHom : Equiv.Perm V →* Matrix V V ℝ) ∘ (fun a => if a.2 then u a.1 else (u a.1)⁻¹) := by
    funext a
    rcases a with ⟨i, _ | _⟩ <;> simp [pmHom, pm_inv]
  rw [this, ← List.map_map, ← map_list_prod]
  rfl

end MatSec

theorem path_closed {V : Type*} {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : p.IsPath)
    (huv : u = v) : p.length = 0 := by
  subst huv
  exact SimpleGraph.Walk.length_eq_zero_iff.mpr (SimpleGraph.Walk.isPath_iff_nil.mp hp)

section WalkSec
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ν h : ℕ}
variable (hν : 1 ≤ ν) (α β : Fin h → F)

/-- The permutation of a letter `(i, ε)`. -/
noncomputable def sl (a : Fin h × Bool) : Equiv.Perm (Vtx ν F) :=
  if a.2 then uperm hν (α a.1) (β a.1) else (uperm hν (α a.1) (β a.1))⁻¹

/-- The colour of the edge used by the letter `a` at the vertex `v`. -/
def col (a : Fin h × Bool) (v : Vtx ν F) : F :=
  if a.2 then (if v.1 = PL.P then α a.1 else β a.1) else (if v.1 = PL.P then β a.1 else α a.1)

theorem sl_eq (a : Fin h × Bool) (v : Vtx ν F) : sl hν α β a v = J (col α β a v) v := by
  rcases a with ⟨i, _ | _⟩
  · show (uperm hν (α i) (β i))⁻¹ v = J (if v.1 = PL.P then β i else α i) v
    rfl
  · show uperm hν (α i) (β i) v = J (if v.1 = PL.P then α i else β i) v
    rfl

theorem sl_adj (a : Fin h × Bool) (v : Vtx ν F) :
    (coordGraph (id : F → F) ν).Adj v (sl hν α β a v) := by
  rw [sl_eq]; exact (J_spec hν _ v).1

theorem col_inj (hα : Function.Injective α) (hβ : Function.Injective β)
    (hαβ : ∀ i j, α i ≠ β j) (a b : Fin h × Bool) (v : Vtx ν F)
    (hc : col α β a v = col α β b v) : a = b := by
  rcases a with ⟨i, _ | _⟩ <;> rcases b with ⟨j, _ | _⟩ <;> rcases v with ⟨_ | _, x⟩ <;>
    simp [col] at hc
  all_goals first
    | exact Prod.ext (hα hc) rfl
    | exact Prod.ext (hβ hc) rfl
    | exact absurd hc (hαβ _ _)
    | exact absurd hc.symm (hαβ _ _)

theorem col_flip (a : Fin h × Bool) (v y : Vtx ν F) (hy : y.1 ≠ v.1) :
    col α β (a.1, !a.2) y = col α β a v := by
  rcases a with ⟨i, _ | _⟩ <;> rcases v with ⟨_ | _, x⟩ <;> rcases y with ⟨_ | _, z⟩ <;>
    simp_all [col]

theorem nonbacktrack (hα : Function.Injective α) (hβ : Function.Injective β)
    (hαβ : ∀ i j, α i ≠ β j) (a b : Fin h × Bool) (x : Vtx ν F)
    (hx : sl hν α β a (sl hν α β b x) = x) : a = (b.1, !b.2) := by
  have h1 := J_spec hν (col α β b x) x
  rw [← sl_eq hν α β b x] at h1
  have h2 := J_spec hν (col α β a (sl hν α β b x)) (sl hν α β b x)
  rw [← sl_eq hν α β a (sl hν α β b x), hx] at h2
  have hcls : (sl hν α β b x).1 ≠ x.1 := adj_fst_ne h1.1
  apply col_inj α β hα hβ hαβ a (b.1, !b.2) (sl hν α β b x)
  rw [col_flip α β b x _ hcls, ← h2.2, colour_comm, h1.2]

/-- Endpoint of the walk driven by a word (letters applied right to left). -/
noncomputable def ep (x : Vtx ν F) : List (Fin h × Bool) → Vtx ν F
  | [] => x
  | a :: l => sl hν α β a (ep x l)

/-- The walk driven by a word. -/
noncomputable def walk (x : Vtx ν F) :
    (l : List (Fin h × Bool)) → (coordGraph (id : F → F) ν).Walk x (ep hν α β x l)
  | [] => SimpleGraph.Walk.nil
  | a :: l => (walk x l).concat (sl_adj hν α β a (ep hν α β x l))

theorem walk_length (x : Vtx ν F) (l : List (Fin h × Bool)) :
    (walk hν α β x l).length = l.length := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    show ((walk hν α β x l).concat (sl_adj hν α β a (ep hν α β x l))).length = _
    rw [SimpleGraph.Walk.length_concat, ih, List.length_cons]

theorem ep_eq (x : Vtx ν F) (l : List (Fin h × Bool)) :
    ep hν α β x l = (l.map (sl hν α β)).prod x := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, Equiv.Perm.mul_apply, ← ih]
    rfl

theorem walk_isPath (hα : Function.Injective α) (hβ : Function.Injective β)
    (hαβ : ∀ i j, α i ≠ β j) (L : ℕ)
    (hgirth : (L : ℕ∞) < (coordGraph (id : F → F) ν).egirth) :
    ∀ (l : List (Fin h × Bool)), FreeGroup.IsReduced l → l.length ≤ L →
      ∀ x, (walk hν α β x l).IsPath := by
  intro l
  induction l with
  | nil => intro _ _ x; exact SimpleGraph.Walk.IsPath.nil
  | cons a l ih =>
    intro hred hlen x
    have hred' : FreeGroup.IsReduced l := by
      cases l with
      | nil => exact FreeGroup.IsReduced.nil
      | cons b l' => exact (FreeGroup.isReduced_cons_cons.mp hred).2
    have hlen' : l.length ≤ L := by simp at hlen; omega
    have hp := ih hred' hlen' x
    show ((walk hν α β x l).concat (sl_adj hν α β a (ep hν α β x l))).IsPath
    rw [SimpleGraph.Walk.concat_isPath_iff]
    refine ⟨hp, fun hz' => ?_⟩
    by_cases he : s(ep hν α β x l, sl hν α β a (ep hν α β x l)) ∈ (walk hν α β x l).edges
    · cases l with
      | nil =>
        rw [show (walk hν α β x []).edges = [] from rfl] at he
        exact absurd he (List.not_mem_nil)
      | cons b l' =>
        have hp' : ((walk hν α β x l').concat (sl_adj hν α β b (ep hν α β x l'))).IsPath := hp
        rw [SimpleGraph.Walk.concat_isPath_iff] at hp'
        have he' : s(ep hν α β x (b :: l'), sl hν α β a (ep hν α β x (b :: l'))) ∈
            ((walk hν α β x l').concat (sl_adj hν α β b (ep hν α β x l'))).edges := he
        rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append,
          List.mem_singleton] at he'
        rcases he' with he' | he'
        · exact hp'.2 ((walk hν α β x l').fst_mem_support_of_mem_edges he')
        · have hy : sl hν α β a (sl hν α β b (ep hν α β x l')) = ep hν α β x l' := by
            rw [Sym2.eq_iff] at he'
            rcases he' with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact absurd h1.symm (sl_adj hν α β b (ep hν α β x l')).ne
            · exact h2
          have hab := nonbacktrack hν α β hα hβ hαβ a b _ hy
          have := (FreeGroup.isReduced_cons_cons.mp hred).1
          rw [hab] at this
          simp at this
    · have hq : ((walk hν α β x l).dropUntil _ hz').IsPath := hp.dropUntil hz'
      have hcyc : (SimpleGraph.Walk.cons (sl_adj hν α β a (ep hν α β x l))
          ((walk hν α β x l).dropUntil _ hz')).IsCycle := by
        rw [SimpleGraph.Walk.cons_isCycle_iff]
        exact ⟨hq, fun hmem => he ((walk hν α β x l).edges_dropUntil_subset_edges hz' hmem)⟩
      have hle := SimpleGraph.egirth_le_length hcyc
      have hlen2 : (SimpleGraph.Walk.cons (sl_adj hν α β a (ep hν α β x l))
          ((walk hν α β x l).dropUntil _ hz')).length ≤ L := by
        rw [SimpleGraph.Walk.length_cons]
        have := (walk hν α β x l).length_dropUntil_le_length hz'
        rw [walk_length] at this
        simp at hlen; omega
      have : (coordGraph (id : F → F) ν).egirth ≤ L := le_trans hle (by exact_mod_cast hlen2)
      exact absurd hgirth (not_lt.mpr this)

theorem no_fixed (hα : Function.Injective α) (hβ : Function.Injective β)
    (hαβ : ∀ i j, α i ≠ β j) (L : ℕ)
    (hgirth : (L : ℕ∞) < (coordGraph (id : F → F) ν).egirth)
    (w : FreeGroup (Fin h)) (hw : w.norm ≤ L) (hw1 : w ≠ 1) (v : Vtx ν F) :
    (w.toWord.map (sl hν α β)).prod v ≠ v := by
  intro hfix
  have hp := walk_isPath hν α β hα hβ hαβ L hgirth w.toWord FreeGroup.isReduced_toWord hw v
  rw [← ep_eq] at hfix
  have hlen := path_closed _ hp hfix.symm
  rw [walk_length] at hlen
  exact hw1 (FreeGroup.toWord_eq_nil_iff.mp (List.length_eq_zero_iff.mp hlen))

end WalkSec

theorem pairPerm_eq {F : Type*} [Field F] [Fintype F] [DecidableEq F] {ν : ℕ} (hν : 1 ≤ ν)
    (a b : F) : pairPerm (id : F → F) ν a b = pm (uperm hν a b) := by
  ext w v
  simp only [pairPerm, pm]
  have key : ((coordGraph (id : F → F) ν).Adj v w ∧
      colour id v w = id (if v.1 = PL.P then a else b)) ↔
        w = uperm hν a b v := by
    constructor
    · rintro ⟨h1, h2⟩; exact J_unique hν _ v w h1 h2
    · rintro rfl; exact J_spec hν _ v
  by_cases hw : w = uperm hν a b v
  · rw [if_pos (key.mpr hw), if_pos hw]
  · rw [if_neg (fun h => hw (key.mp h)), if_neg hw]

end P2M_59a88414

open P2M_59a88414 in
theorem solution {F : Type*} [Field F] [Fintype F] [DecidableEq F] (h ν L : ℕ)
    (hQ : Fintype.card F = 2 * h) (ord : Fin (2 * h) ≃ F) (hν : 2 ≤ ν)
    (hgirth : (L : ℕ∞) < (coordGraph (id : F → F) ν).egirth)
    (w : FreeGroup (Fin h)) (hw : w.norm ≤ L) :
    ntr (wordEval (fun i : Fin h =>
        pairPerm (id : F → F) ν (ord ⟨2 * i.val, by omega⟩) (ord ⟨2 * i.val + 1, by omega⟩)) w) =
      if w = 1 then 1 else 0 := by
  have hν1 : 1 ≤ ν := by omega
  have hP : (fun i : Fin h =>
        pairPerm (id : F → F) ν (ord ⟨2 * i.val, by omega⟩) (ord ⟨2 * i.val + 1, by omega⟩)) =
      fun i : Fin h => pm (uperm hν1 (ord ⟨2 * i.val, by omega⟩) (ord ⟨2 * i.val + 1, by omega⟩)) := by
    funext i
    exact pairPerm_eq hν1 _ _
  rw [hP, wordEval_pm]
  set α : Fin h → F := fun i => ord ⟨2 * i.val, by omega⟩ with hα
  set β : Fin h → F := fun i => ord ⟨2 * i.val + 1, by omega⟩ with hβ
  show ntr (pm ((w.toWord.map (sl hν1 α β)).prod)) = _
  have hαi : Function.Injective α := by
    intro i j hij
    have := ord.injective hij
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have hβi : Function.Injective β := by
    intro i j hij
    have := ord.injective hij
    simp only [Fin.mk.injEq] at this
    exact Fin.ext (by omega)
  have hαβ : ∀ i j, α i ≠ β j := by
    intro i j hij
    have := ord.injective hij
    simp only [Fin.mk.injEq] at this
    omega
  have hV : (Fintype.card (Vtx ν F) : ℝ) ≠ 0 := by
    have : 0 < Fintype.card (Vtx ν F) := Fintype.card_pos_iff.mpr ⟨(PL.P, fun _ => 0)⟩
    exact_mod_cast this.ne'
  unfold ntr
  rw [trace_pm]
  split_ifs with hw1
  · subst hw1
    rw [FreeGroup.toWord_one, List.map_nil, List.prod_nil]
    have hU : (Finset.univ.filter (fun v : Vtx ν F => (1 : Equiv.Perm (Vtx ν F)) v = v))
        = Finset.univ := by
      ext v; simp
    rw [hU, Finset.card_univ]
    field_simp
  · have hempty : Finset.univ.filter
        (fun v => (w.toWord.map (sl hν1 α β)).prod v = v) = ∅ := by
      apply Finset.filter_false_of_mem
      intro v _
      exact no_fixed hν1 α β hαi hβi hαβ L hgirth w hw hw1 v
    rw [hempty]
    simp
