-- Prove2me | solution 1 for AHU.UnionFind.theorem_4_5
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-14T16:02:37.210123+00:00
-- url     : https://prove2.me/submissions/5dead436-b669-4f72-bc28-d96c09c8ed31

import Mathlib
import Definitions.hex_95.hex_e3.Def_AHU_UnionFind_Algorithm43
import Definitions.hex_93.hex_e7.Def_AHU_UnionFind_Forest
import Definitions.hex_5f.hex_fb.Def_AHU_UnionFind_TreeT
import Definitions.hex_09.hex_d5.Def_AHU_UnionFind_PartialFind
import Definitions.hex_33.hex_d4.Def_AHU_UnionFind_DFunction
import Theorems.hex_49.hex_da.Thm_AHU_UnionFind_lemma_4_4
import Theorems.hex_a0.hex_09.Thm_AHU_UnionFind_lemma_4_5

open AHU.UnionFind

namespace SolTheorem45

/-! ### Section 1: Basic `anc`, `pf`, `pfFold`, `PFSeq` utilities -/

lemma anc_add {V : Type*} (f : V → Option V) (v : V) (a b : ℕ) :
    anc f v (a + b) = (anc f v a).bind (fun u => anc f u b) := by
  induction b with
  | zero =>
    simp only [Nat.add_zero, anc]
    cases anc f v a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    simp only [anc, ih]
    cases anc f v a <;> rfl

lemma anc_none_of_none {V : Type*} {f : V → Option V} {v : V} {a : ℕ}
    (h : anc f v a = none) (b : ℕ) : anc f v (a + b) = none := by
  rw [anc_add, h]; rfl

lemma isDesc_trans {V : Type*} {f : V → Option V} {u v w : V}
    (h1 : IsDesc f u v) (h2 : IsDesc f v w) : IsDesc f u w := by
  rcases h1 with ⟨d1, h1⟩
  rcases h2 with ⟨d2, h2⟩
  exact ⟨d1 + d2, by rw [anc_add, h1]; exact h2⟩

lemma isProperDesc_of_desc_proper {V : Type*} {f : V → Option V} {u v w : V}
    (h1 : IsDesc f u v) (h2 : IsProperDesc f v w) : IsProperDesc f u w := by
  rcases h1 with ⟨d1, h1⟩
  rcases h2 with ⟨d2, hd2, h2⟩
  exact ⟨d1 + d2, by omega, by rw [anc_add, h1]; exact h2⟩

lemma isProperDesc_of_proper_desc {V : Type*} {f : V → Option V} {u v w : V}
    (h1 : IsProperDesc f u v) (h2 : IsDesc f v w) : IsProperDesc f u w := by
  rcases h1 with ⟨d1, hd1, h1⟩
  rcases h2 with ⟨d2, h2⟩
  exact ⟨d1 + d2, by omega, by rw [anc_add, h1]; exact h2⟩

lemma not_isProperDesc_self_of_forest {V : Type*} {f : V → Option V}
    (hforest : ∀ v : V, ∃ r : V, f r = none ∧ IsDesc f v r) (x : V) :
    ¬ IsProperDesc f x x := by
  rintro ⟨d, hd, hxd⟩
  have hmul : ∀ q : ℕ, anc f x (q * d) = some x := by
    intro q; induction q with
    | zero => simp [anc]
    | succ q ih => rw [Nat.succ_mul, anc_add, ih]; exact hxd
  rcases hforest x with ⟨r, hfr, e, he⟩
  have h1 : anc f x (e + 1) = none := by rw [anc, he]; exact hfr
  have h2 := anc_none_of_none h1 ((e + 1) * d - (e + 1))
  have hle : e + 1 ≤ (e + 1) * d := Nat.le_mul_of_pos_right (e + 1) hd
  have hsum : e + 1 + ((e + 1) * d - (e + 1)) = (e + 1) * d := Nat.add_sub_of_le hle
  rw [hsum, hmul (e + 1)] at h2; simp at h2

lemma pf_step_isProperDesc {V : Type*} {f : V → Option V} {v x y : V} {L : ℕ}
    (h : pf f v L x = some y) : IsProperDesc f x y := by
  simp only [pf] at h
  split_ifs at h with hcond
  · rcases hcond with ⟨j, hj, hxj⟩
    refine ⟨L - j, by omega, ?_⟩
    have hadd := anc_add f v j (L - j)
    have hsum : j + (L - j) = L := by omega
    rw [hsum, hxj] at hadd
    simpa [h] using hadd.symm
  · exact ⟨1, by omega, h⟩

lemma isDesc_of_pf {V : Type*} {f : V → Option V} {v x y : V} {L : ℕ}
    (h : IsDesc (pf f v L) x y) : IsDesc f x y := by
  rcases h with ⟨d, hd⟩
  induction d generalizing x with
  | zero =>
    simp only [anc, Option.some.injEq] at hd; subst hd; exact ⟨0, rfl⟩
  | succ d ih =>
    have h1 : anc (pf f v L) x (1 + d) = some y := by rwa [Nat.add_comm]
    rw [anc_add] at h1
    cases hfx : pf f v L x with
    | none => simp [anc, hfx] at h1
    | some z =>
      simp [anc, hfx] at h1
      have hstep := pf_step_isProperDesc hfx
      exact isDesc_trans ⟨hstep.choose, hstep.choose_spec.2⟩ (ih h1)

lemma pf_root_none {V : Type*} {f : V → Option V} {v r : V} {L : ℕ}
    (hfr : f r = none) (hL : (anc f v L).isSome) : pf f v L r = none := by
  simp only [pf]
  split_ifs with hcond
  · exfalso
    rcases hcond with ⟨j, hj, hjr⟩
    have h1 : anc f v (j + 1) = none := by rw [anc, hjr]; exact hfr
    have h2 := anc_none_of_none h1 (L - (j + 1))
    have hsum : j + 1 + (L - (j + 1)) = L := by omega
    rw [hsum] at h2; rw [h2] at hL; simp at hL
  · exact hfr

lemma isDesc_pf_root {V : Type*} {f : V → Option V} {v r : V} {L : ℕ}
    (hfr : f r = none) (hL : (anc f v L).isSome) :
    ∀ x : V, IsDesc f x r → IsDesc (pf f v L) x r := by
  intro x ⟨d, hd⟩
  induction d using Nat.strong_induction_on generalizing x with
  | h d ih =>
    cases d with
    | zero => simp only [anc, Option.some.injEq] at hd; subst hd; exact ⟨0, rfl⟩
    | succ d =>
      cases hfx : pf f v L x with
      | none =>
        exfalso
        simp only [pf] at hfx
        split_ifs at hfx with hcond
        · rw [hfx] at hL; simp at hL
        · have h1 : anc f x 1 = none := hfx
          have h2 := anc_none_of_none h1 d
          have : 1 + d = d + 1 := Nat.add_comm 1 d
          rw [this, hd] at h2; simp at h2
      | some z =>
        obtain ⟨e, hepos, he⟩ := pf_step_isProperDesc hfx
        have hle : e ≤ d + 1 := by
          by_contra hgt
          have h1 : anc f x (d + 1 + 1) = none := by rw [anc, hd]; exact hfr
          have h2 := anc_none_of_none h1 (e - (d + 2))
          have hsum : d + 1 + 1 + (e - (d + 2)) = e := by omega
          rw [hsum, he] at h2; simp at h2
        have hz : anc f z (d + 1 - e) = some r := by
          have hadd := anc_add f x e (d + 1 - e)
          have hsum : e + (d + 1 - e) = d + 1 := by omega
          rw [hsum, hd, he] at hadd
          simpa using hadd.symm
        exact isDesc_trans ⟨1, hfx⟩ (ih (d + 1 - e) (by omega) z hz)

lemma isProperDesc_of_pf {V : Type*} {f : V → Option V} {v x y : V} {L : ℕ}
    (h : IsProperDesc (pf f v L) x y) : IsProperDesc f x y := by
  rcases h with ⟨d, hd, hanc⟩
  cases d with
  | zero => omega
  | succ d =>
    have h1 : anc (pf f v L) x (1 + d) = some y := by rwa [Nat.add_comm]
    rw [anc_add] at h1
    cases hfx : pf f v L x with
    | none => simp [anc, hfx] at h1
    | some z =>
      simp [anc, hfx] at h1
      exact isProperDesc_of_proper_desc (pf_step_isProperDesc hfx) (isDesc_of_pf ⟨d, h1⟩)

noncomputable def pfFold {V : Type*} (c : ℕ) : List V → (V → Option V) → (V → Option V)
  | [], f => f
  | v :: rest, f => pfFold c rest (pf f v c)

lemma pfFold_append {V : Type*} (c : ℕ) (l₁ l₂ : List V) (f : V → Option V) :
    pfFold c (l₁ ++ l₂) f = pfFold c l₂ (pfFold c l₁ f) := by
  induction l₁ generalizing f with
  | nil => rfl
  | cons v rest ih => exact ih (pf f v c)

lemma pfSeq_append {V : Type*} (c : ℕ) (l₁ l₂ : List V) (f : V → Option V) :
    PFSeq c (l₁ ++ l₂) f ↔ PFSeq c l₁ f ∧ PFSeq c l₂ (pfFold c l₁ f) := by
  induction l₁ generalizing f with
  | nil => simp [PFSeq, pfFold]
  | cons v rest ih => simp only [List.cons_append, PFSeq, pfFold, ih, and_assoc]

lemma pfFold_isDesc {V : Type*} {c : ℕ} {l : List V} {f : V → Option V} {x y : V}
    (h : IsDesc (pfFold c l f) x y) : IsDesc f x y := by
  induction l generalizing f with
  | nil => exact h
  | cons v rest ih => exact isDesc_of_pf (ih h)

/-! ### Section 2: `T(k)` as `Replacement k 1 2` (`lemma_4_5` → `PFSeq C ord tFather`) -/

abbrev cherryTree : AHU.UnionFind.RootedTree where
  V := Fin 3
  father := fun x => if x = 2 then none else some 2
  root := 2
  finite := inferInstance
  father_root := rfl
  reach_root := by
    intro v
    fin_cases v
    · exact ⟨1, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩

lemma cherryTree_isLeaf (x : Fin 3) : IsLeaf cherryTree.father x ↔ x = 0 ∨ x = 1 := by
  fin_cases x
  · constructor
    · intro _; left; rfl
    · intro _ w; fin_cases w <;> decide
  · constructor
    · intro _; right; rfl
    · intro _ w; fin_cases w <;> decide
  · constructor
    · intro h; exfalso; exact h 0 rfl
    · intro h; rcases h with h | h <;> cases h

abbrev repCherry (k : ℕ) : Replacement k 1 2 where
  R := fun _ => cherryTree
  leaves := by
    classical
    intro _
    have hcard : Nat.card {v : Fin 3 // IsLeaf cherryTree.father v} = 2 := by
      rw [Nat.card_eq_fintype_card]
      let e : Fin 2 ≃ {v : Fin 3 // IsLeaf cherryTree.father v} :=
        { toFun := fun i => if i = 0 then ⟨0, (cherryTree_isLeaf 0).mpr (Or.inl rfl)⟩
            else ⟨1, (cherryTree_isLeaf 1).mpr (Or.inr rfl)⟩
          invFun := fun v => if v.1 = 0 then 0 else 1
          left_inv := fun i => by fin_cases i <;> rfl
          right_inv := fun ⟨v, hv⟩ => by
            have hv' := (cherryTree_isLeaf v).mp hv
            rcases hv' with rfl | rfl <;> rfl }
      rw [← Fintype.card_congr e, Fintype.card_fin]
    exact hcard
  height_pos := fun _ => ⟨0, rfl⟩

lemma tValid_length_le {k : ℕ} {l : List ℕ} (h : TValid k l) : l.length ≤ k := by
  cases l with
  | nil => exact Nat.zero_le k
  | cons _ _ => exact Nat.succ_le_of_lt h.1

def cherryToTVertex {k : ℕ} (hk : 1 ≤ k) : RVert (repCherry k) → TVertex k
  | .inl x => x.1
  | .inr ⟨u, y⟩ =>
    if hy : y = 2 then u.1
    else if y = 0 then
      ⟨0 :: u.1.1, by
        have hu := u.2; have hlen := tValid_length_le u.1.2
        simp only [tHeight] at hu
        exact ⟨by omega, by simp only [hu]; decide, u.1.2⟩⟩
    else
      ⟨1 :: u.1.1, by
        have hu := u.2; have hlen := tValid_length_le u.1.2
        simp only [tHeight] at hu
        exact ⟨by omega, by simp only [hu]; decide, u.1.2⟩⟩

lemma cherryToTVertex_injective {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (cherryToTVertex hk) := by
  intro a b hab
  cases a with
  | inl xa =>
    have hgt : 1 < tHeight xa.1 := by rcases xa.2 with h1 | h2 <;> omega
    cases b with
    | inl xb =>
      dsimp only [cherryToTVertex] at hab
      exact congrArg Sum.inl (Subtype.ext hab)
    | inr pb =>
      rcases pb with ⟨ub, yb⟩
      exfalso
      dsimp only [cherryToTVertex] at hab
      fin_cases yb
      · simp at hab
        have h1 := congrArg tHeight hab
        have hu := ub.2; have hlen := tValid_length_le ub.1.2
        simp only [tHeight, List.length_cons] at h1 hu hgt; omega
      · simp at hab
        have h1 := congrArg tHeight hab
        have hu := ub.2; have hlen := tValid_length_le ub.1.2
        simp only [tHeight, List.length_cons] at h1 hu hgt; omega
      · simp at hab
        rw [hab, ub.2] at hgt; omega
  | inr pa =>
    rcases pa with ⟨ua, ya⟩
    cases b with
    | inl xb =>
      have hgt : 1 < tHeight xb.1 := by rcases xb.2 with h1 | h2 <;> omega
      exfalso
      dsimp only [cherryToTVertex] at hab
      fin_cases ya
      · simp at hab
        have h1 := congrArg tHeight hab
        have hu := ua.2; have hlen := tValid_length_le ua.1.2
        simp only [tHeight, List.length_cons] at h1 hu hgt; omega
      · simp at hab
        have h1 := congrArg tHeight hab
        have hu := ua.2; have hlen := tValid_length_le ua.1.2
        simp only [tHeight, List.length_cons] at h1 hu hgt; omega
      · simp at hab
        rw [← hab, ua.2] at hgt; omega
    | inr pb =>
      rcases pb with ⟨ub, yb⟩
      dsimp only [cherryToTVertex] at hab
      fin_cases ya <;> fin_cases yb <;> simp at hab
      · have hval := congrArg Subtype.val hab
        simp only [List.cons.injEq, true_and] at hval
        have hu : ua = ub := Subtype.ext (Subtype.ext hval)
        subst hu; rfl
      · have hval := congrArg Subtype.val hab
        simp at hval
      · have h1 := congrArg tHeight hab
        have hua := ua.2; have hub := ub.2; have hl := tValid_length_le ua.1.2
        simp only [tHeight, List.length_cons] at h1 hua hub; omega
      · have hval := congrArg Subtype.val hab
        simp at hval
      · have hval := congrArg Subtype.val hab
        simp only [List.cons.injEq, true_and] at hval
        have hu : ua = ub := Subtype.ext (Subtype.ext hval)
        subst hu; rfl
      · have h1 := congrArg tHeight hab
        have hua := ua.2; have hub := ub.2; have hl := tValid_length_le ua.1.2
        simp only [tHeight, List.length_cons] at h1 hua hub; omega
      · have h1 := congrArg tHeight hab
        have hua := ua.2; have hub := ub.2; have hl := tValid_length_le ub.1.2
        simp only [tHeight, List.length_cons] at h1 hua hub; omega
      · have h1 := congrArg tHeight hab
        have hua := ua.2; have hub := ub.2; have hl := tValid_length_le ub.1.2
        simp only [tHeight, List.length_cons] at h1 hua hub; omega
      · have hu : ua = ub := Subtype.ext hab
        subst hu; rfl

lemma cherryToTVertex_father {k : ℕ} (hk : 1 ≤ k) (v : RVert (repCherry k)) :
    tFather (cherryToTVertex hk v) = (replFather (repCherry k) v).map (cherryToTVertex hk) := by
  cases v with
  | inl x =>
    rcases x with ⟨⟨lx, hlx⟩, hx⟩
    cases lx <;> rfl
  | inr p =>
    rcases p with ⟨⟨⟨lu, hlu⟩, hu⟩, y⟩
    fin_cases y
    · rfl
    · rfl
    · cases lu <;> rfl

lemma cherryToTVertex_leaf_iff {k : ℕ} (hk : 1 ≤ k) (v : RVert (repCherry k)) :
    IsLeaf (replFather (repCherry k)) v ↔ IsTLeaf (cherryToTVertex hk v) := by
  cases v with
  | inl x =>
    have hgt : 1 < tHeight x.1 := by rcases x.2 with h1 | h2 <;> omega
    have hnot_tleaf : ¬ IsTLeaf (cherryToTVertex hk (.inl x)) := by
      simp only [IsTLeaf, cherryToTVertex, tHeight] at hgt ⊢; omega
    simp only [hnot_tleaf, iff_false]
    intro hleaf
    have hlen : x.1.1.length < k := by simp only [tHeight] at hgt; omega
    let cvert : TVertex k := ⟨0 :: x.1.1, ⟨hlen, Nat.two_pow_pos _, x.1.2⟩⟩
    by_cases h1 : tHeight cvert = 1
    · exact hleaf (.inr ⟨⟨cvert, h1⟩, 2⟩) (by simp [replFather, repCherry, cherryTree, upFather, cvert]; rfl)
    · have hkept : Kept 1 cvert := Or.inl (by simp only [tHeight, cvert, List.length_cons] at h1 hgt ⊢; omega)
      exact hleaf (.inl ⟨cvert, hkept⟩) (by simp [replFather, upFather, cvert]; rfl)
  | inr p =>
    rcases p with ⟨u, y⟩
    have hu := u.2; have hl := tValid_length_le u.1.2
    simp only [tHeight] at hu
    have h012 : y = 0 ∨ y = 1 ∨ y = 2 := by fin_cases y <;> simp
    rcases h012 with rfl | rfl | rfl
    · have hrhs : IsTLeaf (cherryToTVertex hk (.inr ⟨u, 0⟩)) := by
        dsimp only [cherryToTVertex, IsTLeaf]; simp; omega
      have hlhs : IsLeaf (replFather (repCherry k)) (.inr ⟨u, 0⟩) := by
        intro w hw
        cases w with
        | inl x =>
          dsimp only [replFather] at hw
          cases h : upFather x.1 (x.2.imp le_of_lt id) <;> rw [h] at hw <;> dsimp only [Option.map, RVert] at hw <;> cases hw
        | inr q =>
          rcases q with ⟨uq, yq⟩
          dsimp only [replFather, repCherry, cherryTree] at hw
          fin_cases yq
          · simp at hw; dsimp only [RVert] at hw; cases hw
          · simp at hw; dsimp only [RVert] at hw; cases hw
          · simp at hw
            cases h : upFather uq.1 (Or.inl uq.2.ge) <;> rw [h] at hw <;> dsimp only [Option.map, RVert] at hw <;> cases hw
      exact ⟨fun _ => hrhs, fun _ => hlhs⟩
    · have hrhs : IsTLeaf (cherryToTVertex hk (.inr ⟨u, 1⟩)) := by
        dsimp only [cherryToTVertex, IsTLeaf]; simp; omega
      have hlhs : IsLeaf (replFather (repCherry k)) (.inr ⟨u, 1⟩) := by
        intro w hw
        cases w with
        | inl x =>
          dsimp only [replFather] at hw
          cases h : upFather x.1 (x.2.imp le_of_lt id) <;> rw [h] at hw <;> dsimp only [Option.map, RVert] at hw <;> cases hw
        | inr q =>
          rcases q with ⟨uq, yq⟩
          dsimp only [replFather, repCherry, cherryTree] at hw
          fin_cases yq
          · simp at hw; dsimp only [RVert] at hw; cases hw
          · simp at hw; dsimp only [RVert] at hw; cases hw
          · simp at hw
            cases h : upFather uq.1 (Or.inl uq.2.ge) <;> rw [h] at hw <;> dsimp only [Option.map, RVert] at hw <;> cases hw
      exact ⟨fun _ => hrhs, fun _ => hlhs⟩
    · have hrhs : ¬ IsTLeaf (cherryToTVertex hk (.inr ⟨u, 2⟩)) := by
        dsimp only [cherryToTVertex, IsTLeaf]; simp; omega
      have hlhs : ¬ IsLeaf (replFather (repCherry k)) (.inr ⟨u, 2⟩) := fun hleaf =>
        hleaf (.inr ⟨u, 0⟩) rfl
      exact ⟨fun h => absurd h hlhs, fun h => absurd h hrhs⟩

lemma cherryToTVertex_surj_leaves {k : ℕ} (hk : 1 ≤ k) (x : TVertex k) (hx : IsTLeaf x) :
    ∃ v : RVert (repCherry k), IsLeaf (replFather (repCherry k)) v ∧ cherryToTVertex hk v = x := by
  rcases x with ⟨lx, hlx⟩
  cases lx with
  | nil => simp only [IsTLeaf, List.length_nil] at hx; omega
  | cons a t =>
    have hu_h : tHeight (⟨t, hlx.2.2⟩ : TVertex k) = 1 := by
      simp only [IsTLeaf, List.length_cons] at hx
      simp only [tHeight]; omega
    have ha_lt : a < 2 := by
      have := hlx.2.1
      simp only [IsTLeaf, List.length_cons] at hx
      have hsub : k - t.length = 1 := by omega
      rw [hsub] at this; simpa using this
    let u : {z : TVertex k // tHeight z = 1} := ⟨⟨t, hlx.2.2⟩, hu_h⟩
    have ha01 : a = 0 ∨ a = 1 := by omega
    rcases ha01 with rfl | rfl
    · refine ⟨.inr ⟨u, 0⟩, (cherryToTVertex_leaf_iff hk _).mpr (by
        simp [cherryToTVertex, IsTLeaf, u]; simp only [IsTLeaf, List.length_cons] at hx; omega), ?_⟩
      rfl
    · refine ⟨.inr ⟨u, 1⟩, (cherryToTVertex_leaf_iff hk _).mpr (by
        simp [cherryToTVertex, IsTLeaf, u]; simp only [IsTLeaf, List.length_cons] at hx; omega), ?_⟩
      rfl

lemma pfSeq_map_of_father_eq {W V : Type*} {ι : W → V} (hι : Function.Injective ι)
    {w₀ : W} {f_W : W → Option W} {f : V → Option V}
    (hroot : f_W w₀ = none)
    (heq : ∀ z : W, z ≠ w₀ → f (ι z) = (f_W z).map ι)
    {c : ℕ} {l : List W} (hseq : PFSeq c l f_W) :
    PFSeq c (l.map ι) f := by
  have hstep : ∀ {f_W : W → Option W} {f : V → Option V} {v : W} {L : ℕ},
      f_W w₀ = none → (∀ z, z ≠ w₀ → f (ι z) = (f_W z).map ι) →
      (anc f_W v L).isSome →
      (anc f (ι v) L).isSome ∧
      pf f_W v L w₀ = none ∧
      (∀ z, z ≠ w₀ → pf f (ι v) L (ι z) = (pf f_W v L z).map ι) := by
    intro f_W f v L hrt heq hL
    have hanc : ∀ j ≤ L, anc f (ι v) j = (anc f_W v j).map ι := by
      intro j hj
      induction j with
      | zero => rfl
      | succ j ih =>
        simp only [anc, ih (Nat.le_of_lt hj)]
        cases hu : anc f_W v j with
        | none => rfl
        | some u =>
          have hne : u ≠ w₀ := by
            intro h; subst h
            have h1 : anc f_W v (j + 1) = none := by rw [anc, hu]; exact hrt
            have h2 := anc_none_of_none h1 (L - (j + 1))
            have hsum : j + 1 + (L - (j + 1)) = L := by omega
            rw [hsum] at h2; rw [h2] at hL; simp at hL
          simpa using heq u hne
    refine ⟨by rw [hanc L (le_refl _)]; simpa using hL, ?_, ?_⟩
    · simp only [pf]
      split_ifs with hcond
      · exfalso
        rcases hcond with ⟨j, hj, h⟩
        have h1 : anc f_W v (j + 1) = none := by rw [anc, h]; exact hrt
        have h2 := anc_none_of_none h1 (L - (j + 1))
        have hsum : j + 1 + (L - (j + 1)) = L := by omega
        rw [hsum] at h2; rw [h2] at hL; simp at hL
      · exact hrt
    · intro z hz
      simp only [pf]
      have hiff : (∃ j, j + 1 < L ∧ anc f (ι v) j = some (ι z)) ↔
          (∃ j, j + 1 < L ∧ anc f_W v j = some z) := by
        constructor <;> rintro ⟨j, hj, h⟩
        · rw [hanc j (by omega)] at h
          cases hu : anc f_W v j with
          | none => simp [hu] at h
          | some u =>
            simp only [hu, Option.map_some, Option.some.injEq] at h
            exact ⟨j, hj, by rw [hu, hι h]⟩
        · exact ⟨j, hj, by rw [hanc j (by omega), h]; rfl⟩
      by_cases h1 : ∃ j, j + 1 < L ∧ anc f (ι v) j = some (ι z)
      · have h2 := hiff.mp h1
        simp only [h1, h2, ite_true]; exact hanc L (le_refl _)
      · have h2 : ¬ ∃ j, j + 1 < L ∧ anc f_W v j = some z := fun h => h1 (hiff.mpr h)
        simp only [h1, h2, ite_false]; exact heq z hz
  induction l generalizing f_W f with
  | nil => trivial
  | cons v rest ih =>
    rcases hseq with ⟨hv, hrest⟩
    obtain ⟨hv', hrt', heq'⟩ := hstep hroot heq hv
    exact ⟨hv', ih hrt' heq' hrest⟩

lemma exists_tk_pfSeq (C : ℕ) (hC : 0 < C) :
    ∃ (k : ℕ) (ord : List (TVertex k)), ord.Nodup ∧
      (∀ x : TVertex k, IsTLeaf x ↔ x ∈ ord) ∧ PFSeq C ord tFather := by
  obtain ⟨k, ⟨hk, hD⟩, _⟩ := AHU.UnionFind.lemma_4_5 C 2 1 hC (by decide) (by decide)
  obtain ⟨ordR, hnd, hleaf, hseq⟩ := hD (repCherry k)
  let ord := ordR.map (cherryToTVertex hk)
  refine ⟨k, ord, hnd.map (cherryToTVertex_injective hk), ?_, ?_⟩
  · intro x
    simp only [ord, List.mem_map]
    constructor
    · intro hx
      obtain ⟨v, hv, rfl⟩ := cherryToTVertex_surj_leaves hk x hx
      exact ⟨v, (hleaf v).mp hv, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      exact (cherryToTVertex_leaf_iff hk v).mp ((hleaf v).mpr hv)
  · -- Lift PFSeq C ordR (replFather (repCherry k)) along cherryToTVertex hk
    by_cases hlt : 1 < k
    · exact pfSeq_map_of_father_eq (cherryToTVertex_injective hk)
        (w₀ := .inl ⟨⟨[], trivial⟩, Or.inl (by simp [tHeight, hlt])⟩) rfl
        (fun z _ => cherryToTVertex_father hk z) hseq
    · exact pfSeq_map_of_father_eq (cherryToTVertex_injective hk)
        (w₀ := .inr ⟨⟨⟨[], trivial⟩, by simp [tHeight]; omega⟩, 2⟩) rfl
        (fun z _ => cherryToTVertex_father hk z) hseq

/-! ### Section 3: Commutation and bubble-sort of `PFSeq` by a topological order -/

lemma pf_commute {V : Type*} {f₀ f : V → Option V} {v₁ v₂ w₁ w₂ : V} {C : ℕ}
    (hdesc_le : ∀ a b : V, IsDesc f a b → IsDesc f₀ a b)
    (h1 : anc f v₁ C = some w₁)
    (h2 : anc (pf f v₁ C) v₂ C = some w₂)
    (hnot : ¬ IsDesc f₀ w₁ w₂) :
    anc f v₂ C = some w₂ ∧
    anc (pf f v₂ C) v₁ C = some w₁ ∧
    pf (pf f v₂ C) v₁ C = pf (pf f v₁ C) v₂ C := by
  set f₁ := pf f v₁ C
  have hP1_disj_P2 : ∀ (j₁ j₂ : ℕ) (x : V), j₁ + 1 < C → j₂ < C →
      anc f v₁ j₁ = some x → anc f₁ v₂ j₂ = some x → False := by
    intro j₁ j₂ x hj₁ hj₂ hx₁ hx₂
    have hf1x : f₁ x = some w₁ := by
      simp only [f₁, pf]
      rw [if_pos ⟨j₁, hj₁, hx₁⟩, h1]
    have hstep : anc f₁ v₂ (j₂ + 1) = some w₁ := by rw [anc, hx₂]; exact hf1x
    have hadd := anc_add f₁ v₂ (j₂ + 1) (C - (j₂ + 1))
    have hsum : j₂ + 1 + (C - (j₂ + 1)) = C := by omega
    rw [hsum, h2, hstep] at hadd
    have hd1 : IsDesc f₁ w₁ w₂ := ⟨C - (j₂ + 1), by simpa using hadd.symm⟩
    exact hnot (hdesc_le w₁ w₂ (isDesc_of_pf hd1))
  have hanc_v2 : ∀ j ≤ C, anc f v₂ j = anc f₁ v₂ j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ih' := ih (Nat.le_of_lt hj)
      simp only [anc, ih']
      cases hu : anc f₁ v₂ j with
      | none => rfl
      | some u =>
        simp only [Option.bind_some]
        have hf1u : f₁ u = f u := by
          simp only [f₁, pf]
          rw [if_neg]
          rintro ⟨j₁, hj₁, hxj₁⟩
          exact hP1_disj_P2 j₁ j u hj₁ hj hxj₁ hu
        exact hf1u.symm
  have hv2_f : anc f v₂ C = some w₂ := by rw [hanc_v2 C (le_refl _)]; exact h2
  have hP2'_disj_Q1 : ∀ (j₂ j₁ : ℕ) (x : V), j₂ + 1 < C → j₁ < C →
      anc f v₂ j₂ = some x → anc f v₁ j₁ = some x → False := by
    intro j₂ j₁ x hj₂ hj₁ hx₂ hx₁
    have hx₂' : anc f₁ v₂ j₂ = some x := by rw [← hanc_v2 j₂ (by omega)]; exact hx₂
    by_cases hlt : j₁ + 1 < C
    · exact hP1_disj_P2 j₁ j₂ x hlt (by omega) hx₁ hx₂'
    · have hj1_eq : j₁ + 1 = C := by omega
      have hfx : f x = some w₁ := by
        have : anc f v₁ (j₁ + 1) = some w₁ := by rw [hj1_eq]; exact h1
        simpa [anc, hx₁] using this
      have hadd := anc_add f v₂ j₂ (C - j₂)
      have hsum : j₂ + (C - j₂) = C := by omega
      rw [hsum, hv2_f, hx₂] at hadd
      simp only [Option.bind_some] at hadd
      have hge2 : C - j₂ = 1 + (C - j₂ - 1) := by omega
      rw [hge2, anc_add] at hadd
      simp only [anc, Option.bind_some, hfx] at hadd
      exact hnot (hdesc_le w₁ w₂ ⟨C - j₂ - 1, hadd.symm⟩)
  set f₁' := pf f v₂ C
  have hanc_v1 : ∀ j ≤ C, anc f₁' v₁ j = anc f v₁ j := by
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      have ih' := ih (Nat.le_of_lt hj)
      simp only [anc, ih']
      cases hu : anc f v₁ j with
      | none => rfl
      | some u =>
        simp only [Option.bind_some, f₁', pf]
        rw [if_neg]
        rintro ⟨j₂, hj₂, hxj₂⟩
        exact hP2'_disj_Q1 j₂ j u hj₂ hj hxj₂ hu
  refine ⟨hv2_f, by rw [hanc_v1 C (le_refl _)]; exact h1, ?_⟩
  funext x
  simp only [pf]
  have hiff1 : (∃ j, j + 1 < C ∧ anc f₁' v₁ j = some x) ↔
      (∃ j, j + 1 < C ∧ anc f v₁ j = some x) := by
    constructor <;> rintro ⟨j, hj, h⟩ <;> refine ⟨j, hj, ?_⟩
    · rwa [hanc_v1 j (by omega)] at h
    · rwa [hanc_v1 j (by omega)]
  have hiff2 : (∃ j, j + 1 < C ∧ anc f₁ v₂ j = some x) ↔
      (∃ j, j + 1 < C ∧ anc f v₂ j = some x) := by
    constructor <;> rintro ⟨j, hj, h⟩ <;> refine ⟨j, hj, ?_⟩
    · rwa [hanc_v2 j (by omega)]
    · rwa [hanc_v2 j (by omega)] at h
  by_cases c1 : ∃ j, j + 1 < C ∧ anc f v₁ j = some x
  · have c1' := hiff1.mpr c1
    have nc2 : ¬ ∃ j, j + 1 < C ∧ anc f v₂ j = some x := by
      rintro ⟨j₂, hj₂, hx₂⟩
      rcases c1 with ⟨j₁, hj₁, hx₁⟩
      exact hP2'_disj_Q1 j₂ j₁ x hj₂ (by omega) hx₂ hx₁
    have nc2' : ¬ ∃ j, j + 1 < C ∧ anc f₁ v₂ j = some x := fun h => nc2 (hiff2.mp h)
    rw [if_pos c1', if_neg nc2']
    simp only [f₁, pf, if_pos c1, hanc_v1 C (le_refl _)]
  · have nc1' : ¬ ∃ j, j + 1 < C ∧ anc f₁' v₁ j = some x := fun h => c1 (hiff1.mp h)
    by_cases c2 : ∃ j, j + 1 < C ∧ anc f v₂ j = some x
    · have c2' := hiff2.mpr c2
      rw [if_neg nc1', if_pos c2']
      simp only [f₁', pf, if_pos c2, hanc_v2 C (le_refl _)]
    · have nc2' : ¬ ∃ j, j + 1 < C ∧ anc f₁ v₂ j = some x := fun h => c2 (hiff2.mp h)
      rw [if_neg nc1', if_neg nc2']
      simp only [f₁', f₁, pf, if_neg c1, if_neg c2]

/-- Extract the sequence of target `dieTime`s along a valid `PFSeq`. -/
noncomputable def targetTimes {V : Type*} (C : ℕ) (dieTime : V → ℕ) :
    List V → (V → Option V) → List ℕ
  | [], _ => []
  | v :: rest, f =>
    (match anc f v C with | some w => dieTime w | none => 0) ::
      targetTimes C dieTime rest (pf f v C)

lemma targetTimes_append {V : Type*} (C : ℕ) (dieTime : V → ℕ)
    (l₁ l₂ : List V) (f : V → Option V) :
    targetTimes C dieTime (l₁ ++ l₂) f =
      targetTimes C dieTime l₁ f ++ targetTimes C dieTime l₂ (pfFold C l₁ f) := by
  induction l₁ generalizing f with
  | nil => rfl
  | cons v rest ih => simp [targetTimes, pfFold, ih]

def inversions : List ℕ → ℕ
  | [] => 0
  | a :: t => (t.filter (fun b => b < a)).length + inversions t

lemma inversions_append (l₁ l₂ : List ℕ) :
    inversions (l₁ ++ l₂) =
      inversions l₁ + inversions l₂ + (l₁.flatMap (fun a => l₂.filter (fun b => b < a))).length := by
  induction l₁ with
  | nil => simp [inversions]
  | cons a t ih =>
    simp only [List.cons_append, inversions, List.filter_append, List.length_append,
      List.flatMap_cons, ih]
    omega

lemma inversions_swap_adjacent (l₁ l₂ : List ℕ) {a b : ℕ} (hba : b < a) :
    inversions (l₁ ++ b :: a :: l₂) < inversions (l₁ ++ a :: b :: l₂) := by
  rw [inversions_append, inversions_append]
  have hcross : (l₁.flatMap (fun x => (b :: a :: l₂).filter (fun y => y < x))).length =
      (l₁.flatMap (fun x => (a :: b :: l₂).filter (fun y => y < x))).length := by
    induction l₁ with
    | nil => rfl
    | cons x t ih =>
      simp only [List.flatMap_cons, List.length_append, ih]
      have hfx : ((b :: a :: l₂).filter (fun y => y < x)).length =
          ((a :: b :: l₂).filter (fun y => y < x)).length := by
        simp only [List.filter_cons]
        by_cases hbx : b < x <;> by_cases hax : a < x <;> simp [hbx, hax]
      omega
  rw [hcross]
  have hmid : inversions (b :: a :: l₂) < inversions (a :: b :: l₂) := by
    simp only [inversions, List.filter_cons]
    have h1 : decide (a < b) = false := by simp only [decide_eq_false_iff_not]; omega
    have h2 : decide (b < a) = true := by simp only [decide_eq_true_eq]; exact hba
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, List.length_cons]
    omega
  omega

lemma exists_adjacent_inv {l : List ℕ} (h : ¬ l.Pairwise (· ≤ ·)) :
    ∃ (l₁ l₂ : List ℕ) (a b : ℕ), l = l₁ ++ a :: b :: l₂ ∧ b < a := by
  induction l with
  | nil => exact absurd List.Pairwise.nil h
  | cons x t ih =>
    cases t with
    | nil => exact absurd (List.pairwise_singleton _ _) h
    | cons y rest =>
      by_cases hxy : y < x
      · exact ⟨[], rest, x, y, rfl, hxy⟩
      · have hle : x ≤ y := by omega
        have hnot_tail : ¬ (y :: rest).Pairwise (· ≤ ·) := by
          intro hpw
          apply h
          rw [List.pairwise_cons] at hpw
          refine List.Pairwise.cons ?_ (List.Pairwise.cons hpw.1 hpw.2)
          intro z hz
          simp only [List.mem_cons] at hz
          rcases hz with rfl | hz'
          · exact hle
          · exact le_trans hle (hpw.1 z hz')
        obtain ⟨l₁, l₂, a, b, heq, hba⟩ := ih hnot_tail
        exact ⟨x :: l₁, l₂, a, b, by rw [List.cons_append, ← heq], hba⟩

lemma pfSeq_sort_by_dieTime {V : Type*} {f₀ : V → Option V} (C : ℕ) (dieTime : V → ℕ)
    (hmono : ∀ x y : V, IsProperDesc f₀ x y → dieTime x < dieTime y)
    {ord : List V} (hnd : ord.Nodup) (hseq : PFSeq C ord f₀) :
    ∃ ord' : List V, ord'.Nodup ∧ ord'.length = ord.length ∧ PFSeq C ord' f₀ ∧
      (targetTimes C dieTime ord' f₀).Pairwise (· ≤ ·) := by
  suffices ∀ (k : ℕ) (ord : List V), inversions (targetTimes C dieTime ord f₀) ≤ k →
      ord.Nodup → PFSeq C ord f₀ →
      ∃ ord' : List V, ord'.Nodup ∧ ord'.length = ord.length ∧ PFSeq C ord' f₀ ∧
        (targetTimes C dieTime ord' f₀).Pairwise (· ≤ ·) from
    this (inversions (targetTimes C dieTime ord f₀)) ord (le_refl _) hnd hseq
  intro k
  induction k with
  | zero =>
    intro ord hinv hnd hseq
    refine ⟨ord, hnd, rfl, hseq, ?_⟩
    by_contra hnot
    obtain ⟨l₁, l₂, a, b, heq, hba⟩ := exists_adjacent_inv hnot
    have hlt := inversions_swap_adjacent l₁ l₂ hba
    rw [← heq] at hlt
    omega
  | succ k ih =>
    intro ord hinv hnd hseq
    by_cases hpw : (targetTimes C dieTime ord f₀).Pairwise (· ≤ ·)
    · exact ⟨ord, hnd, rfl, hseq, hpw⟩
    · obtain ⟨t₁, t₂, a, b, heq_t, hba⟩ := exists_adjacent_inv hpw
      have hlen_t : (targetTimes C dieTime ord f₀).length = ord.length := by
        clear hinv hnd hseq hpw heq_t
        generalize f₀ = f
        induction ord generalizing f with
        | nil => rfl
        | cons _ _ ihr => simp [targetTimes, ihr]
      have hlen_eq : ord.length = t₁.length + 2 + t₂.length := by
        rw [← hlen_t, heq_t]; simp; omega
      let p1 := ord.take t₁.length
      let rest := ord.drop t₁.length
      have hord_split : ord = p1 ++ rest := (List.take_append_drop t₁.length ord).symm
      have hp1_len : p1.length = t₁.length := by simp [p1]; omega
      have hrest_len : rest.length = t₂.length + 2 := by simp [rest]; omega
      cases hrest : rest with
      | nil => simp [hrest] at hrest_len
      | cons v₁ r1 =>
        cases hr1 : r1 with
        | nil => simp [hrest, hr1] at hrest_len
        | cons v₂ p2 =>
          rw [hrest, hr1] at hord_split
          have ht_split : targetTimes C dieTime ord f₀ =
              targetTimes C dieTime p1 f₀ ++
                targetTimes C dieTime (v₁ :: v₂ :: p2) (pfFold C p1 f₀) := by
            conv_lhs => rw [hord_split]
            exact targetTimes_append C dieTime p1 (v₁ :: v₂ :: p2) f₀
          have hlen_p1_t : (targetTimes C dieTime p1 f₀).length = t₁.length := by
            have : ∀ (l : List V) (f : V → Option V), (targetTimes C dieTime l f).length = l.length := by
              intro l; induction l with
              | nil => intro _; rfl
              | cons _ _ ihl => intro _; simp [targetTimes, ihl]
            rw [this, hp1_len]
          have hcat_eq : targetTimes C dieTime p1 f₀ = t₁ ∧
              targetTimes C dieTime (v₁ :: v₂ :: p2) (pfFold C p1 f₀) = a :: b :: t₂ := by
            exact List.append_inj (ht_split.symm.trans heq_t) (by rw [hlen_p1_t])
          set f := pfFold C p1 f₀
          have hseq_split : PFSeq C p1 f₀ ∧ PFSeq C (v₁ :: v₂ :: p2) f := by
            rw [← pfSeq_append, ← hord_split]; exact hseq
          rcases hseq_split.2 with ⟨hv₁_some, hv₂_some, hp2_seq⟩
          cases hw₁ : anc f v₁ C with
          | none => rw [hw₁] at hv₁_some; simp at hv₁_some
          | some w₁ =>
            cases hw₂ : anc (pf f v₁ C) v₂ C with
            | none => rw [hw₂] at hv₂_some; simp at hv₂_some
            | some w₂ =>
              have hab_eq : dieTime w₁ = a ∧ dieTime w₂ = b := by
                have := hcat_eq.2
                simp only [targetTimes, hw₁, hw₂, List.cons.injEq] at this
                exact ⟨this.1, this.2.1⟩
              have hnot_desc : ¬ IsDesc f₀ w₁ w₂ := by
                intro hd
                rcases hd with ⟨e, he⟩
                cases e with
                | zero =>
                  simp only [anc, Option.some.injEq] at he
                  subst he; omega
                | succ e' =>
                  have := hmono w₁ w₂ ⟨e' + 1, Nat.succ_pos _, he⟩
                  omega
              obtain ⟨hv₂_f, hv₁_f', hcomm⟩ :=
                pf_commute (fun a b h => pfFold_isDesc h) hw₁ hw₂ hnot_desc
              let ord_swap := p1 ++ v₂ :: v₁ :: p2
              have hperm : ord_swap.Perm ord := by
                rw [hord_split]
                exact List.Perm.append_left p1 (List.Perm.swap v₁ v₂ p2)
              have hnd_swap : ord_swap.Nodup := hperm.nodup_iff.mpr hnd
              have hlen_swap : ord_swap.length = ord.length := hperm.length_eq
              have hseq_swap : PFSeq C ord_swap f₀ := by
                rw [pfSeq_append]
                refine ⟨hseq_split.1, ?_, ?_, ?_⟩
                · rw [hv₂_f]; rfl
                · rw [hv₁_f']; rfl
                · rw [hcomm]; exact hp2_seq
              have ht_swap : targetTimes C dieTime ord_swap f₀ = t₁ ++ b :: a :: t₂ := by
                rw [targetTimes_append, hcat_eq.1]
                congr 1
                simp only [targetTimes, hv₂_f, hv₁_f', hcomm, hab_eq.1, hab_eq.2]
                have := hcat_eq.2
                simp only [targetTimes, hw₁, hw₂, List.cons.injEq] at this
                rw [this.2.2]
              have hinv_swap : inversions (targetTimes C dieTime ord_swap f₀) ≤ k := by
                rw [ht_swap]
                have hlt := inversions_swap_adjacent t₁ t₂ hba
                rw [← heq_t] at hlt
                omega
              obtain ⟨ord', h1, h2, h3, h4⟩ := ih ord_swap hinv_swap hnd_swap hseq_swap
              exact ⟨ord', h1, h2.trans hlen_swap, h3, h4⟩

/-! ### Section 4: Partition independence and component extraction from `lemma_4_4` -/

def UniqueNames {n : ℕ} (s : State n) : Prop :=
  ∀ r₁ r₂ : Fin n, s.father r₁ = none → s.father r₂ = none → s.name r₁ = s.name r₂ → r₁ = r₂

def IsForestState {n : ℕ} (s : State n) : Prop :=
  ∀ v : Fin n, ∃ r : Fin n, s.father r = none ∧ IsDesc s.father v r

lemma forest_root_unique {n : ℕ} {s : State n} {v r₁ r₂ : Fin n}
    (hr1 : s.father r₁ = none) (hr2 : s.father r₂ = none)
    (h1 : IsDesc s.father v r₁) (h2 : IsDesc s.father v r₂) : r₁ = r₂ := by
  rcases h1 with ⟨d1, hd1⟩
  rcases h2 with ⟨d2, hd2⟩
  rcases lt_trichotomy d1 d2 with hlt | rfl | hgt
  · exfalso
    have hn : anc s.father v (d1 + 1) = none := by rw [anc, hd1]; exact hr1
    have hn' := anc_none_of_none hn (d2 - (d1 + 1))
    have hsum : d1 + 1 + (d2 - (d1 + 1)) = d2 := by omega
    rw [hsum, hd2] at hn'; simp at hn'
  · exact Option.some.inj (hd1.symm.trans hd2)
  · exfalso
    have hn : anc s.father v (d2 + 1) = none := by rw [anc, hd2]; exact hr2
    have hn' := anc_none_of_none hn (d1 - (d2 + 1))
    have hsum : d2 + 1 + (d1 - (d2 + 1)) = d1 := by omega
    rw [hsum, hd1] at hn'; simp at hn'

def initPart (n : ℕ) : Fin n → Finset (Fin n) := fun a => {a}

def stepPart {n : ℕ} (P : Fin n → Finset (Fin n)) : Instr n → (Fin n → Finset (Fin n))
  | .union i j k => fun a => if a = k then P i ∪ P j else if a = i ∨ a = j then ∅ else P a
  | .find _ => P

def runPart {n : ℕ} : List (Instr n) → (Fin n → Finset (Fin n)) → (Fin n → Finset (Fin n))
  | [], P => P
  | ins :: rest, P => runPart rest (stepPart P ins)

open Classical in
structure PartAgree {n : ℕ} (s : State n) (P : Fin n → Finset (Fin n)) : Prop where
  forest : IsForestState s
  uniqueNames : UniqueNames s
  setsMatch : ∀ a : Fin n,
    P a = Finset.univ.filter (fun v : Fin n => ∃ r : Fin n, s.IsSetRoot a r ∧ IsDesc s.father v r)

lemma partAgree_init (n : ℕ) : PartAgree (init n) (initPart n) := by
  classical
  refine ⟨fun v => ⟨v, rfl, ⟨0, rfl⟩⟩, fun r₁ r₂ _ _ h => h, ?_⟩
  intro a
  ext v
  simp only [initPart, Finset.mem_singleton, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro rfl; exact ⟨v, ⟨rfl, rfl⟩, ⟨0, rfl⟩⟩
  · rintro ⟨r, ⟨_, hrn⟩, ⟨d, hd⟩⟩
    have hr : r = a := hrn
    subst hr
    cases d with
    | zero => simpa [anc] using hd
    | succ d' =>
      have h1 : anc (init n).father v (1 + d') = some r := by rwa [Nat.add_comm]
      rw [anc_add] at h1; simp [anc, init] at h1

lemma anc_link_of_root {n : ℕ} {s : State n} {small large k v r : Fin n}
    (hsmall : s.father small = none) (hlarge : s.father large = none) (hne : small ≠ large)
    (hfr : s.father r = none) (hd : IsDesc s.father v r) :
    (r = small → IsDesc (s.link small large k).father v large) ∧
    (r ≠ small → IsDesc (s.link small large k).father v r) := by
  have hkeep : ∀ u w, IsDesc s.father u w → s.father w = none →
      IsDesc (s.link small large k).father u w := by
    intro u w ⟨d, hdu⟩ hfw
    refine ⟨d, ?_⟩
    induction d generalizing u with
    | zero => exact hdu
    | succ d ih =>
      have h1 : anc s.father u (1 + d) = some w := by rwa [Nat.add_comm]
      rw [anc_add] at h1
      cases hfu : s.father u with
      | none => simp [anc, hfu] at h1
      | some u' =>
        simp [anc, hfu] at h1
        have hne_u : u ≠ small := by intro h; subst h; rw [hsmall] at hfu; simp at hfu
        have hstep : (s.link small large k).father u = some u' := by
          simp [State.link, Function.update, hne_u, hfu]
        have hadd := anc_add (s.link small large k).father u 1 d
        rw [Nat.add_comm 1 d] at hadd
        rw [hadd]; simp only [anc, Option.bind_some, hstep]
        exact ih u' h1
  have hbase := hkeep v r hd hfr
  constructor
  · intro heq; subst heq
    exact isDesc_trans hbase ⟨1, by simp [anc, State.link, Function.update]⟩
  · intro _; exact hbase

lemma isDesc_link_iff {n : ℕ} {s : State n} {small large k : Fin n}
    (hsmall : s.father small = none) (hlarge : s.father large = none) (hne : small ≠ large)
    (hfor : IsForestState s) (v r : Fin n) (hfr' : (s.link small large k).father r = none) :
    IsDesc (s.link small large k).father v r ↔
      (r = large ∧ (IsDesc s.father v small ∨ IsDesc s.father v large)) ∨
      (r ≠ large ∧ IsDesc s.father v r) := by
  have hr_ne_s : r ≠ small := by
    intro h; subst h; simp [State.link, Function.update] at hfr'
  have hfr : s.father r = none := by
    simpa [State.link, Function.update, hr_ne_s] using hfr'
  obtain ⟨r0, hfr0, hd0⟩ := hfor v
  have h0 := anc_link_of_root (k := k) hsmall hlarge hne hfr0 hd0
  have hflarge' : (s.link small large k).father large = none := by
    simp [State.link, Function.update, hne.symm, hlarge]
  constructor
  · intro hv
    by_cases hr0s : r0 = small
    · have hv_l := h0.1 hr0s
      have r_eq : r = large := forest_root_unique hfr' hflarge' hv hv_l
      left; exact ⟨r_eq, Or.inl (hr0s ▸ hd0)⟩
    · have hv_r0 := h0.2 hr0s
      have r_eq : r = r0 := forest_root_unique hfr' (by simp [State.link, Function.update, hr0s, hfr0]) hv hv_r0
      subst r_eq
      by_cases hrl : r = large
      · left; exact ⟨hrl, Or.inr (hrl ▸ hd0)⟩
      · right; exact ⟨hrl, hd0⟩
  · rintro (⟨rfl, hvs | hvl⟩ | ⟨_, hvr⟩)
    · exact (anc_link_of_root hsmall hlarge hne hsmall hvs).1 rfl
    · exact (anc_link_of_root hsmall hlarge hne hlarge hvl).2 hne.symm
    · exact (anc_link_of_root hsmall hlarge hne hfr hvr).2 hr_ne_s

lemma step_union_preserves_uniqueNames {n : ℕ} {tie : ℕ → Bool} {m m' cost : ℕ}
    {s s' : State n} {i j k : Fin n}
    (hu : UniqueNames s) (hstep : Step true tie m s (.union i j k) cost m' s') :
    UniqueNames s' := by
  cases hstep with
  | union hri hrj hne hk =>
    rename_i ri rj
    set p := s.smallLarge ri rj (tie m)
    have hp : (p.1 = ri ∧ p.2 = rj) ∨ (p.1 = rj ∧ p.2 = ri) := by
      dsimp only [p, State.smallLarge]; split_ifs <;> simp
    intro r₁ r₂ hf₁ hf₂ hname
    have hne1 : r₁ ≠ p.1 := by intro h; subst h; simp [State.link, Function.update, p] at hf₁
    have hne2 : r₂ ≠ p.1 := by intro h; subst h; simp [State.link, Function.update, p] at hf₂
    have hsf1 : s.father r₁ = none := by simpa [State.link, Function.update, hne1, p] using hf₁
    have hsf2 : s.father r₂ = none := by simpa [State.link, Function.update, hne2, p] using hf₂
    by_cases h1 : r₁ = p.2 <;> by_cases h2 : r₂ = p.2
    · exact h1.trans h2.symm
    · exfalso
      have hn : s.name r₂ = k := by
        have : k = s.name r₂ := by simpa [State.link, Function.update, h1, h2, p] using hname
        exact this.symm
      rcases hk r₂ ⟨hsf2, hn⟩ with rfl | rfl <;>
        rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · exact hne2 hp1.symm
      · exact h2 hp2.symm
      · exact h2 hp2.symm
      · exact hne2 hp1.symm
    · exfalso
      have hn : s.name r₁ = k := by simpa [State.link, Function.update, h1, h2, p] using hname
      rcases hk r₁ ⟨hsf1, hn⟩ with rfl | rfl <;>
        rcases hp with ⟨hp1, hp2⟩ | ⟨hp1, hp2⟩
      · exact hne1 hp1.symm
      · exact h1 hp2.symm
      · exact h1 hp2.symm
      · exact hne1 hp1.symm
    · exact hu r₁ r₂ hsf1 hsf2 (by simpa [State.link, Function.update, h1, h2, p] using hname)

lemma step_union_partAgree {n : ℕ} {tie : ℕ → Bool} {m m' cost : ℕ}
    {s s' : State n} {P : Fin n → Finset (Fin n)} {i j k : Fin n}
    (hag : PartAgree s P) (hstep : Step true tie m s (.union i j k) cost m' s') :
    PartAgree s' (stepPart P (.union i j k)) := by
  classical
  have hu' := step_union_preserves_uniqueNames hag.uniqueNames hstep
  cases hstep with
  | union hri hrj hne hk =>
    rename_i ri rj
    set p := s.smallLarge ri rj (tie m)
    have hp : (p.1 = ri ∧ p.2 = rj) ∨ (p.1 = rj ∧ p.2 = ri) := by
      dsimp only [p, State.smallLarge]; split_ifs <;> simp
    have hfp1 : s.father p.1 = none := by rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> [exact hri.1; exact hrj.1]
    have hfp2 : s.father p.2 = none := by rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> [exact hrj.1; exact hri.1]
    have hpne : p.1 ≠ p.2 := by rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> [exact hne; exact hne.symm]
    have hfor' : IsForestState (s.link p.1 p.2 k) := by
      intro v
      obtain ⟨r, hfr, hdv⟩ := hag.forest v
      have h0 := anc_link_of_root (k := k) hfp1 hfp2 hpne hfr hdv
      by_cases hrs : r = p.1
      · exact ⟨p.2, by simp [State.link, Function.update, hpne.symm, hfp2], h0.1 hrs⟩
      · exact ⟨r, by simp [State.link, Function.update, hrs, hfr], h0.2 hrs⟩
    refine ⟨hfor', hu', ?_⟩
    intro a
    ext v
    simp only [stepPart, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hak : a = k
    · subst hak
      rw [if_pos rfl, Finset.mem_union, hag.setsMatch i, hag.setsMatch j]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hp2_root : (s.link p.1 p.2 a).IsSetRoot a p.2 :=
        ⟨by simp [State.link, Function.update, hpne.symm, hfp2], by simp [State.link, Function.update]⟩
      constructor
      · intro h
        refine ⟨p.2, hp2_root, ?_⟩
        rw [isDesc_link_iff hfp1 hfp2 hpne hag.forest v p.2 hp2_root.1]
        left; refine ⟨rfl, ?_⟩
        rcases h with ⟨r, hr, hdv⟩ | ⟨r, hr, hdv⟩
        · have : r = ri := hag.uniqueNames r ri hr.1 hri.1 (hr.2.trans hri.2.symm)
          subst this
          rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩
          · left; rwa [h1]
          · right; rwa [h2]
        · have : r = rj := hag.uniqueNames r rj hr.1 hrj.1 (hr.2.trans hrj.2.symm)
          subst this
          rcases hp with ⟨_, h2⟩ | ⟨h1, _⟩
          · right; rwa [h2]
          · left; rwa [h1]
      · rintro ⟨r, hr, hdv⟩
        have hr_eq : r = p.2 := hu' r p.2 hr.1 hp2_root.1 (hr.2.trans hp2_root.2.symm)
        subst hr_eq
        rw [isDesc_link_iff hfp1 hfp2 hpne hag.forest v p.2 hp2_root.1] at hdv
        rcases hdv with ⟨_, h1 | h2⟩ | ⟨hne', _⟩
        · rcases hp with ⟨hp1, _⟩ | ⟨hp1, _⟩
          · left; exact ⟨ri, hri, hp1 ▸ h1⟩
          · right; exact ⟨rj, hrj, hp1 ▸ h1⟩
        · rcases hp with ⟨_, hp2⟩ | ⟨_, hp2⟩
          · right; exact ⟨rj, hrj, hp2 ▸ h2⟩
          · left; exact ⟨ri, hri, hp2 ▸ h2⟩
        · exact absurd rfl hne'
    · rw [if_neg hak]
      by_cases haij : a = i ∨ a = j
      · rw [if_pos haij]
        simp only [Finset.notMem_empty, false_iff, not_exists]
        intro r ⟨⟨hfr', hnr'⟩, _⟩
        have hne1 : r ≠ p.1 := by intro h; subst h; simp [State.link, Function.update] at hfr'
        have hne2 : r ≠ p.2 := by
          intro h; subst h; simp [State.link, Function.update] at hnr'; exact hak hnr'.symm
        have hfr : s.father r = none := by simpa [State.link, Function.update, hne1] using hfr'
        have hnr : s.name r = a := by simpa [State.link, Function.update, hne2] using hnr'
        rcases haij with rfl | rfl
        · have : r = ri := hag.uniqueNames r ri hfr hri.1 (hnr.trans hri.2.symm)
          subst this; rcases hp with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact hne1 h1.symm; exact hne2 h2.symm]
        · have : r = rj := hag.uniqueNames r rj hfr hrj.1 (hnr.trans hrj.2.symm)
          subst this; rcases hp with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hne2 h2.symm; exact hne1 h1.symm]
      · rw [if_neg haij, hag.setsMatch a]
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨r, hr, hdv⟩
          have hne_ri : r ≠ ri := fun h => haij (Or.inl (hr.2.symm.trans (h ▸ hri.2)))
          have hne_rj : r ≠ rj := fun h => haij (Or.inr (hr.2.symm.trans (h ▸ hrj.2)))
          have hne1 : r ≠ p.1 := by rcases hp with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1] <;> assumption
          have hne2 : r ≠ p.2 := by rcases hp with ⟨_, h2⟩ | ⟨_, h2⟩ <;> rw [h2] <;> assumption
          refine ⟨r, ⟨by simp [State.link, Function.update, hne1, hr.1],
            by simp [State.link, Function.update, hne2, hr.2]⟩, ?_⟩
          exact (anc_link_of_root hfp1 hfp2 hpne hr.1 hdv).2 hne1
        · rintro ⟨r, hr, hdv⟩
          have hne1 : r ≠ p.1 := by intro h; subst h; have := hr.1; simp [State.link, Function.update] at this
          have hne2 : r ≠ p.2 := by
            intro h; subst h; have := hr.2; simp [State.link, Function.update] at this; exact hak this.symm
          have hfr : s.father r = none := by simpa [State.link, Function.update, hne1] using hr.1
          have hnr : s.name r = a := by simpa [State.link, Function.update, hne2] using hr.2
          rw [isDesc_link_iff hfp1 hfp2 hpne hag.forest v r hr.1] at hdv
          rcases hdv with ⟨rfl, _⟩ | ⟨_, hdv'⟩
          · exact absurd rfl hne2
          · exact ⟨r, ⟨hfr, hnr⟩, hdv'⟩

lemma run_union_partAgree {n : ℕ} {tie : ℕ → Bool} {m cost : ℕ} {s s' : State n}
    {σ : List (Instr n)} {P : Fin n → Finset (Fin n)}
    (hσ : ∀ ins ∈ σ, ins.isUnion = true) (hag : PartAgree s P)
    (hrun : Run tie m s σ cost s') : PartAgree s' (runPart σ P) := by
  induction hrun generalizing P with
  | nil => exact hag
  | @cons m m' s s1 s2 ins rest c c' hstep hrest ih =>
    cases ins with
    | find _ => have := hσ _ (List.mem_cons_self ..); simp [Instr.isUnion] at this
    | union i j k =>
      exact ih (fun x hx => hσ x (List.mem_cons_of_mem _ hx)) (step_union_partAgree hag hstep)

lemma count_roots_step_union {n : ℕ} {tie : ℕ → Bool} {m m' cost : ℕ}
    {s s' : State n} {i j k : Fin n}
    (hstep : Step true tie m s (.union i j k) cost m' s') :
    (Finset.univ.filter (fun v : Fin n => s'.father v = none)).card + 1 =
      (Finset.univ.filter (fun v : Fin n => s.father v = none)).card := by
  classical
  cases hstep with
  | union hri hrj hne hk =>
    rename_i ri rj
    set p := s.smallLarge ri rj (tie m)
    have hfp1 : s.father p.1 = none := by
      dsimp only [p, State.smallLarge]; split_ifs <;> [exact hri.1; exact hrj.1; exact hri.1; exact hrj.1]
    have hset : Finset.univ.filter (fun v : Fin n => (s.link p.1 p.2 k).father v = none) =
        (Finset.univ.filter (fun v : Fin n => s.father v = none)).erase p.1 := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, State.link,
        Function.update]
      by_cases hv : v = p.1
      · subst hv; simp
      · simp [hv]
    rw [hset, Finset.card_erase_add_one]
    simp [hfp1]

lemma run_union_root_count {n : ℕ} {tie : ℕ → Bool} {m cost : ℕ} {s s' : State n}
    {σ : List (Instr n)} (hσ : ∀ ins ∈ σ, ins.isUnion = true)
    (hrun : Run tie m s σ cost s') :
    (Finset.univ.filter (fun v : Fin n => s'.father v = none)).card + σ.length =
      (Finset.univ.filter (fun v : Fin n => s.father v = none)).card := by
  induction hrun with
  | nil => simp
  | cons hstep hrest ih =>
    rename_i ins rest _ _
    cases ins with
    | find _ => have := hσ _ (List.mem_cons_self ..); simp [Instr.isUnion] at this
    | union i j k =>
      have h1 := count_roots_step_union hstep
      have h2 := ih (fun x hx => hσ x (List.mem_cons_of_mem _ hx))
      simp only [List.length_cons]; omega

open Classical in
/-- From `lemma_4_4 k`, extract a single-tree UNION sequence of length `m - 1` running under `tie`. -/
lemma extract_single_tree (tie : ℕ → Bool) (k : ℕ) :
    ∃ (m : ℕ) (hm : 0 < m) (σ_U : List (Instr m)) (cost_U : ℕ) (s_U : State m)
      (r_U : Fin m) (e : TVertex k → Fin m),
      (∀ ins ∈ σ_U, ins.isUnion = true) ∧
      σ_U.length = m - 1 ∧
      Run tie 0 (init m) σ_U cost_U s_U ∧
      s_U.father r_U = none ∧
      (∀ v : Fin m, IsDesc s_U.father v r_U) ∧
      Function.Injective e ∧
      (∀ x y : TVertex k, tFather x = some y → s_U.father (e x) = some (e y)) ∧
      m ≤ 4 * (Finset.univ.filter (fun v : Fin m => ∃ x : TVertex k, IsTLeaf x ∧ e x = v)).card := by
  obtain ⟨n, σ, hσ, hall⟩ := AHU.UnionFind.lemma_4_4 k
  -- Reference run with `fun _ => true` to identify final partition (independent of tie!)
  obtain ⟨⟨c0, s0, hrun0⟩, _⟩ := hall (fun _ => true)
  have hag0 : PartAgree s0 (runPart σ (initPart n)) :=
    run_union_partAgree hσ (partAgree_init n) hrun0
  set P_final := runPart σ (initPart n)
  -- Every vertex belongs to a unique final set `P_final a`
  have hcomp_ex : ∀ v : Fin n, ∃ a : Fin n, v ∈ P_final a := by
    intro v
    obtain ⟨r, hfr, hdv⟩ := hag0.forest v
    exact ⟨s0.name r, by rw [hag0.setsMatch]; simp; exact ⟨r, ⟨hfr, rfl⟩, hdv⟩⟩
  let compId : Fin n → Fin n := fun v => Classical.choose (hcomp_ex v)
  have hcompId_mem : ∀ v : Fin n, v ∈ P_final (compId v) := fun v => Classical.choose_spec (hcomp_ex v)
  have hcompId_uniq : ∀ (v a : Fin n), v ∈ P_final a → compId v = a := by
    intro v a hv
    have h1 := hcompId_mem v
    rw [hag0.setsMatch] at h1 hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 hv
    rcases h1 with ⟨r1, hr1, hd1⟩
    rcases hv with ⟨r2, hr2, hd2⟩
    have hr : r1 = r2 := forest_root_unique hr1.1 hr2.1 hd1 hd2
    subst hr; exact hr1.2.symm.trans hr2.2
  -- For each step idx < σ.length, assign it the final component of its first operand
  let stepComp : ℕ → Option (Fin n) := fun idx =>
    if h : idx < σ.length then
      match σ[idx] with
      | .union i _ _ =>
        let Pi := runPart (σ.take idx) (initPart n) i
        if hne : Pi.Nonempty then some (compId hne.choose) else none
      | .find _ => none
    else none
  let pos : ℕ → ℕ := fun idx =>
    ((List.range idx).filter (fun idx' => stepComp idx' = stepComp idx)).length
  let tie' : ℕ → Bool := fun idx => tie (pos idx)
  -- Run lemma_4_4 with tie'
  obtain ⟨⟨c', s', hrun'⟩, hgood'⟩ := hall tie'
  obtain ⟨r', e', hfr', heinj', hefat', hedesc', hcard'⟩ := hgood' c' s' hrun'
  have hag' : PartAgree s' P_final := run_union_partAgree hσ (partAgree_init n) hrun'
  set C : Finset (Fin n) := treeVerts s'.father r'
  set aC : Fin n := s'.name r'
  have hC_eq : C = P_final aC := by
    ext v
    rw [hag'.setsMatch aC]
    simp only [C, treeVerts, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hdv; exact ⟨r', ⟨hfr', rfl⟩, hdv⟩
    · rintro ⟨r, hr, hdv⟩
      have : r = r' := hag'.uniqueNames r r' hr.1 hfr' hr.2
      subst this; exact hdv
  have hC_pos : 0 < C.card := by
    have : r' ∈ C := by simp [C, treeVerts]; exact ⟨0, rfl⟩
    exact Finset.card_pos.mpr ⟨r', this⟩
  let m := C.card
  let eC : Fin m ≃ {v : Fin n // v ∈ C} := (Fintype.equivFinOfCardEq (Fintype.card_coe C)).symm
  -- Helper: prefix/suffix splitting of Run
  have hrun_split : ∀ (t : ℕ), t ≤ σ.length →
      ∃ (c_pre c_suf : ℕ) (s_t : State n),
        Run tie' 0 (init n) (σ.take t) c_pre s_t ∧
        Run tie' t s_t (σ.drop t) c_suf s' ∧
        PartAgree s_t (runPart (σ.take t) (initPart n)) := by
    intro t ht
    have hsplit : ∀ {k₀ : ℕ} {s_a s_b : State n} {l₁ l₂ : List (Instr n)} {c_ab : ℕ},
        (∀ ins ∈ l₁, ins.isUnion = true) →
        Run tie' k₀ s_a (l₁ ++ l₂) c_ab s_b →
        ∃ (c1 c2 : ℕ) (s_mid : State n),
          Run tie' k₀ s_a l₁ c1 s_mid ∧ Run tie' (k₀ + l₁.length) s_mid l₂ c2 s_b := by
      intro k₀ s_a s_b l₁ l₂ c_ab hl1 hrun
      induction l₁ generalizing k₀ s_a c_ab with
      | nil => exact ⟨0, c_ab, s_a, RunWith.nil _ _, by simpa using hrun⟩
      | cons ins rest ih =>
        cases hrun with
        | @cons _ m1 _ s1 _ _ _ c_step c_rest hstep hrest =>
          have hm : m1 = k₀ + 1 := by
            cases hstep with
            | find => have := hl1 _ (List.mem_cons_self ..); simp [Instr.isUnion] at this
            | union => rfl
          obtain ⟨c1, c2, s_mid, h1, h2⟩ := ih (fun x hx => hl1 x (List.mem_cons_of_mem _ hx))
            (by rw [hm] at hrest; exact hrest)
          refine ⟨c_step + c1, c2, s_mid, RunWith.cons (by rw [← hm]; exact hstep) h1, ?_⟩
          have hlen : k₀ + 1 + rest.length = k₀ + (ins :: rest).length := by simp; omega
          rwa [← hlen]
    have htake_u : ∀ ins ∈ σ.take t, ins.isUnion = true :=
      fun x hx => hσ x (List.mem_of_mem_take hx)
    have heq : σ.take t ++ σ.drop t = σ := List.take_append_drop t σ
    obtain ⟨c1, c2, s_t, h1, h2⟩ := hsplit htake_u (heq.symm ▸ hrun')
    have hlen : (σ.take t).length = t := List.length_take_of_le ht
    rw [Nat.zero_add, hlen] at h2
    exact ⟨c1, c2, s_t, h1, h2, run_union_partAgree htake_u (partAgree_init n) h1⟩
  -- Monotonicity of descendants along UNION runs
  have hdesc_mono : ∀ {k₀ c_ab : ℕ} {s_a s_b : State n} {l : List (Instr n)},
      (∀ ins ∈ l, ins.isUnion = true) → IsForestState s_a →
      Run tie' k₀ s_a l c_ab s_b →
      ∀ u v : Fin n, IsDesc s_a.father u v → IsDesc s_b.father u v := by
    intro k₀ c_ab s_a s_b l hl hfor hrun
    induction hrun with
    | nil => intro u v h; exact h
    | @cons m₀ m' s_a s1 s2 ins rest c1 c2 hstep hrest ih =>
      cases ins with
      | find _ => have := hl _ (List.mem_cons_self ..); simp [Instr.isUnion] at this
      | union i j k =>
        cases hstep with
        | union hri hrj hne hk =>
          rename_i ri rj
          set p := s_a.smallLarge ri rj (tie' m₀)
          have hfp1 : s_a.father p.1 = none := by
            dsimp only [p, State.smallLarge]; split_ifs <;> [exact hri.1; exact hrj.1; exact hri.1; exact hrj.1]
          have hfp2 : s_a.father p.2 = none := by
            dsimp only [p, State.smallLarge]; split_ifs <;> [exact hrj.1; exact hri.1; exact hrj.1; exact hri.1]
          have hpne : p.1 ≠ p.2 := by
            dsimp only [p, State.smallLarge]; split_ifs <;> [exact hne; exact hne.symm; exact hne; exact hne.symm]
          have hfor1 : IsForestState (s_a.link p.1 p.2 k) := by
            intro x
            obtain ⟨r, hfr, hdx⟩ := hfor x
            have h0 := anc_link_of_root (k := k) hfp1 hfp2 hpne hfr hdx
            by_cases hrs : r = p.1
            · exact ⟨p.2, by simp [State.link, Function.update, hpne.symm, hfp2], h0.1 hrs⟩
            · exact ⟨r, by simp [State.link, Function.update, hrs, hfr], h0.2 hrs⟩
          intro u v ⟨d, hd⟩
          apply ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hfor1
          refine ⟨d, ?_⟩
          induction d generalizing u with
          | zero => exact hd
          | succ d ihd =>
            have h1 : anc s_a.father u (1 + d) = some v := by rwa [Nat.add_comm]
            rw [anc_add] at h1
            cases hfu : s_a.father u with
            | none => simp [anc, hfu] at h1
            | some u' =>
              simp [anc, hfu] at h1
              have hne_u : u ≠ p.1 := by intro h; subst h; rw [hfp1] at hfu; simp at hfu
              have hstep_u : (s_a.link p.1 p.2 k).father u = some u' := by
                simp [State.link, Function.update, hne_u, hfu]
              have hadd := anc_add (s_a.link p.1 p.2 k).father u 1 d
              rw [Nat.add_comm 1 d] at hadd
              rw [hadd]; simp only [anc, Option.bind_some, hstep_u]
              exact ihd u' h1
  -- Walk t = 0 .. σ.length building the restricted UNION sequence on Fin m
  have hsim : ∀ (t : ℕ) (ht : t ≤ σ.length),
      ∃ (s_t : State n) (c_pre c_suf : ℕ) (σ_m : List (Instr m)) (c_m : ℕ) (s_m : State m),
        Run tie' 0 (init n) (σ.take t) c_pre s_t ∧
        Run tie' t s_t (σ.drop t) c_suf s' ∧
        PartAgree s_t (runPart (σ.take t) (initPart n)) ∧
        (∀ ins ∈ σ_m, ins.isUnion = true) ∧
        σ_m.length = ((List.range t).filter (fun idx => stepComp idx = some aC)).length ∧
        Run tie 0 (init m) σ_m c_m s_m ∧
        UniqueNames s_m ∧
        (∀ x : Fin m, s_t.father (eC x).1 = (s_m.father x).map (fun y => (eC y).1)) ∧
        (∀ x : Fin m, s_t.count (eC x).1 = s_m.count x) := by
    intro t ht
    induction t with
    | zero =>
      refine ⟨init n, 0, c', [], 0, init m, RunWith.nil _ _, hrun', partAgree_init n,
        by simp, by simp, RunWith.nil _ _, fun _ _ _ _ h => h,
        fun _ => rfl, fun _ => rfl⟩
    | succ t iht =>
      obtain ⟨s_t, c_pre, c_suf, σ_m, c_m, s_m, hpre, hsuf, hagt, hσm_u, hσm_len, hrunm, hum,
        hfat_eq, hcnt_eq⟩ := iht (by omega)
      have hdrop : σ.drop t = σ[t] :: σ.drop (t + 1) := List.drop_eq_getElem_cons ht
      rw [hdrop] at hsuf
      cases hsuf with
      | @cons _ m_next _ s_next_raw _ _ _ c_step c_rest hstep hrest =>
        have htake_succ : σ.take (t + 1) = σ.take t ++ [σ[t]] := List.take_succ_eq_append_getElem ht
        cases hins : σ[t] with
        | find _ =>
          have := hσ (σ[t]) (List.getElem_mem ht)
          rw [hins] at this; simp [Instr.isUnion] at this
        | union i j k_name =>
          rw [hins] at hstep
          have hc_eq : c_step = 1 := by cases hstep; rfl
          have hm_eq : m_next = t + 1 := by cases hstep; rfl
          subst hc_eq; subst hm_eq
          have hpre_succ : Run tie' 0 (init n) (σ.take (t + 1)) (c_pre + 1) s_next_raw := by
            rw [htake_succ, hins]
            -- append one step
            clear hrest
            have h1 : ∀ {k₀ c1 : ℕ} {sa sb sc : State n} {l : List (Instr n)} {ins : Instr n},
                (∀ x ∈ l, x.isUnion = true) →
                Run tie' k₀ sa l c1 sb → Step true tie' (k₀ + l.length) sb ins 1 (k₀ + l.length + 1) sc →
                Run tie' k₀ sa (l ++ [ins]) (c1 + 1) sc := by
              intro k₀ c1 sa sb sc l ins hl hr hs
              induction hr with
              | nil => simpa using RunWith.cons hs (RunWith.nil _ _)
              | @cons m₀ m₁ sa' sb' sc' ins1 rest1 ca cb hs1 hr1 ih1 =>
                have hm1 : m₁ = m₀ + 1 := by
                  cases hs1 with
                  | find => have := hl _ (List.mem_cons_self ..); simp [Instr.isUnion] at this
                  | union => rfl
                have hs' : Step true tie' (m₀ + 1 + rest1.length) sc' ins 1 (m₀ + 1 + rest1.length + 1) sc := by
                  have hlen : m₀ + 1 + rest1.length = m₀ + (ins1 :: rest1).length := by simp; omega
                  rwa [hlen]
                rw [List.cons_append, Nat.add_assoc]
                exact RunWith.cons hs1 (ih1 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by rw [hm1]; exact hs'))
            have hlen : 0 + (σ.take t).length = t := by simp [List.length_take_of_le (Nat.le_of_lt ht)]
            exact h1 (fun x hx => hσ x (List.mem_of_mem_take hx)) hpre (by rw [hlen]; exact hstep)
          cases hstep with
          | union hri hrj hne hk =>
            rename_i ri rj
            set p := s_t.smallLarge ri rj (tie' t)
            set s_next := s_t.link p.1 p.2 k_name
            have hag_next : PartAgree s_next (runPart (σ.take (t + 1)) (initPart n)) :=
              run_union_partAgree (fun x hx => hσ x (List.mem_of_mem_take hx)) (partAgree_init n) hpre_succ
            -- Both ri and rj end up in the same final component (since they are merged in s_next!)
            have hdesc_s_next_to_s' : ∀ u v, IsDesc s_next.father u v → IsDesc s'.father u v :=
              hdesc_mono (fun x hx => hσ x (List.mem_of_mem_drop hx)) hag_next.forest hrest
            have hri_rj_same_comp : compId ri = compId rj := by
              have hfp1 : s_t.father p.1 = none := by
                dsimp only [p, State.smallLarge]; split_ifs <;> [exact hri.1; exact hrj.1; exact hri.1; exact hrj.1]
              have hfp2 : s_t.father p.2 = none := by
                dsimp only [p, State.smallLarge]; split_ifs <;> [exact hrj.1; exact hri.1; exact hrj.1; exact hri.1]
              have hpne : p.1 ≠ p.2 := by
                dsimp only [p, State.smallLarge]; split_ifs <;> [exact hne; exact hne.symm; exact hne; exact hne.symm]
              have hp12 : IsDesc s_next.father p.1 p.2 := ⟨1, by simp [anc, s_next, State.link, Function.update]⟩
              have hp12' : IsDesc s'.father p.1 p.2 := hdesc_s_next_to_s' p.1 p.2 hp12
              obtain ⟨rf, hfrf, hdf2⟩ := hag'.forest p.2
              have hdf1 : IsDesc s'.father p.1 rf := isDesc_trans hp12' hdf2
              have hm1 : p.1 ∈ P_final (s'.name rf) := by rw [hag'.setsMatch]; simp; exact ⟨rf, ⟨hfrf, rfl⟩, hdf1⟩
              have hm2 : p.2 ∈ P_final (s'.name rf) := by rw [hag'.setsMatch]; simp; exact ⟨rf, ⟨hfrf, rfl⟩, hdf2⟩
              have hc1 := hcompId_uniq p.1 (s'.name rf) hm1
              have hc2 := hcompId_uniq p.2 (s'.name rf) hm2
              have hp : (p.1 = ri ∧ p.2 = rj) ∨ (p.1 = rj ∧ p.2 = ri) := by
                dsimp only [p, State.smallLarge]; split_ifs <;> simp
              rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [← h1, ← h2, hc1, hc2]
              · rw [← h1, ← h2, hc1, hc2]
            -- Evaluate stepComp t = some (compId ri)
            have hstepComp_t : stepComp t = some (compId ri) := by
              have hri_mem : ri ∈ runPart (σ.take t) (initPart n) i := by
                rw [hagt.setsMatch i]; simp; exact ⟨ri, hri, ⟨0, rfl⟩⟩
              have hne_Pi : (runPart (σ.take t) (initPart n) i).Nonempty := ⟨ri, hri_mem⟩
              have hsc_eq : stepComp t = some (compId hne_Pi.choose) := by
                dsimp only [stepComp]
                refine (dif_pos ht).trans ?_
                rw [hins]
                exact dif_pos hne_Pi
              rw [hsc_eq]
              -- Every element v ∈ Pi has compId v = compId ri
              set v0 := hne_Pi.choose
              have hv : v0 ∈ runPart (σ.take t) (initPart n) i := hne_Pi.choose_spec
              rw [hagt.setsMatch i] at hv
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
              rcases hv with ⟨r0, hr0, hdv⟩
              have hr0_eq : r0 = ri := hagt.uniqueNames r0 ri hr0.1 hri.1 (hr0.2.trans hri.2.symm)
              subst r0
              have hdv' : IsDesc s'.father v0 ri := by
                have hfp1 : s_t.father p.1 = none := by
                  dsimp only [p, State.smallLarge]; split_ifs <;> [exact hri.1; exact hrj.1; exact hri.1; exact hrj.1]
                have hfp2 : s_t.father p.2 = none := by
                  dsimp only [p, State.smallLarge]; split_ifs <;> [exact hrj.1; exact hri.1; exact hrj.1; exact hri.1]
                have hpne : p.1 ≠ p.2 := by
                  dsimp only [p, State.smallLarge]; split_ifs <;> [exact hne; exact hne.symm; exact hne; exact hne.symm]
                have hdv_next : IsDesc s_next.father v0 ri ∨ IsDesc s_next.father v0 p.2 := by
                  have h0 := anc_link_of_root (k := k_name) hfp1 hfp2 hpne hri.1 hdv
                  by_cases hris : ri = p.1
                  · right; exact h0.1 hris
                  · left; exact h0.2 hris
                -- Even simpler: hdesc_mono from s_t to s' directly via hstep + hrest!
                exact hdesc_mono (fun x hx => hσ x (List.mem_of_mem_drop hx)) hagt.forest
                  (by rw [hdrop, hins]; exact RunWith.cons (Step.union hri hrj hne hk) hrest) _ _ hdv
              obtain ⟨rf, hfrf, hdri⟩ := hag'.forest ri
              have hdvf := isDesc_trans hdv' hdri
              have hm1 : v0 ∈ P_final (s'.name rf) := by rw [hag'.setsMatch]; simp; exact ⟨rf, ⟨hfrf, rfl⟩, hdvf⟩
              have hm2 : ri ∈ P_final (s'.name rf) := by rw [hag'.setsMatch]; simp; exact ⟨rf, ⟨hfrf, rfl⟩, hdri⟩
              rw [hcompId_uniq _ _ hm1, hcompId_uniq _ _ hm2]
            by_cases hinC : compId ri = aC
            · -- Both ri and rj are in C!
              have hri_C : ri ∈ C := by rw [hC_eq, ← hinC]; exact hcompId_mem ri
              have hrj_C : rj ∈ C := by rw [hC_eq, ← hinC, hri_rj_same_comp]; exact hcompId_mem rj
              let ri_m := eC.symm ⟨ri, hri_C⟩
              let rj_m := eC.symm ⟨rj, hrj_C⟩
              have heri : (eC ri_m).1 = ri := by simp [ri_m]
              have herj : (eC rj_m).1 = rj := by simp [rj_m]
              have hfri_m : s_m.father ri_m = none := by
                have := hfat_eq ri_m; rw [heri, hri.1] at this
                cases h : s_m.father ri_m with | none => rfl | some _ => simp [h] at this
              have hfrj_m : s_m.father rj_m = none := by
                have := hfat_eq rj_m; rw [herj, hrj.1] at this
                cases h : s_m.father rj_m with | none => rfl | some _ => simp [h] at this
              have hne_m : ri_m ≠ rj_m := fun h => hne (by rw [← heri, ← herj, h])
              have htie_eq : tie' t = tie σ_m.length := by
                dsimp only [tie', pos]
                rw [hstepComp_t, hinC, hσm_len]
              have hstep_m : Step true tie σ_m.length s_m
                  (.union (s_m.name ri_m) (s_m.name rj_m) (s_m.name ri_m)) 1 (σ_m.length + 1) _ :=
                Step.union ⟨hfri_m, rfl⟩ ⟨hfrj_m, rfl⟩ hne_m
                  (fun r hr => Or.inl (hum r ri_m hr.1 hfri_m hr.2))
              have hSL_m : s_m.smallLarge ri_m rj_m (tie σ_m.length) =
                  (eC.symm ⟨p.1, by
                    dsimp only [p, State.smallLarge]; split_ifs <;> assumption⟩,
                   eC.symm ⟨p.2, by
                    dsimp only [p, State.smallLarge]; split_ifs <;> assumption⟩) := by
                have hci := hcnt_eq ri_m; rw [heri] at hci
                have hcj := hcnt_eq rj_m; rw [herj] at hcj
                dsimp only [p, State.smallLarge]
                rw [← hci, ← hcj, ← htie_eq]
                split_ifs <;> rfl
              set s_m' := s_m.link (s_m.smallLarge ri_m rj_m (tie σ_m.length)).1
                (s_m.smallLarge ri_m rj_m (tie σ_m.length)).2 (s_m.name ri_m)
              have hrun_m' : Run tie 0 (init m)
                  (σ_m ++ [.union (s_m.name ri_m) (s_m.name rj_m) (s_m.name ri_m)]) (c_m + 1) s_m' := by
                have h1 : ∀ {k₀ c1 : ℕ} {sa sb sc : State m} {l : List (Instr m)} {ins : Instr m},
                    (∀ x ∈ l, x.isUnion = true) →
                    Run tie k₀ sa l c1 sb → Step true tie (k₀ + l.length) sb ins 1 (k₀ + l.length + 1) sc →
                    Run tie k₀ sa (l ++ [ins]) (c1 + 1) sc := by
                  intro k₀ c1 sa sb sc l ins hl hr hs
                  induction hr with
                  | nil => simpa using RunWith.cons hs (RunWith.nil _ _)
                  | @cons m₀ m₁ sa' sb' sc' ins1 rest1 ca cb hs1 hr1 ih1 =>
                    have hm1 : m₁ = m₀ + 1 := by
                      cases hs1 with
                      | find => have := hl _ (List.mem_cons_self ..); simp [Instr.isUnion] at this
                      | union => rfl
                    have hs' : Step true tie (m₀ + 1 + rest1.length) sc' ins 1 (m₀ + 1 + rest1.length + 1) sc := by
                      have hlen : m₀ + 1 + rest1.length = m₀ + (ins1 :: rest1).length := by simp; omega
                      rwa [hlen]
                    rw [List.cons_append, Nat.add_assoc]
                    exact RunWith.cons hs1 (ih1 (fun x hx => hl x (List.mem_cons_of_mem _ hx)) (by rw [hm1]; exact hs'))
                exact h1 hσm_u hrunm (by simpa [s_m'] using hstep_m)
              refine ⟨s_next, c_pre + 1, c_rest, σ_m ++ [.union (s_m.name ri_m) (s_m.name rj_m) (s_m.name ri_m)],
                c_m + 1, s_m', hpre_succ, hrest, hag_next, ?_, ?_, hrun_m',
                step_union_preserves_uniqueNames hum hstep_m, ?_, ?_⟩
              · intro x hx
                simp only [List.mem_append, List.mem_singleton] at hx
                rcases hx with h | rfl
                · exact hσm_u x h
                · rfl
              · rw [List.length_append, List.length_singleton, hσm_len, List.range_succ,
                  List.filter_append, List.length_append]
                simp [hstepComp_t, hinC]
              · intro x
                dsimp only [s_m']
                rw [hSL_m]
                simp only [s_next, State.link, Function.update]
                by_cases hx : x = eC.symm ⟨p.1, by dsimp only [p, State.smallLarge]; split_ifs <;> assumption⟩
                · subst hx; simp
                · have hne_x : (eC x).1 ≠ p.1 := by
                    intro h; apply hx
                    apply eC.injective; apply Subtype.ext; simp [h]
                  simp [hx, hne_x, hfat_eq x]
              · intro x
                dsimp only [s_m']
                rw [hSL_m]
                simp only [s_next, State.link, Function.update]
                by_cases hx : x = eC.symm ⟨p.2, by dsimp only [p, State.smallLarge]; split_ifs <;> assumption⟩
                · subst hx
                  have hc1 := hcnt_eq (eC.symm ⟨p.1, by dsimp only [p, State.smallLarge]; split_ifs <;> assumption⟩)
                  have hc2 := hcnt_eq (eC.symm ⟨p.2, by dsimp only [p, State.smallLarge]; split_ifs <;> assumption⟩)
                  simp at hc1 hc2 ⊢; omega
                · have hne_x : (eC x).1 ≠ p.2 := by
                    intro h; apply hx
                    apply eC.injective; apply Subtype.ext; simp [h]
                  simp [hx, hne_x, hcnt_eq x]
            · -- Neither ri nor rj is in C, so s_next agrees with s_t on C!
              have hri_notC : ri ∉ C := fun h => hinC (hcompId_uniq ri aC (hC_eq ▸ h))
              have hrj_notC : rj ∉ C := fun h => hinC (hri_rj_same_comp.trans (hcompId_uniq rj aC (hC_eq ▸ h)))
              have hp1_notC : p.1 ∉ C := by dsimp only [p, State.smallLarge]; split_ifs <;> assumption
              have hp2_notC : p.2 ∉ C := by dsimp only [p, State.smallLarge]; split_ifs <;> assumption
              refine ⟨s_next, c_pre + 1, _, σ_m, c_m, s_m, hpre_succ, hrest, hag_next, hσm_u, ?_,
                hrunm, hum, ?_, ?_⟩
              · rw [hσm_len, List.range_succ, List.filter_append, List.length_append]
                simp [hstepComp_t, hinC]
              · intro x
                have hne1 : (eC x).1 ≠ p.1 := fun h => hp1_notC (h ▸ (eC x).2)
                simp [s_next, State.link, Function.update, hne1, hfat_eq x]
              · intro x
                have hne2 : (eC x).1 ≠ p.2 := fun h => hp2_notC (h ▸ (eC x).2)
                simp [s_next, State.link, Function.update, hne2, hcnt_eq x]
  obtain ⟨s_end, _, _, σ_U, cost_U, s_U, _, hdrop_end, _, hσU_u, _, hrunU, _, hfatU, _⟩ :=
    hsim σ.length (le_refl _)
  rw [List.drop_length] at hdrop_end
  cases hdrop_end
  have hr'_mem : r' ∈ C := by simp [C, treeVerts]; exact ⟨0, rfl⟩
  let r_U := eC.symm ⟨r', hr'_mem⟩
  have hfrU : s_U.father r_U = none := by
    have hf := hfatU r_U; simp [r_U, hfr'] at hf
    cases h : s_U.father r_U with
    | none => rfl
    | some _ => rw [h] at hf; simp at hf
  have hdescU : ∀ v : Fin m, IsDesc s_U.father v r_U := by
    intro v
    have hvC : (eC v).1 ∈ C := (eC v).2
    simp only [C, treeVerts, Finset.mem_filter, Finset.mem_univ, true_and] at hvC
    rcases hvC with ⟨d, hd⟩
    refine ⟨d, ?_⟩
    induction d generalizing v with
    | zero =>
      simp only [anc, Option.some.injEq] at hd ⊢
      exact eC.injective (Subtype.ext (by dsimp only [r_U]; rw [Equiv.apply_symm_apply]; exact hd))
    | succ d ih =>
      have h1 : anc s'.father (eC v).1 (1 + d) = some r' := by rwa [Nat.add_comm]
      rw [anc_add] at h1
      have hfv := hfatU v
      cases h : s_U.father v with
      | none => rw [h] at hfv; simp [anc, hfv] at h1
      | some w =>
        rw [h] at hfv; simp only [anc, Option.bind_some, hfv, Option.map_some] at h1
        have hadd := anc_add s_U.father v 1 d
        rw [Nat.add_comm 1 d] at hadd
        rw [hadd]; simp only [anc, Option.bind_some, h]
        exact ih w h1
  have hlenU : σ_U.length = m - 1 := by
    have hrc := run_union_root_count hσU_u hrunU
    have hinit_rc : (Finset.univ.filter (fun v : Fin m => (init m).father v = none)).card = m := by
      simp [init]
    have hend_rc : (Finset.univ.filter (fun v : Fin m => s_U.father v = none)).card = 1 := by
      have hset : Finset.univ.filter (fun v : Fin m => s_U.father v = none) = {r_U} := by
        ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hfv; exact forest_root_unique hfv hfrU ⟨0, rfl⟩ (hdescU v)
        · rintro rfl; exact hfrU
      rw [hset, Finset.card_singleton]
    rw [hinit_rc, hend_rc] at hrc; omega
  let e_m : TVertex k → Fin m := fun x =>
    eC.symm ⟨e' x, by simp [C, treeVerts]; exact hedesc' x⟩
  have he_inj : Function.Injective e_m := by
    intro x y hxy
    have h1 := congrArg (fun z => (eC z).1) hxy
    simp [e_m] at h1
    exact heinj' h1
  have he_fat : ∀ x y : TVertex k, tFather x = some y → s_U.father (e_m x) = some (e_m y) := by
    intro x y hxy
    have hf := hfatU (e_m x)
    simp only [e_m, Equiv.apply_symm_apply, hefat' x y hxy] at hf
    cases h : s_U.father (e_m x) with
    | none => rw [h] at hf; simp at hf
    | some z =>
      rw [h] at hf
      simp only [Option.map_some, Option.some.injEq] at hf
      have hz : z = e_m y := eC.injective (Subtype.ext (by dsimp only [e_m]; rw [Equiv.apply_symm_apply]; exact hf.symm))
      rw [hz]
  have hcard_m : m ≤ 4 * (Finset.univ.filter (fun v : Fin m => ∃ x : TVertex k, IsTLeaf x ∧ e_m x = v)).card := by
    have hbij : (Finset.univ.filter (fun v : Fin n => ∃ x : TVertex k, IsTLeaf x ∧ e' x = v)).card =
        (Finset.univ.filter (fun v : Fin m => ∃ x : TVertex k, IsTLeaf x ∧ e_m x = v)).card := by
      refine Finset.card_bij (fun v hv => eC.symm ⟨v, ?_⟩) ?_ ?_ ?_
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        rcases hv with ⟨x, _, rfl⟩
        simp [C, treeVerts]; exact hedesc' x
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        rcases hv with ⟨x, hx, rfl⟩
        exact ⟨x, hx, rfl⟩
      · intro v1 hv1 v2 hv2 heq
        have := congrArg (fun z => (eC z).1) heq
        simpa using this
      · intro w hw
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
        rcases hw with ⟨x, hx, rfl⟩
        exact ⟨e' x, by simp; exact ⟨x, hx, rfl⟩, rfl⟩
    rw [← hbij]; exact hcard'
  exact ⟨m, hC_pos, σ_U, cost_U, s_U, r_U, e_m, hσU_u, hlenU, hrunU, hfrU, hdescU, he_inj, he_fat, hcard_m⟩

/-! ### Section 5: Interleaving sorted `PFSeq` with `σ_U` and cost lower bound -/

lemma step_union_inv {n : ℕ} {tie : ℕ → Bool} {m m' cost : ℕ}
    {s s' : State n} {i j k : Fin n}
    (hstep : Step true tie m s (.union i j k) cost m' s') :
    cost = 1 ∧ m' = m + 1 ∧
      ∃ ri rj : Fin n, s.IsSetRoot i ri ∧ s.IsSetRoot j rj ∧ ri ≠ rj ∧
        (∀ r : Fin n, s.IsSetRoot k r → r = ri ∨ r = rj) ∧
        s' = s.link (s.smallLarge ri rj (tie m)).1 (s.smallLarge ri rj (tie m)).2 k := by
  cases hstep with
  | union hri hrj hne hk =>
    rename_i ri rj
    exact ⟨rfl, rfl, ri, rj, hri, hrj, hne, hk, rfl⟩

lemma countUnions_cons_find {n : ℕ} (v : Fin n) (σ : List (Instr n)) :
    countUnions (.find v :: σ) = countUnions σ := by
  simp [countUnions, List.filter_cons, Instr.isUnion]

lemma countFinds_cons_find {n : ℕ} (v : Fin n) (σ : List (Instr n)) :
    countFinds (.find v :: σ) = countFinds σ + 1 := by
  simp [countFinds, List.filter_cons, Instr.isUnion]

lemma countUnions_cons_union {n : ℕ} (i j k : Fin n) (σ : List (Instr n)) :
    countUnions (.union i j k :: σ) = countUnions σ + 1 := by
  simp [countUnions, List.filter_cons, Instr.isUnion]

lemma countFinds_cons_union {n : ℕ} (i j k : Fin n) (σ : List (Instr n)) :
    countFinds (.union i j k :: σ) = countFinds σ := by
  simp [countFinds, List.filter_cons, Instr.isUnion]

lemma run_append_general {n : ℕ} {tie : ℕ → Bool} {m₁ m₂ c₁ c₂ : ℕ}
    {s₁ s₂ s₃ : State n} {σ₁ σ₂ : List (Instr n)}
    (h1 : Run tie m₁ s₁ σ₁ c₁ s₂)
    (hm : m₂ = m₁ + countUnions σ₁)
    (h2 : Run tie m₂ s₂ σ₂ c₂ s₃) :
    Run tie m₁ s₁ (σ₁ ++ σ₂) (c₁ + c₂) s₃ := by
  induction h1 generalizing m₂ with
  | nil m₀ s₀ =>
    have : m₂ = m₀ := by simpa [countUnions] using hm
    subst this; simpa using h2
  | @cons m₀ m' s s' s'' ins rest ca cb hstep hrest ih =>
    have hm' : m' = m₀ + (if ins.isUnion then 1 else 0) := by
      cases hstep <;> simp [Instr.isUnion]
    have hcu : countUnions (ins :: rest) = (if ins.isUnion then 1 else 0) + countUnions rest := by
      simp [countUnions, List.filter_cons]; split_ifs <;> simp <;> omega
    have hm2' : m₂ = m' + countUnions rest := by omega
    rw [List.cons_append, Nat.add_assoc]
    exact RunWith.cons hstep (ih hm2' h2)

lemma countUnions_append {n : ℕ} (σ₁ σ₂ : List (Instr n)) :
    countUnions (σ₁ ++ σ₂) = countUnions σ₁ + countUnions σ₂ := by
  simp [countUnions, List.filter_append]

lemma countFinds_append {n : ℕ} (σ₁ σ₂ : List (Instr n)) :
    countFinds (σ₁ ++ σ₂) = countFinds σ₁ + countFinds σ₂ := by
  simp [countFinds, List.filter_append]

lemma exists_rootPath_of_isDesc {n : ℕ} {f : Fin n → Option (Fin n)} {v r : Fin n}
    (hfr : f r = none) (hd : IsDesc f v r) :
    ∃ l : List (Fin n), IsRootPath f v l ∧ l.getLast? = some r ∧ 1 ≤ l.length := by
  rcases hd with ⟨d, hd⟩
  induction d generalizing v with
  | zero =>
    simp only [anc, Option.some.injEq] at hd; subst hd
    exact ⟨[v], IsRootPath.root hfr, rfl, le_refl 1⟩
  | succ d ih =>
    have h1 : anc f v (1 + d) = some r := by rwa [Nat.add_comm]
    rw [anc_add] at h1
    cases hfv : f v with
    | none => simp [anc, hfv] at h1
    | some w =>
      simp only [anc, Option.bind_some, hfv] at h1
      obtain ⟨l, hl, hlast, hlen⟩ := ih h1
      have hne : l ≠ [] := by intro h; rw [h] at hlen; simp at hlen
      refine ⟨v :: l, IsRootPath.step hfv hl, ?_, by simp⟩
      rw [List.getLast?_cons_of_ne_nil hne]; exact hlast

lemma run_dummy_finds {n : ℕ} (tie : ℕ → Bool) (m₀ : ℕ) (s : State n) (r : Fin n)
    (hfr : s.father r = none) (hreach : ∀ v : Fin n, IsDesc s.father v r)
    (v₀ : Fin n) (k : ℕ) :
    ∃ (cost : ℕ) (s' : State n),
      Run tie m₀ s (List.replicate k (Instr.find v₀)) cost s' ∧ k ≤ cost := by
  induction k generalizing s with
  | zero => exact ⟨0, s, RunWith.nil _ _, le_refl 0⟩
  | succ k ih =>
    obtain ⟨l, hl, hlast, hlen⟩ := exists_rootPath_of_isDesc hfr (hreach v₀)
    have hstep : Step true tie m₀ s (.find v₀) l.length m₀ (s.compress l r) :=
      Step.find hl hlast
    have hfr' : (s.compress l r).father r = none := by simp [State.compress, hfr]
    have hreach' : ∀ v : Fin n, IsDesc (s.compress l r).father v r := by
      intro v
      rcases hreach v with ⟨d, hd⟩
      induction d generalizing v with
      | zero => simp only [anc, Option.some.injEq] at hd; subst hd; exact ⟨0, rfl⟩
      | succ d ihd =>
        by_cases hcond : v ∈ l ∧ v ≠ r
        · exact ⟨1, by simp [anc, State.compress, hcond]⟩
        · have h1 : anc s.father v (1 + d) = some r := by rwa [Nat.add_comm]
          rw [anc_add] at h1
          cases hfv : s.father v with
          | none => simp [anc, hfv] at h1
          | some w =>
            simp only [anc, Option.bind_some, hfv] at h1
            have hstep' : (s.compress l r).father v = some w := by simp [State.compress, hcond, hfv]
            exact isDesc_trans ⟨1, hstep'⟩ (ihd w h1)
    obtain ⟨cost', s', hrun', hge⟩ := ih (s.compress l r) hfr' hreach'
    exact ⟨l.length + cost', s', RunWith.cons hstep hrun', by omega⟩

end SolTheorem45

theorem solution (tie : ℕ → Bool) (c : ℝ) :
    ∃ (n : ℕ) (σ : List (Instr n)), countUnions σ = n - 1 ∧ countFinds σ = n ∧
      ∃ (cost : ℕ) (s : State n), Run tie 0 (init n) σ cost s ∧ c * n < cost := by
  classical
  -- Choose C ≥ 1 with 4 * c < C
  let C : ℕ := max 1 (Nat.floor (max 0 (4 * c)) + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _)
  have hC_gt : 4 * c < (C : ℝ) := by
    have h1 : (Nat.floor (max 0 (4 * c)) : ℝ) + 1 ≤ (C : ℝ) := by
      exact_mod_cast le_max_right 1 (Nat.floor (max 0 (4 * c)) + 1)
    have h2 : max 0 (4 * c) < (Nat.floor (max 0 (4 * c)) : ℝ) + 1 :=
      Nat.lt_floor_add_one (max 0 (4 * c))
    linarith [le_max_right (0 : ℝ) (4 * c)]
  -- Step 1: get k and PFSeq C ord_T tFather on T(k) from lemma_4_5
  obtain ⟨k, ord_T, hordT_nd, hordT_leaf, hordT_seq⟩ := SolTheorem45.exists_tk_pfSeq C hC_pos
  -- Step 2: get single-tree UNION sequence σ_U of length m - 1 from lemma_4_4
  obtain ⟨m, hm_pos, σ_U, cost_U, s_U, r_U, e, hσU_u, hσU_len, hrunU, hfrU, hdescU,
    he_inj, he_fat, hm_le⟩ := SolTheorem45.extract_single_tree tie k
  -- Step 3: lift PFSeq C ord_T tFather to s_U.father along e
  have hord_m_seq : PFSeq C (ord_T.map e) s_U.father :=
    SolTheorem45.pfSeq_map_of_father_eq he_inj (w₀ := ⟨[], trivial⟩) rfl
      (fun z hz => by
        rcases z with ⟨lz, hlz⟩
        cases lz with
        | nil => exact absurd rfl hz
        | cons a t => dsimp only [tFather, Option.map]; exact he_fat ⟨a :: t, hlz⟩ ⟨t, hlz.2.2⟩ rfl)
      hordT_seq
  have hord_m_nd : (ord_T.map e).Nodup := hordT_nd.map he_inj
  have hord_m_card : (ord_T.map e).length =
      (Finset.univ.filter (fun v : Fin m => ∃ x : TVertex k, IsTLeaf x ∧ e x = v)).card := by
    rw [← List.toFinset_card_of_nodup hord_m_nd]
    congr 1
    ext v
    simp only [List.mem_toFinset, List.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, (hordT_leaf x).mpr hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, (hordT_leaf x).mp hx, rfl⟩
  have hm_le_ord : m ≤ 4 * (ord_T.map e).length := by rwa [hord_m_card]
  have hord_le_m : (ord_T.map e).length ≤ m := by
    rw [hord_m_card]
    exact (Finset.card_le_univ _).trans (by simp)
  -- Step 4: Extract trace states s_step t (0 ≤ t ≤ m - 1) and dieTime : Fin m → ℕ
  have htrace : ∀ t ≤ m - 1,
      ∃ (c1 c2 : ℕ) (s_t : State m),
        Run tie 0 (init m) (σ_U.take t) c1 s_t ∧
        Run tie t s_t (σ_U.drop t) c2 s_U := by
    intro t ht
    have hsplit : ∀ {k₀ c_ab : ℕ} {sa sb : State m} {l₁ l₂ : List (Instr m)},
        (∀ ins ∈ l₁, ins.isUnion = true) →
        Run tie k₀ sa (l₁ ++ l₂) c_ab sb →
        ∃ (c1 c2 : ℕ) (s_mid : State m),
          Run tie k₀ sa l₁ c1 s_mid ∧ Run tie (k₀ + l₁.length) s_mid l₂ c2 sb := by
      intro k₀ c_ab sa sb l₁ l₂ hl1 hrun
      induction l₁ generalizing k₀ sa c_ab with
      | nil => exact ⟨0, c_ab, sa, RunWith.nil _ _, by simpa using hrun⟩
      | cons ins rest ih =>
        cases hrun with
        | @cons _ m1 _ s1 _ _ _ c_step c_rest hstep hrest =>
          have hm1 : m1 = k₀ + 1 := by
            cases hstep with
            | find => have := hl1 _ (List.mem_cons_self ..); simp [Instr.isUnion] at this
            | union => rfl
          obtain ⟨c1, c2, smid, h1, h2⟩ := ih (fun x hx => hl1 x (List.mem_cons_of_mem _ hx))
            (by rw [hm1] at hrest; exact hrest)
          refine ⟨c_step + c1, c2, smid, RunWith.cons (by rw [← hm1]; exact hstep) h1, ?_⟩
          have hlen : k₀ + 1 + rest.length = k₀ + (ins :: rest).length := by simp; omega
          rwa [← hlen]
    have htake_u : ∀ x ∈ σ_U.take t, x.isUnion = true :=
      fun x hx => hσU_u x (List.mem_of_mem_take hx)
    have heq : σ_U.take t ++ σ_U.drop t = σ_U := List.take_append_drop t σ_U
    obtain ⟨c1, c2, s_t, h1, h2⟩ := hsplit htake_u (heq.symm ▸ hrunU)
    have hlen : (σ_U.take t).length = t := List.length_take_of_le (by omega)
    rw [Nat.zero_add, hlen] at h2
    exact ⟨c1, c2, s_t, h1, h2⟩
  -- Determinism of UNION runs so s_step t is uniquely determined
  have hdet : ∀ {k₀ c1 c2 : ℕ} {s s1 s2 : State m} {l : List (Instr m)},
      SolTheorem45.UniqueNames s → (∀ ins ∈ l, ins.isUnion = true) →
      Run tie k₀ s l c1 s1 → Run tie k₀ s l c2 s2 → c1 = c2 ∧ s1 = s2 := by
    intro k₀ c1 c2 s s1 s2 l hu hl h1 h2
    induction h1 generalizing c2 s2 with
    | nil => cases h2; exact ⟨rfl, rfl⟩
    | @cons m₀ m1 s sa s1 ins rest ca cb hs1 hr1 ih =>
      cases h2 with
      | @cons _ m2 _ sb _ _ _ ca2 cb2 hs2 hr2 =>
        cases ins with
        | find _ => have := hl _ (List.mem_cons_self ..); simp [Instr.isUnion] at this
        | union i j k =>
          obtain ⟨hca1, hm1, ri1, rj1, hri1, hrj1, _, _, hsa⟩ := SolTheorem45.step_union_inv hs1
          obtain ⟨hca2, hm2, ri2, rj2, hri2, hrj2, _, _, hsb⟩ := SolTheorem45.step_union_inv hs2
          have e1 := hu ri1 ri2 hri1.1 hri2.1 (hri1.2.trans hri2.2.symm)
          have e2 := hu rj1 rj2 hrj1.1 hrj2.1 (hrj1.2.trans hrj2.2.symm)
          subst e1; subst e2
          have hmid : sa = sb := hsa.trans hsb.symm
          have hm12 : m1 = m2 := hm1.trans hm2.symm
          subst hmid; subst hm12
          have hu' := SolTheorem45.step_union_preserves_uniqueNames hu hs1
          obtain ⟨hcb, hsfin⟩ := ih hu' (fun x hx => hl x (List.mem_cons_of_mem _ hx)) hr2
          exact ⟨by omega, hsfin⟩
  let s_step (t : ℕ) : State m :=
    if h : t ≤ m - 1 then Classical.choose (Classical.choose_spec (Classical.choose_spec (htrace t h)))
    else s_U
  have hs_step_spec : ∀ t (ht : t ≤ m - 1),
      ∃ c1 c2, Run tie 0 (init m) (σ_U.take t) c1 (s_step t) ∧
        Run tie t (s_step t) (σ_U.drop t) c2 s_U := by
    intro t ht
    simp only [s_step, dif_pos ht]
    exact ⟨Classical.choose (htrace t ht), Classical.choose (Classical.choose_spec (htrace t ht)),
      Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (htrace t ht)))⟩
  have hs_step_zero : s_step 0 = init m := by
    obtain ⟨c1, _, h1, _⟩ := hs_step_spec 0 (Nat.zero_le _)
    simp only [List.take_zero] at h1
    generalize hs0 : s_step 0 = s0 at h1
    cases h1; rfl
  have hs_step_end : s_step (m - 1) = s_U := by
    obtain ⟨_, c2, _, h2⟩ := hs_step_spec (m - 1) (le_refl _)
    have hdrop : σ_U.drop (m - 1) = [] := by rw [← hσU_len, List.drop_length]
    rw [hdrop] at h2
    generalize hse : s_step (m - 1) = se at h2
    cases h2; rfl
  have hs_step_trans : ∀ t (ht : t < m - 1),
      Step true tie t (s_step t) (σ_U[t]'(by omega)) 1 (t + 1) (s_step (t + 1)) := by
    intro t ht
    obtain ⟨c1, c2, h1, h2⟩ := hs_step_spec t (by omega)
    obtain ⟨c1', c2', h1', h2'⟩ := hs_step_spec (t + 1) (by omega)
    have hdrop : σ_U.drop t = σ_U[t]'(by omega) :: σ_U.drop (t + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at h2
    cases h2 with
    | @cons _ m1 _ s1 _ _ _ c_step c_rest hstep hrest =>
      cases hins : σ_U[t]'(by rw [hσU_len]; omega) with
      | find _ =>
        have := hσU_u _ (List.getElem_mem (by rw [hσU_len]; omega))
        rw [hins] at this; simp [Instr.isUnion] at this
      | union i j k =>
        have hstep' : Step true tie t (s_step t) (.union i j k) c_step m1 s1 := by rwa [hins] at hstep
        obtain ⟨hc1_eq, hm1, _⟩ := SolTheorem45.step_union_inv hstep'
        have htake_u : ∀ x ∈ σ_U.take t, x.isUnion = true :=
          fun x hx => hσU_u x (List.mem_of_mem_take hx)
        have htake_succ : σ_U.take (t + 1) = σ_U.take t ++ [σ_U[t]'(by rw [hσU_len]; omega)] :=
          List.take_succ_eq_append_getElem (by rw [hσU_len]; omega)
        have hrun_next : Run tie 0 (init m) (σ_U.take (t + 1)) (c1 + (c_step + 0)) s1 := by
          rw [htake_succ]
          refine SolTheorem45.run_append_general h1 ?_ (RunWith.cons hstep (RunWith.nil _ _))
          have : countUnions (σ_U.take t) = (σ_U.take t).length := by
            simp [countUnions, List.filter_eq_self.mpr htake_u]
          rw [this, List.length_take_of_le (by omega)]; omega
        obtain ⟨_, heq_s⟩ := hdet (fun _ _ _ _ h => h)
          (fun x hx => hσU_u x (List.mem_of_mem_take hx)) hrun_next h1'
        rw [← heq_s, ← hm1, ← hc1_eq]; exact hstep'
  -- Properties of father pointers across s_step t
  have hfat_step_mono : ∀ t (ht : t < m - 1) (x : Fin m),
      (s_step t).father x ≠ none → (s_step (t + 1)).father x = (s_step t).father x := by
    intro t ht x hx
    have hs := hs_step_trans t ht
    cases h : σ_U[t]'(by rw [hσU_len]; omega) with
    | find _ => have := hσU_u _ (List.getElem_mem (by rw [hσU_len]; omega)); rw [h] at this; simp [Instr.isUnion] at this
    | union i j k =>
      rw [h] at hs
      obtain ⟨_, _, ri, rj, hri, hrj, _, _, hs_eq⟩ := SolTheorem45.step_union_inv hs
      set p := (s_step t).smallLarge ri rj (tie t)
      have hfp1 : (s_step t).father p.1 = none := by
        dsimp only [p, State.smallLarge]; split_ifs <;> [exact hri.1; exact hrj.1; exact hri.1; exact hrj.1]
      have hne : x ≠ p.1 := fun heq => hx (heq ▸ hfp1)
      rw [hs_eq]
      simp [State.link, Function.update, hne]
  have hfat_ge : ∀ t₁ t₂ (h12 : t₁ ≤ t₂) (h2 : t₂ ≤ m - 1) (x : Fin m),
      (s_step t₁).father x ≠ none → (s_step t₂).father x = (s_step t₁).father x := by
    intro t₁ t₂ h12 h2 x hx
    induction t₂, h12 using Nat.le_induction with
    | base => rfl
    | succ t h1t ih =>
      have hprev := ih (by omega)
      rw [hfat_step_mono t (by omega) x (hprev ▸ hx), hprev]
  -- Define dieTime x: first t ≤ m - 1 where x ceases to be a root (or m - 1 for r_U)
  have hdie_ex : ∀ x : Fin m, ∃ t : ℕ, t = m - 1 ∨ (t < m - 1 ∧ (s_step (t + 1)).father x ≠ none) :=
    fun _ => ⟨m - 1, Or.inl rfl⟩
  let dieTime : Fin m → ℕ := fun x => Nat.find (hdie_ex x)
  have hdie_le : ∀ x : Fin m, dieTime x ≤ m - 1 := fun x => Nat.find_min' (hdie_ex x) (Or.inl rfl)
  have hdie_root_iff : ∀ t ≤ m - 1, ∀ x : Fin m, (s_step t).father x = none ↔ t ≤ dieTime x := by
    intro t ht x
    constructor
    · intro hnone
      by_contra hgt
      have hlt : dieTime x < t := by omega
      have hspec := Nat.find_spec (hdie_ex x)
      change dieTime x = m - 1 ∨ (dieTime x < m - 1 ∧ (s_step (dieTime x + 1)).father x ≠ none) at hspec
      rcases hspec with h_end | ⟨h_lt, h_ne⟩
      · omega
      · have := hfat_ge (dieTime x + 1) t (by omega) ht x h_ne
        rw [hnone] at this; exact h_ne this.symm
    · intro hle
      cases t with
      | zero => rw [hs_step_zero]; rfl
      | succ t' =>
        by_contra hne
        have hmin := Nat.find_min (hdie_ex x) (m := t') (by dsimp only [dieTime] at hle; omega)
        exact hmin (Or.inr ⟨by omega, hne⟩)
  have hdie_father_eq : ∀ t ≤ m - 1, ∀ x : Fin m,
      dieTime x < t → (s_step t).father x = s_U.father x := by
    intro t ht x hlt
    have hne : (s_step t).father x ≠ none := by
      intro h; have := (hdie_root_iff t ht x).mp h; omega
    rw [← hs_step_end]
    exact (hfat_ge t (m - 1) ht (le_refl _) x hne).symm
  have hdie_step_mono : ∀ x y : Fin m, s_U.father x = some y → dieTime x < dieTime y := by
    intro x y hxy
    have hx_ne : s_U.father x ≠ none := by rw [hxy]; simp
    have hxd_lt : dieTime x < m - 1 := by
      have hle := hdie_le x
      by_contra hge
      have heq : dieTime x = m - 1 := by omega
      have := (hdie_root_iff (m - 1) (le_refl _) x).mpr (le_of_eq heq.symm)
      rw [hs_step_end] at this; exact hx_ne this
    -- At step t = dieTime x, x transitions from none to some y, while y is still a root!
    set t := dieTime x
    have htx_none : (s_step t).father x = none := (hdie_root_iff t (by omega) x).mpr (le_refl _)
    have htx1_eq : (s_step (t + 1)).father x = some y := by
      rw [hdie_father_eq (t + 1) (by omega) x (Nat.lt_succ_self _), hxy]
    have hs := hs_step_trans t hxd_lt
    cases h : σ_U[t]'(by rw [hσU_len]; omega) with
    | find _ => have := hσU_u _ (List.getElem_mem (by rw [hσU_len]; omega)); rw [h] at this; simp [Instr.isUnion] at this
    | union i j k =>
      rw [h] at hs
      obtain ⟨_, _, ri, rj, hri, hrj, hne, _, hs_eq⟩ := SolTheorem45.step_union_inv hs
      set p := (s_step t).smallLarge ri rj (tie t)
      have hfp2 : (s_step t).father p.2 = none := by
        dsimp only [p, State.smallLarge]; split_ifs <;> [exact hrj.1; exact hri.1; exact hrj.1; exact hri.1]
      have hpne : p.1 ≠ p.2 := by
        dsimp only [p, State.smallLarge]; split_ifs <;> [exact hne; exact hne.symm; exact hne; exact hne.symm]
      have hxp1 : x = p.1 := by
        by_contra hne_x
        have : (s_step (t + 1)).father x = (s_step t).father x := by
          rw [hs_eq]; simp [State.link, Function.update, hne_x]
        rw [htx_none, htx1_eq] at this; simp at this
      have hyp2 : y = p.2 := by
        have : (s_step (t + 1)).father x = some p.2 := by
          rw [hs_eq]; simp [State.link, Function.update, hxp1]
        rw [htx1_eq] at this; exact Option.some.inj this
      have hty1_none : (s_step (t + 1)).father y = none := by
        rw [hs_eq]; simp [State.link, Function.update, hyp2, hpne.symm, hfp2]
      have := (hdie_root_iff (t + 1) (by omega) y).mp hty1_none
      omega
  have hdie_proper : ∀ x y : Fin m, IsProperDesc s_U.father x y → dieTime x < dieTime y := by
    intro x y ⟨d, hd, hanc⟩
    induction d generalizing x with
    | zero => omega
    | succ d ih =>
      have h1 : anc s_U.father x (1 + d) = some y := by rwa [Nat.add_comm]
      rw [SolTheorem45.anc_add] at h1
      cases hfx : s_U.father x with
      | none => simp [anc, hfx] at h1
      | some z =>
        simp only [anc, Option.bind_some, hfx] at h1
        have hxz := hdie_step_mono x z hfx
        cases d with
        | zero =>
          simp only [anc, Option.some.injEq] at h1; subst h1; exact hxz
        | succ d' =>
          exact lt_trans hxz (ih z (Nat.succ_pos _) h1)
  -- Step 5: Sort ord_T.map e by dieTime using Commutation + Bubble Sort!
  obtain ⟨ord', hord'_nd, hord'_len, hord'_seq, hord'_pw⟩ :=
    SolTheorem45.pfSeq_sort_by_dieTime C dieTime hdie_proper hord_m_nd hord_m_seq
  -- Step 6: Interleave σ_U and ord' by sweeping d = 0 .. m - 1!
  have hr_die : dieTime r_U = m - 1 := by
    have hle := hdie_le r_U
    have hge := (hdie_root_iff (m - 1) (le_refl _) r_U).mp (by rw [hs_step_end]; exact hfrU)
    omega
  have hdie_lt_of_ne : ∀ x : Fin m, x ≠ r_U → dieTime x < m - 1 := by
    intro x hne
    have hle := hdie_le x
    by_contra hge
    have heq : dieTime x = m - 1 := by omega
    have hfx : s_U.father x = none := by
      rw [← hs_step_end]; exact (hdie_root_iff (m - 1) (le_refl _) x).mpr (by omega)
    exact hne (SolTheorem45.forest_root_unique hfx hfrU ⟨0, rfl⟩ (hdescU x))
  have hinterleave : ∀ (fuel : ℕ) (d : ℕ) (hd : d ≤ m - 1) (rem : List (Fin m))
      (f_cur : Fin m → Option (Fin m)) (s_cur : State m),
      (m - 1 - d) + rem.length ≤ fuel →
      (∀ a b, IsProperDesc f_cur a b → IsProperDesc s_U.father a b) →
      (∀ v : Fin m, IsDesc f_cur v r_U) →
      f_cur r_U = none →
      (∀ x, dieTime x ≥ d → f_cur x = s_U.father x) →
      s_cur.count = (s_step d).count →
      s_cur.name = (s_step d).name →
      (∀ x, s_cur.father x = if dieTime x < d then f_cur x else none) →
      PFSeq C rem f_cur →
      (SolTheorem45.targetTimes C dieTime rem f_cur).Pairwise (· ≤ ·) →
      (∀ t ∈ SolTheorem45.targetTimes C dieTime rem f_cur, d ≤ t) →
      ∃ (σ_rem : List (Instr m)) (c_rem : ℕ) (s_fin : State m),
        countUnions σ_rem = (m - 1) - d ∧
        countFinds σ_rem = rem.length ∧
        Run tie d s_cur σ_rem c_rem s_fin ∧
        s_fin.father r_U = none ∧
        (∀ v : Fin m, IsDesc s_fin.father v r_U) ∧
        (C + 1) * rem.length + ((m - 1) - d) ≤ c_rem := by
    intro fuel
    induction fuel with
    | zero =>
      intro d hd rem f_cur s_cur hfuel _ hreach hfr_cur _ _ _ hfat _ _ _
      have hd_eq : d = m - 1 := by omega
      have hrem_nil : rem = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hd_eq; subst hrem_nil
      have hs_eq_f : s_cur.father = f_cur := by
        funext x
        rw [hfat x]
        by_cases hx : x = r_U
        · subst hx; rw [if_neg (by omega), hfr_cur]
        · rw [if_pos (hdie_lt_of_ne x hx)]
      refine ⟨[], 0, s_cur, by simp [countUnions], by simp [countFinds], RunWith.nil _ _,
        by rw [hs_eq_f]; exact hfr_cur, by rw [hs_eq_f]; exact hreach, by simp⟩
    | succ fuel ih =>
      intro d hd rem f_cur s_cur hfuel hprop_le hreach hfr_cur hf_ge hcnt hnm hfat hseq hpw hge_d
      by_cases hdone : d = m - 1 ∧ rem = []
      · rcases hdone with ⟨rfl, rfl⟩
        have hs_eq_f : s_cur.father = f_cur := by
          funext x
          rw [hfat x]
          by_cases hx : x = r_U
          · subst hx; rw [if_neg (by omega), hfr_cur]
          · rw [if_pos (hdie_lt_of_ne x hx)]
        refine ⟨[], 0, s_cur, by simp [countUnions], by simp [countFinds], RunWith.nil _ _,
          by rw [hs_eq_f]; exact hfr_cur, by rw [hs_eq_f]; exact hreach, by simp⟩
      · -- Either rem = v :: rest with target dieTime = d, or d < m - 1 with all targets ≥ d + 1
        have hcase : (∃ v rest w, rem = v :: rest ∧ anc f_cur v C = some w ∧ dieTime w = d) ∨
            (d < m - 1 ∧ ∀ t ∈ SolTheorem45.targetTimes C dieTime rem f_cur, d + 1 ≤ t) := by
          cases rem with
          | nil =>
            have hd_ne : d ≠ m - 1 := fun heq => hdone ⟨heq, rfl⟩
            right; exact ⟨by omega, by simp [SolTheorem45.targetTimes]⟩
          | cons v rest =>
            rcases hseq with ⟨hv_some, _⟩
            cases hw : anc f_cur v C with
            | none => rw [hw] at hv_some; simp at hv_some
            | some w =>
              have hdw_ge : d ≤ dieTime w :=
                hge_d (dieTime w) (by simp [SolTheorem45.targetTimes, hw])
              by_cases hdw_eq : dieTime w = d
              · left; exact ⟨v, rest, w, rfl, hw, hdw_eq⟩
              · right
                have hdw_gt : d + 1 ≤ dieTime w := by omega
                have hd_lt : d < m - 1 := by have := hdie_le w; omega
                refine ⟨hd_lt, ?_⟩
                intro t ht
                simp only [SolTheorem45.targetTimes, hw, List.mem_cons] at ht
                rcases ht with rfl | ht'
                · exact hdw_gt
                · rw [SolTheorem45.targetTimes, hw, List.pairwise_cons] at hpw
                  exact le_trans hdw_gt (hpw.1 t ht')
        rcases hcase with ⟨v, rest, w, rfl, hw, hdw_eq⟩ | ⟨hd_lt, hall_ge⟩
        · -- Case A: execute FIND(v) of length C + 1 with root w!
          have hv_some : (anc f_cur v C).isSome := by rw [hw]; rfl
          have hdie_path : ∀ j < C, ∀ u : Fin m, anc f_cur v j = some u → dieTime u < d := by
            intro j hj u hu
            have hadd := SolTheorem45.anc_add f_cur v j (C - j)
            have hsum : j + (C - j) = C := by omega
            rw [hsum, hw, hu] at hadd
            have hpd : IsProperDesc f_cur u w := ⟨C - j, by omega, by simpa using hadd.symm⟩
            rw [← hdw_eq]
            exact hdie_proper u w (hprop_le u w hpd)
          -- Build root path `l` of length C + 1 from v to w in s_cur.father
          have hpath_ex : ∀ j ≤ C, ∀ u : Fin m, anc f_cur v j = some u →
              ∃ l : List (Fin m), IsRootPath s_cur.father u l ∧ l.getLast? = some w ∧
                l.length = C - j + 1 ∧
                (∀ z : Fin m, z ∈ l ↔ ∃ t, j ≤ t ∧ t ≤ C ∧ anc f_cur v t = some z) := by
            intro j hj
            -- Induct on `C - j`
            have hmain : ∀ (rem_d : ℕ) (j : ℕ), j + rem_d = C → ∀ u : Fin m, anc f_cur v j = some u →
                ∃ l : List (Fin m), IsRootPath s_cur.father u l ∧ l.getLast? = some w ∧
                  l.length = rem_d + 1 ∧
                  (∀ z : Fin m, z ∈ l ↔ ∃ t, j ≤ t ∧ t ≤ C ∧ anc f_cur v t = some z) := by
              intro rem_d
              induction rem_d with
              | zero =>
                intro j hj u hu
                have hjC : j = C := by omega
                subst hjC
                have huw : u = w := Option.some.inj (hu.symm.trans hw)
                subst u
                have hfw_none : s_cur.father w = none := by rw [hfat w, if_neg (by omega)]
                refine ⟨[w], IsRootPath.root hfw_none, rfl, rfl, ?_⟩
                intro z
                simp only [List.mem_singleton]
                constructor
                · rintro rfl; exact ⟨C, le_refl _, le_refl _, hw⟩
                · rintro ⟨t, h1, h2, ht⟩
                  have : t = C := by omega
                  subst this; exact Option.some.inj (ht.symm.trans hw)
              | succ rem_d ih_d =>
                intro j hj u hu
                have hjlt : j < C := by omega
                have hdu : dieTime u < d := hdie_path j hjlt u hu
                have hstep_some : (anc f_cur v (j + 1)).isSome := by
                  cases h : anc f_cur v (j + 1) with
                  | some _ => rfl
                  | none =>
                    have h1 := SolTheorem45.anc_none_of_none h rem_d
                    have hsum : j + 1 + rem_d = C := by omega
                    rw [hsum, hw] at h1; simp at h1
                cases hnext : anc f_cur v (j + 1) with
                | none => rw [hnext] at hstep_some; simp at hstep_some
                | some u' =>
                  have hfu : f_cur u = some u' := by
                    have : anc f_cur v (j + 1) = (anc f_cur v j).bind f_cur := rfl
                    rw [hu, hnext] at this; exact this.symm
                  have hsu : s_cur.father u = some u' := by rw [hfat u, if_pos hdu, hfu]
                  obtain ⟨l', hl', hlast', hlen', hmem'⟩ := ih_d (j + 1) (by omega) u' hnext
                  have hl'_ne : l' ≠ [] := by intro h; rw [h] at hlen'; simp at hlen'
                  refine ⟨u :: l', IsRootPath.step hsu hl',
                    by rw [List.getLast?_cons_of_ne_nil hl'_ne]; exact hlast',
                    by simp [hlen'], ?_⟩
                  intro z
                  simp only [List.mem_cons, hmem']
                  constructor
                  · rintro (rfl | ⟨t, h1, h2, ht⟩)
                    · exact ⟨j, le_refl _, by omega, hu⟩
                    · exact ⟨t, by omega, h2, ht⟩
                  · rintro ⟨t, h1, h2, ht⟩
                    by_cases htj : t = j
                    · left; subst htj; exact Option.some.inj (ht.symm.trans hu)
                    · right; exact ⟨t, by omega, h2, ht⟩
            exact fun u hu => hmain (C - j) j (by omega) u hu
          obtain ⟨l, hl, hlast, hlen, hmem⟩ := hpath_ex 0 (Nat.zero_le C) v rfl
          have hlen_eq : l.length = C + 1 := by simpa using hlen
          have hstep_find : Step true tie d s_cur (.find v) (C + 1) d (s_cur.compress l w) := by
            rw [← hlen_eq]; exact Step.find hl hlast
          set f_cur' := pf f_cur v C
          set s_cur' := s_cur.compress l w
          have hprop_le' : ∀ a b, IsProperDesc f_cur' a b → IsProperDesc s_U.father a b :=
            fun a b h => hprop_le a b (SolTheorem45.isProperDesc_of_pf h)
          have hreach' : ∀ x : Fin m, IsDesc f_cur' x r_U :=
            fun x => SolTheorem45.isDesc_pf_root hfr_cur hv_some x (hreach x)
          have hfr_cur' : f_cur' r_U = none := SolTheorem45.pf_root_none hfr_cur hv_some
          have hf_ge' : ∀ x, dieTime x ≥ d → f_cur' x = s_U.father x := by
            intro x hx
            simp only [f_cur', pf]
            rw [if_neg]
            · exact hf_ge x hx
            · rintro ⟨j, hj, hjx⟩
              have := hdie_path j (by omega) x hjx; omega
          have hfat' : ∀ x, s_cur'.father x = if dieTime x < d then f_cur' x else none := by
            intro x
            by_cases hxd : dieTime x < d
            · rw [if_pos hxd]
              have hx_ne_w : x ≠ w := fun h => by rw [h, hdw_eq] at hxd; omega
              simp only [s_cur', State.compress, f_cur', pf]
              by_cases hmemx : x ∈ l
              · rw [if_pos ⟨hmemx, hx_ne_w⟩]
                obtain ⟨t, _, htC, htx⟩ := (hmem x).mp hmemx
                have ht_lt : t < C := by
                  by_contra hge
                  have htC' : t = C := by omega
                  subst htC'
                  exact hx_ne_w (Option.some.inj (htx.symm.trans hw))
                by_cases ht1 : t + 1 < C
                · rw [if_pos ⟨t, ht1, htx⟩, hw]
                · have htC1 : t + 1 = C := by omega
                  have hfxw : f_cur x = some w := by
                    have : anc f_cur v (t + 1) = (anc f_cur v t).bind f_cur := rfl
                    rw [htC1, hw, htx] at this; exact this.symm
                  split_ifs with hcond
                  · rw [hw]
                  · exact hfxw.symm
              · rw [if_neg (fun h => hmemx h.1), hfat x, if_pos hxd]
                rw [if_neg]
                rintro ⟨j, hj, hjx⟩
                exact hmemx ((hmem x).mpr ⟨j, Nat.zero_le _, by omega, hjx⟩)
            · rw [if_neg hxd]
              simp only [s_cur', State.compress]
              rw [if_neg]
              · rw [hfat x, if_neg hxd]
              · rintro ⟨hmemx, hx_ne_w⟩
                obtain ⟨t, _, htC, htx⟩ := (hmem x).mp hmemx
                by_cases ht_lt : t < C
                · exact hxd (hdie_path t ht_lt x htx)
                · have htC' : t = C := by omega
                  subst htC'
                  exact hx_ne_w (Option.some.inj (htx.symm.trans hw))
          have hpw' : (SolTheorem45.targetTimes C dieTime rest f_cur').Pairwise (· ≤ ·) := by
            rw [SolTheorem45.targetTimes, hw, List.pairwise_cons] at hpw
            exact hpw.2
          have hge_d' : ∀ t ∈ SolTheorem45.targetTimes C dieTime rest f_cur', d ≤ t := by
            intro t ht
            exact hge_d t (by simp only [SolTheorem45.targetTimes, hw, List.mem_cons]; exact Or.inr ht)
          obtain ⟨σ_rest, c_rest, s_fin, hcu, hcf, hrun_rest, hfr_fin, hreach_fin, hcost_rest⟩ :=
            ih d hd rest f_cur' s_cur' (by simp at hfuel; omega) hprop_le' hreach' hfr_cur'
              hf_ge' hcnt hnm hfat' hseq.2 hpw' hge_d'
          refine ⟨.find v :: σ_rest, (C + 1) + c_rest, s_fin, ?_, ?_,
            RunWith.cons hstep_find hrun_rest, hfr_fin, hreach_fin, ?_⟩
          · rw [SolTheorem45.countUnions_cons_find, hcu]
          · rw [SolTheorem45.countFinds_cons_find, hcf]; simp
          · simp only [List.length_cons]; nlinarith
        · -- Case B: execute UNION σ_U[d] advancing d → d + 1!
          have hs_trans := hs_step_trans d hd_lt
          have hroot_iff_cur : ∀ x : Fin m, s_cur.father x = none ↔ (s_step d).father x = none := by
            intro x
            rw [hfat x, hdie_root_iff d hd x]
            by_cases hlt : dieTime x < d
            · rw [if_pos hlt]
              have hne_r : x ≠ r_U := fun h => by rw [h, hr_die] at hlt; omega
              have hfx_ne : f_cur x ≠ none := by
                intro hnone
                rcases hreach x with ⟨e, he⟩
                cases e with
                | zero => simp only [anc, Option.some.injEq] at he; exact hne_r he
                | succ e' =>
                  have h1 : anc f_cur x (1 + e') = some r_U := by rwa [Nat.add_comm]
                  rw [SolTheorem45.anc_add] at h1; simp [anc, hnone] at h1
              constructor
              · intro h; exact absurd h hfx_ne
              · intro h; omega
            · rw [if_neg hlt]
              exact ⟨fun _ => by omega, fun _ => rfl⟩
          cases hins : σ_U[d]'(by rw [hσU_len]; omega) with
          | find _ =>
            have := hσU_u _ (List.getElem_mem (by rw [hσU_len]; omega))
            rw [hins] at this; simp [Instr.isUnion] at this
          | union i j k_name =>
            rw [hins] at hs_trans
            obtain ⟨_, _, ri, rj, hri, hrj, hne, hk, hs_eq⟩ := SolTheorem45.step_union_inv hs_trans
            have hri_cur : s_cur.IsSetRoot i ri :=
              ⟨(hroot_iff_cur ri).mpr hri.1, hnm ▸ hri.2⟩
            have hrj_cur : s_cur.IsSetRoot j rj :=
              ⟨(hroot_iff_cur rj).mpr hrj.1, hnm ▸ hrj.2⟩
            have hk_cur : ∀ r : Fin m, s_cur.IsSetRoot k_name r → r = ri ∨ r = rj :=
              fun r hr => hk r ⟨(hroot_iff_cur r).mp hr.1, hnm.symm ▸ hr.2⟩
            have hstep_u : Step true tie d s_cur (.union i j k_name) 1 (d + 1) _ :=
              Step.union hri_cur hrj_cur hne hk_cur
            set p := (s_step d).smallLarge ri rj (tie d)
            have hSL_eq : s_cur.smallLarge ri rj (tie d) = p := by
              simp only [p, State.smallLarge, hcnt]
            set s_cur' := s_cur.link p.1 p.2 k_name
            have hcnt' : s_cur'.count = (s_step (d + 1)).count := by
              funext x; rw [hs_eq]; simp [s_cur', State.link, Function.update, hcnt]
            have hnm' : s_cur'.name = (s_step (d + 1)).name := by
              funext x; rw [hs_eq]; simp [s_cur', State.link, Function.update, hnm]
            have hfp1 : (s_step d).father p.1 = none := by
              dsimp only [p, State.smallLarge]; split_ifs <;> [exact hri.1; exact hrj.1; exact hri.1; exact hrj.1]
            have hdie_p1 : dieTime p.1 = d := by
              have hge := (hdie_root_iff d hd p.1).mp hfp1
              have hne1 : (s_step (d + 1)).father p.1 ≠ none := by
                rw [hs_eq]; simp [State.link, Function.update]
              have hlt1 : dieTime p.1 < d + 1 := by
                by_contra hge1
                exact hne1 ((hdie_root_iff (d + 1) (by omega) p.1).mpr (by omega))
              omega
            have hfat' : ∀ x, s_cur'.father x = if dieTime x < d + 1 then f_cur x else none := by
              intro x
              by_cases hxp1 : x = p.1
              · subst hxp1
                rw [if_pos (by omega)]
                simp only [s_cur', State.link, Function.update_self]
                have h1 : (s_step (d + 1)).father p.1 = some p.2 := by
                  rw [hs_eq]; simp [State.link, Function.update]
                have h2 := hdie_father_eq (d + 1) (by omega) p.1 (by omega)
                have h3 := hf_ge p.1 (by omega)
                rw [h3, ← h2, h1]
              · have hdie_ne : dieTime x ≠ d := by
                  intro heq
                  have hfx_d : (s_step d).father x = none := (hdie_root_iff d hd x).mpr (by omega)
                  have hfx_d1 : (s_step (d + 1)).father x = none := by
                    rw [hs_eq]; simp [State.link, Function.update, hxp1, hfx_d]
                  have := (hdie_root_iff (d + 1) (by omega) x).mp hfx_d1
                  omega
                simp only [s_cur', State.link, Function.update_of_ne hxp1, hfat x]
                by_cases hlt : dieTime x < d
                · rw [if_pos hlt, if_pos (by omega)]
                · rw [if_neg hlt, if_neg (by omega)]
            have hf_ge' : ∀ x, dieTime x ≥ d + 1 → f_cur x = s_U.father x :=
              fun x hx => hf_ge x (by omega)
            obtain ⟨σ_rest, c_rest, s_fin, hcu, hcf, hrun_rest, hfr_fin, hreach_fin, hcost_rest⟩ :=
              ih (d + 1) (by omega) rem f_cur s_cur' (by omega) hprop_le hreach hfr_cur
                hf_ge' hcnt' hnm' hfat' hseq hpw hall_ge
            refine ⟨.union i j k_name :: σ_rest, 1 + c_rest, s_fin, ?_, ?_,
              RunWith.cons (by simpa [s_cur', hSL_eq] using hstep_u) hrun_rest,
              hfr_fin, hreach_fin, ?_⟩
            · rw [SolTheorem45.countUnions_cons_union, hcu]; omega
            · rw [SolTheorem45.countFinds_cons_union, hcf]
            · omega
  -- Apply hinterleave at d = 0, rem = ord', f_cur = s_U.father, s_cur = init m!
  obtain ⟨σ_main, c_main, s_main, hcu_main, hcf_main, hrun_main, hfr_main, hreach_main, hcost_main⟩ :=
    hinterleave ((m - 1) + ord'.length) 0 (Nat.zero_le _) ord' s_U.father (init m)
      (by omega) (fun _ _ h => h) hdescU hfrU (fun _ _ => rfl)
      (by rw [hs_step_zero]) (by rw [hs_step_zero])
      (fun x => by simp [init]) hord'_seq hord'_pw (fun _ _ => Nat.zero_le _)
  -- Step 7: Append (m - ord'.length) dummy FIND(0) instructions to reach countFinds = m
  have hord'_le_m : ord'.length ≤ m := by rw [hord'_len]; exact hord_le_m
  obtain ⟨c_dum, s_fin, hrun_dum, hcost_dum⟩ :=
    SolTheorem45.run_dummy_finds tie (m - 1) s_main r_U hfr_main hreach_main ⟨0, hm_pos⟩ (m - ord'.length)
  let σ_full := σ_main ++ List.replicate (m - ord'.length) (.find ⟨0, hm_pos⟩)
  have hrun_full : Run tie 0 (init m) σ_full (c_main + c_dum) s_fin :=
    SolTheorem45.run_append_general hrun_main (by omega) hrun_dum
  have hcu_full : countUnions σ_full = m - 1 := by
    rw [SolTheorem45.countUnions_append, hcu_main]
    have : countUnions (List.replicate (m - ord'.length) (.find ⟨0, hm_pos⟩)) = 0 := by
      simp [countUnions, List.filter_replicate, Instr.isUnion]
    omega
  have hcf_full : countFinds σ_full = m := by
    rw [SolTheorem45.countFinds_append, hcf_main]
    have : countFinds (List.replicate (m - ord'.length) (.find ⟨0, hm_pos⟩)) = m - ord'.length := by
      simp [countFinds, List.filter_replicate, Instr.isUnion]
    omega
  refine ⟨m, σ_full, hcu_full, hcf_full, c_main + c_dum, s_fin, hrun_full, ?_⟩
  -- Cost bound: 4 * (c_main + c_dum) ≥ 4 * C * ord'.length ≥ C * m > 4 * c * m!
  have hnat_cost : C * m ≤ 4 * (c_main + c_dum) := by
    have h1 : C * ord'.length ≤ c_main + c_dum := by nlinarith
    have h2 : m ≤ 4 * ord'.length := by rw [hord'_len]; exact hm_le_ord
    nlinarith
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos
  have hreal_cost : (C : ℝ) * (m : ℝ) ≤ 4 * ((c_main + c_dum : ℕ) : ℝ) := by
    exact_mod_cast hnat_cost
  nlinarith
