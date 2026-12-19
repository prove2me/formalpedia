-- Prove2me | solution 1 for Aird2026.pgl_rank_ge_two
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:34:04.70299+00:00
-- url     : https://prove2.me/submissions/24bac4b0-6762-4a75-86a9-4788485a72ac

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups

namespace PglTwo

lemma comm_of_card {G : Type*} [Group G] (S : Finset G) (hS : S.card < 2)
    (h : Subgroup.closure (S : Set G) = ⊤) (a b : G) : a * b = b * a := by
  have : S.card = 0 ∨ S.card = 1 := by omega
  rcases this with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    have ha : a ∈ Subgroup.closure ((∅ : Finset G) : Set G) := by rw [h]; trivial
    have hb : b ∈ Subgroup.closure ((∅ : Finset G) : Set G) := by rw [h]; trivial
    simp at ha hb
    subst ha; subst hb; simp
  · obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
    have ha : a ∈ Subgroup.closure (({x} : Finset G) : Set G) := by rw [h]; trivial
    have hb : b ∈ Subgroup.closure (({x} : Finset G) : Set G) := by rw [h]; trivial
    simp only [Finset.coe_singleton, Subgroup.mem_closure_singleton] at ha hb
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, rfl⟩ := hb
    exact (Commute.zpow_zpow_self x i j).eq

lemma key (n m : ℕ) (hn : 2 ≤ n) [Fact (1 < m)] (u : (ZMod m)ˣ)
    (h : ((1 + Matrix.single (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (1 : ZMod m)) *
        (1 + Matrix.single (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : ZMod m))) *
        ((Matrix.GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) (ZMod m)) : Matrix (Fin n) (Fin n) (ZMod m)) =
      (1 + Matrix.single (⟨1, by omega⟩ : Fin n) ⟨0, by omega⟩ (1 : ZMod m)) *
        (1 + Matrix.single (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ (1 : ZMod m))) : False := by
  have hs : ((Matrix.GeneralLinearGroup.scalar (Fin n) u : GL (Fin n) (ZMod m)) :
      Matrix (Fin n) (Fin n) (ZMod m)) = Matrix.diagonal (fun _ => (u : ZMod m)) := by
    ext i j; simp [Matrix.GeneralLinearGroup.scalar]
  rw [hs] at h
  have h1 := congrFun (congrFun h ⟨0, by omega⟩) ⟨1, by omega⟩
  have h2 := congrFun (congrFun h ⟨0, by omega⟩) ⟨0, by omega⟩
  simp only [Matrix.mul_diagonal] at h1 h2
  simp [Matrix.mul_apply, Matrix.one_apply,
    Matrix.single_apply, Fin.ext_iff, mul_add, add_mul, Finset.sum_add_distrib] at h1 h2
  have e0 : ∀ x : Fin n, (x.val = 0) ↔ x = ⟨0, by omega⟩ := fun x => by rw [Fin.ext_iff]
  have e1 : ∀ x : Fin n, (x.val = 1) ↔ x = ⟨1, by omega⟩ := fun x => by rw [Fin.ext_iff]
  have e0' : ∀ x : Fin n, ((0:ℕ) = x.val) ↔ x = ⟨0, by omega⟩ := fun x => by rw [eq_comm]; exact e0 x
  have e1' : ∀ x : Fin n, ((1:ℕ) = x.val) ↔ x = ⟨1, by omega⟩ := fun x => by rw [eq_comm]; exact e1 x
  simp only [e0, e1, e0', e1', Finset.sum_ite_eq', Finset.mem_univ, if_true] at h1 h2
  simp [Fin.ext_iff] at h1 h2
  subst h1
  simp at h2

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2 ≤ Aird2026.grank (Aird2026.PGLnm n m) := by
  have : Fact (1 < m) := ⟨hm⟩
  have hne : ∃ a b : Aird2026.PGLnm n m, a * b ≠ b * a := by
    have h0 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this
    refine ⟨Matrix.ProjGenLinGroup.mk (SpecialLinearGroup.toGL
        (SpecialLinearGroup.transvection h0 (1 : ZMod m))),
      Matrix.ProjGenLinGroup.mk (SpecialLinearGroup.toGL
        (SpecialLinearGroup.transvection h0.symm (1 : ZMod m))), ?_⟩
    intro h
    simp only [← map_mul] at h
    rw [Matrix.ProjGenLinGroup.mk_eq_mk_iff] at h
    obtain ⟨u, hu⟩ := h
    have h1 := congrArg (fun g : GL (Fin n) (ZMod m) => (g : Matrix (Fin n) (Fin n) (ZMod m)) ⟨0, by omega⟩ ⟨1, by omega⟩) hu
    have h2 := congrArg (fun g : GL (Fin n) (ZMod m) => (g : Matrix (Fin n) (Fin n) (ZMod m)) ⟨0, by omega⟩ ⟨0, by omega⟩) hu
    have hM := congrArg (fun g : GL (Fin n) (ZMod m) => (g : Matrix (Fin n) (Fin n) (ZMod m))) hu
    simp only [Matrix.GeneralLinearGroup.scalar, Units.val_mul, SpecialLinearGroup.coe_mul,
      SpecialLinearGroup.transvection_coe] at hM
    exact key n m hn u hM
  obtain ⟨a, b, hab⟩ := hne
  unfold Aird2026.grank
  by_contra hlt
  push_neg at hlt
  have hnonempty : {k : ℕ | ∃ S : Finset (Aird2026.PGLnm n m), S.card = k ∧
      Subgroup.closure (S : Set (Aird2026.PGLnm n m)) = ⊤}.Nonempty := by
    have : Finite (Aird2026.PGLnm n m) := by
      unfold Aird2026.PGLnm Matrix.ProjGenLinGroup
      infer_instance
    have := Fintype.ofFinite (Aird2026.PGLnm n m)
    exact ⟨_, Finset.univ, rfl, by simp⟩
  obtain ⟨S, hS, hcl⟩ := Nat.sInf_mem hnonempty
  exact hab (comm_of_card S (by omega) hcl a b)

end PglTwo

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    2 ≤ Aird2026.grank (Aird2026.PGLnm n m) := PglTwo.main n m hn hm
