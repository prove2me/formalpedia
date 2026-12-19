-- Prove2me | solution 1 for Aird2026.pgl_rank_ge_unit
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-18T19:33:01.798279+00:00
-- url     : https://prove2.me/submissions/25b2d7ac-85e2-4854-aff5-d3fc6a43d6f6

import Definitions.hex_67.hex_f2.Def_Aird2026_Defs
import Mathlib
set_option autoImplicit false
open Matrix
open scoped MatrixGroups
namespace Aird2026

theorem grank_le_of_gen {G : Type*} [Group G] (S : Finset G) (h : Subgroup.closure (S : Set G) = ⊤) :
    grank G ≤ S.card := Nat.sInf_le ⟨S, rfl, h⟩

theorem exists_gen_grank (G : Type*) [Group G] [Finite G] :
    ∃ S : Finset G, S.card = grank G ∧ Subgroup.closure (S : Set G) = ⊤ := by
  have := Fintype.ofFinite G
  have hne : {k : ℕ | ∃ S : Finset G, S.card = k ∧ Subgroup.closure (S : Set G) = ⊤}.Nonempty :=
    ⟨_, Finset.univ, rfl, by simp⟩
  exact Nat.sInf_mem hne

theorem grank_le_of_surj {G H : Type*} [Group G] [Group H] [Finite G] (f : G →* H)
    (hf : Function.Surjective f) : grank H ≤ grank G := by
  classical
  obtain ⟨S, hS, hc⟩ := exists_gen_grank G
  have : Subgroup.closure ((S.image f : Finset H) : Set H) = ⊤ := by
    rw [Finset.coe_image, ← MonoidHom.map_closure, hc, ← MonoidHom.range_eq_map]
    exact MonoidHom.range_eq_top.mpr hf
  calc grank H ≤ (S.image f).card := grank_le_of_gen _ this
    _ ≤ S.card := Finset.card_image_le
    _ = grank G := hS

theorem det_surj (n m : ℕ) (hn : 2 ≤ n) (u : (ZMod m)ˣ) :
    ∃ g : GL (Fin n) (ZMod m), Matrix.GeneralLinearGroup.det g = u := by
  obtain i : Fin n := ⟨0, by omega⟩
  have hd : (Matrix.diagonal (Function.update (1 : Fin n → ZMod m) i (u : ZMod m))).det = u := by
    rw [Matrix.det_diagonal, Finset.prod_update_of_mem (Finset.mem_univ i)]
    simp
  have hu : IsUnit (Matrix.diagonal (Function.update (1 : Fin n → ZMod m) i (u : ZMod m))).det := by
    rw [hd]; exact u.isUnit
  refine ⟨Matrix.nonsingInvUnit _ hu, ?_⟩
  ext
  exact hd

theorem main (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    projUnitRank n m ≤ grank (PGLnm n m) := by
  haveI : NeZero m := ⟨by omega⟩
  haveI : NeZero n := ⟨by omega⟩
  let ψ : GL (Fin n) (ZMod m) →* (ZMod m)ˣ ⧸ powSubgroup n m :=
    (QuotientGroup.mk' (powSubgroup n m)).comp Matrix.GeneralLinearGroup.det
  have hk : Subgroup.center (GL (Fin n) (ZMod m)) ≤ ψ.ker := by
    intro g hg
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨u, rfl⟩ := hg
    rw [MonoidHom.mem_ker]
    show QuotientGroup.mk' (powSubgroup n m) (Matrix.GeneralLinearGroup.det _) = 1
    rw [QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    refine ⟨u, ?_⟩
    ext
    simp [powMonoidHom, Matrix.GeneralLinearGroup.det]
  let f : PGLnm n m →* (ZMod m)ˣ ⧸ powSubgroup n m := QuotientGroup.lift _ ψ hk
  have hf : Function.Surjective f := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨g, hg⟩ := det_surj n m hn u
    refine ⟨(QuotientGroup.mk g : PGLnm n m), ?_⟩
    show ψ g = _
    simp [ψ, hg]
  haveI : Finite (GL (Fin n) (ZMod m)) := inferInstance
  haveI : Finite (PGLnm n m) :=
    Finite.of_surjective (QuotientGroup.mk : GL (Fin n) (ZMod m) → PGLnm n m)
      (QuotientGroup.mk_surjective)
  exact grank_le_of_surj f hf

end Aird2026

theorem solution (n m : ℕ) (hn : 2 ≤ n) (hm : 2 ≤ m) :
    Aird2026.projUnitRank n m ≤ Aird2026.grank (Aird2026.PGLnm n m) := Aird2026.main n m hn hm
