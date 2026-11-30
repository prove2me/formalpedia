-- Prove2me | solution 1 for GlobalTheory.LocFinIso.isSemisimple_of_unitary_model
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:09:40.167416+00:00
-- url     : https://prove2.me/submissions/92773824-e3f9-445d-b80f-ea5cfcdf75ce

import Mathlib
import Definitions.hex_59.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToEndDApply
import Definitions.hex_3f.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeVectorMatrixCoefficients

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.LocFinIso
open GlobalTheory GlobalTheory.LocFinIso
open scoped InnerProductSpace
namespace GlobalTheory.LocFinIso
theorem _root_.solution {Mon : Type} [Monoid Mon] {N : Type} [AddCommGroup N]
    [Module (MonoidAlgebra ℂ Mon) N] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (U : Mon → E →ₗ[ℂ] E)
    (hU : ∀ κ x y, ⟪U κ x, U κ y⟫_ℂ = ⟪x, y⟫_ℂ)
    (g : E →+ N) (hg : Function.Bijective g)
    (hint : ∀ κ (c : ℂ) e, MonoidAlgebra.single κ c • g e = g (c • U κ e)) :
    IsSemisimpleModule (MonoidAlgebra ℂ Mon) N := by
  have hU1 : ∀ e, U 1 e = e := by
    intro e
    have h := hint 1 1 e
    rw [← MonoidAlgebra.one_def, one_smul, one_smul] at h
    exact (hg.1 h).symm
  have hsc : ∀ (c : ℂ) e, (MonoidAlgebra.single (1 : Mon) c : MonoidAlgebra ℂ Mon) • g e = g (c • e) := by
    intro c e; rw [hint, hU1]
  let gi := (AddEquiv.ofBijective g hg).symm
  have hggi : ∀ n, g (gi n) = n := fun n => (AddEquiv.ofBijective g hg).apply_symm_apply n
  have hgig : ∀ e, gi (g e) = e := fun e => (AddEquiv.ofBijective g hg).symm_apply_apply e
  refine { exists_isCompl := fun S => ?_ }
  let SE : Submodule ℂ E :=
    { carrier := {e | g e ∈ S}
      add_mem' := fun {a b} ha hb => by simpa using S.add_mem ha hb
      zero_mem' := by simp
      smul_mem' := fun c e he => by
        show g (c • e) ∈ S
        rw [← hsc]; exact S.smul_mem _ he }
  have hSE : ∀ κ, ∀ e ∈ SE, U κ e ∈ SE := by
    intro κ e he
    show g (U κ e) ∈ S
    have := hint κ 1 e
    rw [one_smul] at this
    rw [← this]; exact S.smul_mem _ he
  have hT : ∀ κ, ∀ t ∈ SEᗮ, U κ t ∈ SEᗮ := by
    intro κ t ht
    rw [Submodule.mem_orthogonal]
    intro s hs
    let Ur : SE →ₗ[ℂ] SE := (U κ).restrict (fun e he => hSE κ e he)
    have hinj : Function.Injective Ur := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      have h0 : U κ (x : E) = 0 := by
        have := congrArg Subtype.val hx
        simpa [Ur, LinearMap.restrict_apply] using this
      have : ⟪(x : E), (x : E)⟫_ℂ = 0 := by rw [← hU κ, h0, inner_zero_left]
      exact Subtype.ext (by simpa using this)
    obtain ⟨s', hs'⟩ := (LinearMap.injective_iff_surjective.mp hinj) ⟨s, hs⟩
    have hs'' : U κ (s' : E) = s := congrArg Subtype.val hs'
    rw [← hs'', hU]
    exact (Submodule.mem_orthogonal _ _).mp ht _ s'.2
  let T : Submodule (MonoidAlgebra ℂ Mon) N :=
    { carrier := {n | gi n ∈ SEᗮ}
      add_mem' := fun {a b} ha hb => by
        show gi (a + b) ∈ SEᗮ
        rw [map_add]; exact SEᗮ.add_mem ha hb
      zero_mem' := by show gi 0 ∈ SEᗮ; rw [map_zero]; exact SEᗮ.zero_mem
      smul_mem' := fun r n hn => by
        show gi (r • n) ∈ SEᗮ
        induction r using MonoidAlgebra.induction_linear with
        | zero => rw [zero_smul, map_zero]; exact SEᗮ.zero_mem
        | add x y hx hy => rw [add_smul, map_add]; exact SEᗮ.add_mem hx hy
        | single κ c =>
          rw [← hggi n, hint, hgig]
          exact SEᗮ.smul_mem c (hT κ _ hn) }
  refine ⟨T, ?_, ?_⟩
  · rw [Submodule.disjoint_def]
    intro n hS hTn
    have h1 : gi n ∈ SE := by show g (gi n) ∈ S; rw [hggi]; exact hS
    have h2 : gi n = 0 := (Submodule.disjoint_def.mp SE.orthogonal_disjoint) _ h1 hTn
    rw [← hggi n, h2, map_zero]
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro n
    obtain ⟨p, hp, q, hq, hpq⟩ := Submodule.mem_sup.mp
      (show gi n ∈ SE ⊔ SEᗮ by rw [Submodule.sup_orthogonal_of_hasOrthogonalProjection]; trivial)
    rw [Submodule.mem_sup]
    refine ⟨g p, hp, g q, ?_, ?_⟩
    · show gi (g q) ∈ SEᗮ; rw [hgig]; exact hq
    · rw [← map_add, hpq, hggi]
end GlobalTheory.LocFinIso
