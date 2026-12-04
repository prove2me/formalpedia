-- Prove2me | solution 1 for PI.XgCTieBrWork.Chars.irr_of_finrank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T03:35:49.392482+00:00
-- url     : https://prove2.me/submissions/e35e85d1-edeb-4118-a9a3-85637bfea8a3

import Mathlib
import Definitions.hex_1f.hex_b2.Def_Formalism_PeriodIntegrals_XgCTieBr
import Definitions.hex_8f.hex_72.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IrreducibleFinrankOne_IrrOfFinrankOne
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexOrder Matrix
noncomputable section
open PI PI.XgCTieBrWork PI.XgCTieBrWork.Chars
variable {G : Type} [Group G]
namespace PI.XgCTieBrWork.Chars
theorem _root_.solution {k : Type} [Field k] [Finite G] [NeZero (Nat.card G : k)] {V : Type} [AddCommGroup V]
    [Module k V] (ρ : Representation k G V) (h : Module.finrank k (Representation.IntertwiningMap ρ ρ) = 1) :
    ρ.IsIrreducible := by
  classical
  rw [Representation.irreducible_iff_isSimpleModule_asModule]
  have hE : Module.finrank k (Module.End (MonoidAlgebra k G) ρ.asModule) = 1 := by
    rw [← (Representation.IntertwiningMap.equivAlgEnd ρ).toLinearEquiv.finrank_eq]
    exact h
  haveI : Nontrivial ρ.asModule := by
    by_contra hn
    rw [not_nontrivial_iff_subsingleton] at hn
    haveI : Subsingleton (Module.End (MonoidAlgebra k G) ρ.asModule) :=
      ⟨fun f g => LinearMap.ext fun x => Subsingleton.elim _ _⟩
    rw [Module.finrank_zero_of_subsingleton] at hE
    exact zero_ne_one hE
  have h1 : (1 : Module.End (MonoidAlgebra k G) ρ.asModule) ≠ 0 := one_ne_zero
  refine { eq_bot_or_eq_top := fun N => ?_ }
  obtain ⟨q, hq⟩ := exists_isCompl N
  set e : Module.End (MonoidAlgebra k G) ρ.asModule := N.subtype ∘ₗ Submodule.projectionOnto N q hq with he
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (1 : Module.End (MonoidAlgebra k G) ρ.asModule) h1).mp hE e
  have hcx : ∀ x : ρ.asModule, e x = c • x := fun x => by
    rw [← hc, LinearMap.smul_apply, Module.End.one_apply]
  by_cases hN : N = ⊥
  · exact Or.inl hN
  right
  obtain ⟨x, hxN, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hN
  have hex : e x = x := by
    rw [he, LinearMap.comp_apply]
    have := Submodule.projectionOnto_apply_left hq ⟨x, hxN⟩
    show N.subtype (Submodule.projectionOnto N q hq ((⟨x, hxN⟩ : N) : ρ.asModule)) = x
    rw [this]
    rfl
  have hc1 : c = 1 := by
    by_contra hne
    have h0 : (c - 1) • x = 0 := by rw [sub_smul, one_smul, ← hcx, hex, sub_self]
    have h2 : (c - 1)⁻¹ • ((c - 1) • x) = x := by
      rw [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul]
    exact hx0 (by rw [← h2, h0, smul_zero])
  have hq0 : q = ⊥ := by
    rw [eq_bot_iff]
    intro y hy
    have hey : e y = 0 := by
      rw [he, LinearMap.comp_apply]
      have := Submodule.projectionOnto_apply_right hq ⟨y, hy⟩
      show N.subtype (Submodule.projectionOnto N q hq ((⟨y, hy⟩ : q) : ρ.asModule)) = 0
      rw [this, map_zero]
    rw [hcx, hc1, one_smul] at hey
    rw [hey]
    exact Submodule.zero_mem _
  have := hq.sup_eq_top
  rwa [hq0, sup_bot_eq] at this
end PI.XgCTieBrWork.Chars
