-- Prove2me | solution 1 for Formalism.IndefR.Cx.cutRows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T11:59:18.788148+00:00
-- url     : https://prove2.me/submissions/e82966f3-9c90-4dff-b943-10099ffd8d84

import Mathlib
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_63.hex_ba.Def_Formalism_LocalToGlobal_IndefiniteReal_EqZeroOfMemRangeAdjoint
import Theorems.hex_01.hex_03.Thm_Formalism_IndefR_Cx_eq_zero_of_mem_range_adjoint
import Theorems.hex_44.hex_c4.Thm_Formalism_IndefR_Cx_CxData_iC_eq_comp
import Theorems.hex_93.hex_19.Thm_Formalism_IndefR_Cx_CxData_lin_uQ_cpt
import Theorems.hex_1b.hex_9e.Thm_Formalism_IndefR_Cx_CxData_lin_uQ_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Cx
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV
variable {K : Type} [Field K] [NumberField K] [StarRing K]
open CxData
namespace Formalism.IndefR.Cx
theorem _root_.solution {Bs : DefBase K} {A : DefAmb Bs} {X : CxData A} {fc : DefSub A → DefFace Bs} (cr : Crd A fc)
    (cv : CrdV A) (b : Bool) : X.CutRows cr cv b := by
  intro hW hpos hIso hZ hV0' hRat hDn hUp hB hParts
  have hV0 : ∀ t x, X.jR t (cr.toR X.zs b t x) ∈ X.V0C cv b t :=
    fun t x => Submodule.subset_span ⟨_, hV0' t x, rfl⟩
  have hadj : ∀ t c, lin (X.uQ cr b t) c ∈ LinearMap.range (LinearMap.adjoint (X.Θ t)) := by
    intro t c
    rw [lin_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hZ t _)
  have hv0 : ∀ t c, lin (X.uQ cr b t) c ∈ X.V0C cv b t := by
    intro t c
    rw [lin_apply]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hV0 t _)
  have hinj : ∀ t, Function.Injective (X.iC cr b t) := by
    intro t c c' h
    apply X.lin_uQ_injective cr b hW (hpos.2.2 b) hIso t
    rw [← sub_eq_zero, ← map_sub]
    refine eq_zero_of_mem_range_adjoint (X.Θ t) ?_ ?_
    · rw [map_sub]; exact sub_mem (hadj t c) (hadj t c')
    · rw [map_sub, map_sub, ← X.iC_eq_comp cr b, ← X.iC_eq_comp cr b, h, sub_self]
  have hrange : ∀ t, LinearMap.range (X.iC cr b t) = X.EEl b := by
    intro t
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      rw [X.iC_eq_comp cr b]
      exact hDn t ⟨_, hv0 t c, rfl⟩
    · rw [← hParts.2]
      refine iSup_le fun p => ?_
      intro e he
      have hc : (0 : ℝ) < X.κ Bs.v0 * ∏ j, X.lam j t p Bs.v0 :=
        mul_pos (hpos.1 _) (Finset.prod_pos fun j _ => hpos.2.1 j t p Bs.v0)
      have h1 : LinearMap.adjoint (X.Θ t) e ∈ LinearMap.range (LinearMap.adjoint (X.Θ t)) ⊓ X.V0C cv b t :=
        ⟨⟨e, rfl⟩, hUp t ⟨e, he.2, rfl⟩⟩
      rw [← hRat t] at h1
      have h2 : Submodule.span ℂ (Set.range fun x : Fin ((lv (fc X.zs) b).dQ t) → K => X.jR t (cr.toR X.zs b t x)) ≤
          LinearMap.range (lin (X.uQ cr b t)) := by
        rw [Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        exact ⟨cpt Bs.v0.embedding x, X.lin_uQ_cpt cr b t x⟩
      obtain ⟨c', hc'⟩ := h2 h1
      refine ⟨(((X.κ Bs.v0 * ∏ j, X.lam j t p Bs.v0 : ℝ) : ℂ))⁻¹ • c', ?_⟩
      have hc0 : (((X.κ Bs.v0 * ∏ j, X.lam j t p Bs.v0 : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hc.ne'
      rw [X.iC_eq_comp cr b, map_smul, map_smul, hc', hB t p e he, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨⟨hinj Bs.μ0, fun t => ⟨hinj t, by rw [hrange, hrange]⟩, hrange Bs.μ0⟩, ?_⟩
  intro t p x hx y
  rw [X.iC_eq_comp cr b, X.lin_uQ_cpt cr b] at hx ⊢
  rw [X.iC_eq_comp cr b, X.lin_uQ_cpt cr b]
  have hEl : X.Θ t (X.jR t (cr.toR X.zs b t x)) ∈ X.EEl b := hDn t ⟨_, hV0 t x, rfl⟩
  have hBB := hB t p _ ⟨hx, hEl⟩
  have hw : LinearMap.adjoint (X.Θ t) (X.Θ t (X.jR t (cr.toR X.zs b t x))) =
      (((X.κ Bs.v0 * ∏ j, X.lam j t p Bs.v0 : ℝ) : ℂ)) • X.jR t (cr.toR X.zs b t x) := by
    rw [← sub_eq_zero]
    refine eq_zero_of_mem_range_adjoint (X.Θ t) (sub_mem ⟨_, rfl⟩ (Submodule.smul_mem _ _ (hZ t x))) ?_
    rw [map_sub, map_smul, hBB, sub_self]
  rw [← LinearMap.adjoint_inner_left, hw, inner_smul_left, hIso t x y, Complex.conj_ofReal]
  push_cast
  ring
end Formalism.IndefR.Cx
