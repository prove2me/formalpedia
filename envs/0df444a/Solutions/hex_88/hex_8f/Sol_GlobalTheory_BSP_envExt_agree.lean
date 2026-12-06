-- Prove2me | solution 1 for GlobalTheory.BSP.envExt_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T20:47:40.568301+00:00
-- url     : https://prove2.me/submissions/f12a7f00-d010-4fdb-9db8-2ec9232304ac

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_bc.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinPrismCoproductHomEqOfAgree
import Theorems.hex_e4.hex_a0.Thm_GlobalTheory_BSP_envExt_sub_mem
import Theorems.hex_2d.hex_32.Thm_GlobalTheory_BSP_envExt_haus
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_6d.hex_b9.Thm_GlobalTheory_ExpImage_Solv_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open GlobalTheory GlobalTheory.BSP
set_option maxHeartbeats 1600000
namespace GlobalTheory.BSP
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (bk : BK K) (B : Obj l ↥(OL K)) (d p : B.A) (En : Env bk B d p) (C : Type) [CommRing C] (φ : C →+* C) (F F' : En.Q.A →+* C), (∀ c : C, ((l : ℕ) : C) * c = 0 → c = 0) → (∀ a, F (En.Q.D.φ a) = φ (F a)) → (∀ a, F' (En.Q.D.φ a) = φ (F' a)) → (∀ b, F (En.inl.f b) = F' (En.inl.f b)) → F (BK.hf En.inr X) = F' (BK.hf En.inr X) → F (En.inl.f d) ∈ nonZeroDivisors C → IsHausdorff ((Ideal.span {((l : ℕ) : B.A)} ⊔ B.I).map (F.comp En.inl.f)) C → F = F' := by
  intro l _ K bk B d p En C _ φ F F' hl hF hF' hb hX hd hH

  have hw : F En.w = F' En.w := by
    have h1 := congrArg F En.w_eq
    have h2 := congrArg F' En.w_eq
    rw [map_add, map_mul] at h1 h2
    have h3 : F (En.inl.f d) * F En.w = F (En.inl.f d) * F' En.w := by
      rw [hb d] at h1 ⊢
      rw [hb p] at h1
      rw [hX] at h1
      rw [h2] at h1
      linear_combination -h1
    exact (mul_cancel_left_mem_nonZeroDivisors hd).1 h3

  have hδ : ∀ a, F a = F' a → F (En.Q.D.δ a) = F' (En.Q.D.δ a) := by
    intro a ha
    have e1 := hF a
    have e2 := hF' a
    rw [En.Q.D.φ_eq, map_add, map_mul, map_pow, map_natCast] at e1 e2
    rw [← ha] at e2
    have : ((l : ℕ) : C) * (F (En.Q.D.δ a) - F' (En.Q.D.δ a)) = 0 := by
      linear_combination e1 - e2
    exact sub_eq_zero.1 (hl _ this)
  have hit : ∀ i : ℕ, F (En.Q.D.δ^[i] En.w) = F' (En.Q.D.δ^[i] En.w) := by
    intro i
    induction i with
    | zero => exact hw
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      exact hδ _ ih
  have hbasis : ∀ α, F (En.tb.b α) = F' (En.tb.b α) := by
    intro α
    rw [En.tb_b, map_finsuppProd, map_finsuppProd]
    refine Finsupp.prod_congr fun i _ => ?_
    rw [map_pow, map_pow, hit i]
  have hcomp : F.comp En.inl.f = F'.comp En.inl.f := RingHom.ext hb
  have key : ∀ x (n : ℕ), F x - F' x ∈ ((Ideal.span {((l : ℕ) : B.A)} ⊔ B.I) ^ n).map (F.comp En.inl.f) := by
    intro x n
    have hfin := En.tb.fin x n
    have happ := En.tb.approx x n hfin.toFinset (fun i hi => by
      by_contra h
      exact hi (hfin.mem_toFinset.2 h))
    have hsum : F (∑ i ∈ hfin.toFinset, En.inl.f (En.tb.c i x) * En.tb.b i) =
        F' (∑ i ∈ hfin.toFinset, En.inl.f (En.tb.c i x) * En.tb.b i) := by
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_mul, hb, hbasis]
    exact envExt_sub_mem F F' En.inl.f _ _ _ hcomp hsum happ
  ext x
  exact sub_eq_zero.1 (envExt_haus _ hH _ fun n => by rw [← Ideal.map_pow]; exact key x n)
end GlobalTheory.BSP
