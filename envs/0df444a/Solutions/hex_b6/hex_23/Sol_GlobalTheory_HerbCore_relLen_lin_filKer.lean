-- Prove2me | solution 1 for GlobalTheory.HerbCore.relLen_lin_filKer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:42:23.95413+00:00
-- url     : https://prove2.me/submissions/efbcfa19-ccd7-4ff6-bdaf-e45fef42eab0

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
import Theorems.hex_ca.hex_ba.Thm_GlobalTheory_HerbCore_compMap_mulR
import Theorems.hex_7d.hex_f6.Thm_GlobalTheory_HerbCore_det_diagMul
import Theorems.hex_ec.hex_c1.Thm_GlobalTheory_HerbCore_mulR_injOn
import Theorems.hex_d5.hex_d3.Thm_GlobalTheory_HerbCore_compMap_injective
import Theorems.hex_a5.hex_45.Thm_GlobalTheory_HerbCore_filKer_finite_free
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_HerbCore_span_range_compMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
noncomputable section
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HerbCore
namespace GlobalTheory.HerbCore
theorem _root_.solution : ∀ (C : Type) [Field C] (v : AddValuation C (WithTop ℝ)) (S : Type) [Fintype S] [DecidableEq S] (a : S → Int0 v), Function.Injective a → ∀ (N : ℕ) (Fil : Submodule (RS a) (Fin N → RS a)), (∀ (c : Int0 v) (x : Fin N → RS a), c ≠ 0 → c • x ∈ Fil → x ∈ Fil) → ∀ τ : S, ∃ r : ℝ, (r : WithTop ℝ) = yExp v a Fil τ ∧ RelLen v ((filKer a Fil τ).map (mulR a N (lin a τ))) (filKer a Fil τ) r := by
  intro C _ v S _ _ a ha N Fil hsat τ
  set K := filKer a Fil τ with hK
  obtain ⟨hfin, hfree⟩ := filKer_finite_free (v := v) (a := a) hsat τ
  let n := finrank (Int0 v) K
  let b : Basis (Fin n) (Int0 v) K := Module.finBasis _ _
  let T : K →ₗ[Int0 v] K := (mulR a N (lin a τ)).restrict (fun x hx => mulR_mem_filKer τ hx)
  have hT : ∀ x : K, (T x : Fin N → RS a) = mulR a N (lin a τ) x := fun x => rfl
  let g : K →ₗ[Int0 v] (Fin N → RS a) := (mulR a N (lin a τ)).comp K.subtype
  have hg : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    exact Subtype.ext (mulR_injOn ha τ x.2 hx)
  have hrange : LinearMap.range g = K.map (mulR a N (lin a τ)) := by
    simp only [g, LinearMap.range_comp, Submodule.range_subtype]
  let e : K ≃ₗ[Int0 v] K.map (mulR a N (lin a τ)) :=
    (LinearEquiv.ofInjective g hg).trans (LinearEquiv.ofEq _ _ hrange)
  let A := LinearMap.toMatrix b b T

  let Φ := compMap v a Fil τ
  have hli : LinearIndependent C (Φ ∘ b) :=
    (LinearIndependent.iff_fractionRing (Int0 v) C).mp
      (b.linearIndependent.map' Φ (LinearMap.ker_eq_bot.mpr (compMap_injective ha τ)))
  have hsp : ⊤ ≤ Submodule.span C (Set.range (Φ ∘ b)) := by
    rw [← span_range_compMap (v := v) (Fil := Fil) ha τ, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    rw [← b.sum_repr x, map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul, ← algebraMap_smul C]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let β : Basis (Fin n) C (CompProd v a Fil τ) := Basis.mk hli hsp
  have hmat : LinearMap.toMatrix β β (diagMul v a Fil τ) = A.map (algebraMap (Int0 v) C) := by
    ext i k
    rw [LinearMap.toMatrix_apply, Matrix.map_apply]
    have h1 : diagMul v a Fil τ (β k) = ∑ j, (algebraMap (Int0 v) C (A j k)) • β j := by
      rw [Basis.mk_apply, Function.comp_apply]
      have := compMap_mulR (v := v) τ (b k : Fin N → RS a) (b k).2
      simp only [Subtype.coe_eta] at this
      rw [← this]
      have h2 : (⟨mulR a N (lin a τ) (b k), mulR_mem_filKer τ (b k).2⟩ : K) = ∑ j, A j k • b j := by
        show T (b k) = _
        conv_lhs => rw [← b.sum_repr (T (b k))]
        simp [A, LinearMap.toMatrix_apply]
      rw [h2, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, algebraMap_smul, Basis.mk_apply]
      rfl
    rw [h1, β.repr_sum_self]
  have hdetC : ((A.det : Int0 v) : C) = ∏ s : {s // s ≠ τ}, ((a s.1 : C) - (a τ : C)) ^ eigRank v a Fil s.1 := by
    rw [← det_diagMul, ← LinearMap.det_toMatrix β, hmat]
    exact RingHom.map_det (algebraMap (Int0 v) C) A
  have hne : ((A.det : Int0 v) : C) ≠ 0 := by
    rw [hdetC]
    refine Finset.prod_ne_zero_iff.mpr fun s _ => pow_ne_zero _ (sub_ne_zero.mpr ?_)
    intro h
    exact s.2 (ha (Subtype.ext h))
  have hval : v ((A.det : Int0 v) : C) = yExp v a Fil τ := by
    have hprod : ∀ (ι : Type) (s : Finset ι) (f : ι → C), v (∏ i ∈ s, f i) = ∑ i ∈ s, v (f i) := by
      intro ι s f
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, v.map_mul, ih]
    rw [hdetC, hprod, yExp]
    rw [Finset.sum_subtype (Finset.univ.erase τ) (p := fun s => s ≠ τ) (by simp)
      (fun s => eigRank v a Fil s • v ((a s : C) - (a τ : C)))]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [AddValuation.map_pow]
  have htop : v ((A.det : Int0 v) : C) ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]; exact hne
  refine ⟨(v ((A.det : Int0 v) : C)).untop htop, by rw [WithTop.coe_untop, hval], n, b, b.map e, A, fun k => ?_, by rw [WithTop.coe_untop]⟩
  rw [Basis.map_apply]
  have : ((e (b k) : K.map (mulR a N (lin a τ))) : Fin N → RS a) = (T (b k) : Fin N → RS a) := rfl
  have h3 : T (b k) = ∑ i, A i k • b i := by
    conv_lhs => rw [← b.sum_repr (T (b k))]
    simp [A, LinearMap.toMatrix_apply]
  rw [this, h3, Submodule.coe_sum]
  simp
end GlobalTheory.HerbCore
