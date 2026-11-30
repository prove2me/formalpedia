-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HopfCount.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:23:50.37506+00:00
-- url     : https://prove2.me/submissions/9f109207-b342-4219-8dd2-744479f4185c

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_72.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrobeniusStableSubspaceElementStatement
import Definitions.hex_15.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubspaceContainsUnitStatement
import Definitions.hex_0d.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NilpotentDerivationRankStatement
import Definitions.hex_e7.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MultiplicativeDerivationRankStatement
import Definitions.hex_41.hex_03.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveElementPowersIndepStatement
import Definitions.hex_73.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimitiveDerivationPairing
import Theorems.hex_11.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_mul_apply_prim
import Theorems.hex_20.hex_9d.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_dualDer_apply
import Theorems.hex_7e.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_dualDer_iter
import Theorems.hex_ec.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_point_eval
import Theorems.hex_91.hex_f4.Thm_GlobalTheory_CompanionTheory_Ar_HopfCount_exists_dual_ne
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_7c.hex_c1.Thm_GlobalTheory_T_multiplicative_derivation_rank
import Theorems.hex_c7.hex_58.Thm_GlobalTheory_T_nilpotent_derivation_rank
import Theorems.hex_01.hex_dd.Thm_GlobalTheory_T_primitive_element_powers_indep
import Theorems.hex_2e.hex_f9.Thm_GlobalTheory_T_subspace_contains_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HopfCount
open Coalgebra GlobalTheory WithConv
namespace GlobalTheory.CompanionTheory.Ar.HopfCount
theorem _root_.solution (k : Type) [Field k] [IsAlgClosed k] (p : ℕ) [hp : Fact p.Prime] [CharP k p]
    (A : Type) [CommRing A] [HopfAlgebra k A] [Coalgebra.IsCocomm k A] [Module.Finite k A]
    (f : A) (hf : Coalgebra.comul (R := k) f = f ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] f) (h0 : f ≠ 0)
    (hc : f ^ p = 0 ∨ f ^ p = f) :
    Module.finrank k A = p * Module.finrank k (A ⧸ Ideal.span {f}) ∧
    ∀ g ∈ Ideal.span {f}, Coalgebra.comul (R := k) g = g ⊗ₜ[k] (1 : A) + (1 : A) ⊗ₜ[k] g →
      ∃ a : k, g = a • f := by
  classical
  have hp2 : 2 ≤ p := hp.out.two_le
  let D := dualDer (k := k) f hf
  let ε := Bialgebra.counitAlgHom k (CartierDual k A)
  have hεD : ∀ z : CartierDual k A, ε (D z) = z f := fun z => by
    show (D z) 1 = z f
    rw [dualDer_apply, mul_one]
  have hG : Module.finrank k (CartierDual k A) =
        p * Module.finrank k (LinearMap.ker (D : CartierDual k A →ₗ[k] CartierDual k A)) ∧
      ∃ z : CartierDual k A, ε (D z) ≠ 0 ∧ ∀ u : CartierDual k A →ₗ[k] k,
        (∀ a b : CartierDual k A, u (a * b) = u a * ε b + ε a * u b) →
        (∀ a : CartierDual k A, D a = 0 → u a = 0) → u z = 0 → u = 0 := by
    rcases hc with hc | hc
    · have hD : ∀ a, (⇑D)^[p] a = 0 := fun a => CartierDual.ext_apply fun c => by
        rw [dualDer_iter, hc]; simp
      have hnz : f ^ (p - 1) ≠ 0 := by
        intro hz
        have := GlobalTheory.T.primitive_element_powers_indep k p A f hf h0 (fun i => if i = p - 1 then 1 else 0) (by
          rw [Finset.sum_eq_single (p - 1)]
          · simp [hz]
          · intro b _ hb; simp [hb]
          · intro h; simp at h; omega) (p - 1) (by omega)
        simp at this
      obtain ⟨w, hw, hwu⟩ := GlobalTheory.T.subspace_contains_unit k (CartierDual k A)
        (LinearMap.range (((D : CartierDual k A →ₗ[k] CartierDual k A)) ^ (p - 1))) (by
        intro x
        obtain ⟨g, hgu, hg⟩ := point_eval x
        obtain ⟨w, hw⟩ := exists_dual_ne (k := k) (hgu.mul_left_eq_zero.not.2 hnz)
        refine ⟨_, ⟨w, rfl⟩, ?_⟩
        rw [hg, Module.End.pow_apply]
        exact (dualDer_iter f hf (p - 1) w g).symm ▸ hw)
      obtain ⟨t, rfl⟩ := hw
      exact GlobalTheory.T.nilpotent_derivation_rank k p _ D ε hD t (by simpa [Module.End.pow_apply] using hwu)
    · have hD : ∀ a, (⇑D)^[p] a = D a := fun a => CartierDual.ext_apply fun c => by
        rw [dualDer_iter, hc]; rfl
      let u0 : A := ∑ i ∈ Finset.Ico 1 p, f ^ i
      have hu1 : f * u0 = u0 := by
        have h := geom_sum_Ico_mul f (show 1 ≤ p by omega)
        rw [hc, pow_one, sub_self] at h
        have h' : u0 * (f - 1) = 0 := h
        linear_combination h'
      have hu0 : u0 ≠ 0 := by
        intro hz
        have := GlobalTheory.T.primitive_element_powers_indep k p A f hf h0 (fun i => if i = 0 then 0 else 1) (by
          rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
          simp only [if_true, zero_smul, zero_add]
          rw [← hz]
          refine Finset.sum_congr rfl fun i hi => ?_
          have : i ≠ 0 := by have := (Finset.mem_Ico.1 hi).1; omega
          simp [this]) 1 (by omega)
        simp at this
      obtain ⟨w, hw, hwu⟩ := GlobalTheory.T.subspace_contains_unit k (CartierDual k A)
        (LinearMap.ker ((D : CartierDual k A →ₗ[k] CartierDual k A) - LinearMap.id)) (by
        intro x
        obtain ⟨g, hgu, hg⟩ := point_eval x
        obtain ⟨w, hw⟩ := exists_dual_ne (k := k) (hgu.mul_left_eq_zero.not.2 hu0)
        refine ⟨CartierDual.transpose (LinearMap.mulLeft k u0) w, ?_, ?_⟩
        · rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
          refine CartierDual.ext_apply fun c => ?_
          show w (u0 * (f * c)) = w (u0 * c)
          rw [← mul_assoc, mul_comm u0, hu1]
        · rw [hg]; exact hw)
      have hw' : D w = w := by
        simpa [sub_eq_zero] using hw
      exact GlobalTheory.T.multiplicative_derivation_rank k p _ D ε hD w hwu hw'
  obtain ⟨hdim, z, hz, hu⟩ := hG
  refine ⟨?_, ?_⟩
  · let Ik : Submodule k A := (Ideal.span {f}).restrictScalars k
    have h1 : Module.finrank k (CartierDual k A) = Module.finrank k A := by
      rw [LinearEquiv.finrank_eq (CartierDual.toDual k A)]
      exact Subspace.dual_finrank_eq
    have h2 : Module.finrank k (A ⧸ Ideal.span {f}) = Module.finrank k (A ⧸ Ik) :=
      (LinearEquiv.finrank_eq (Submodule.Quotient.restrictScalarsEquiv k (Ideal.span {f}))).symm
    have h3 := Subspace.finrank_add_finrank_dualAnnihilator_eq Ik
    have h4 := Submodule.finrank_quotient_add_finrank Ik
    have h5 : (LinearMap.ker (D : CartierDual k A →ₗ[k] CartierDual k A)).map
        (CartierDual.toDual k A).toLinearMap = Ik.dualAnnihilator := by
      ext φ
      rw [Submodule.mem_map, Submodule.mem_dualAnnihilator]
      constructor
      · rintro ⟨w, hw, rfl⟩ x hx
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton'.1 hx
        have hw0 : D w = 0 := LinearMap.mem_ker.1 hw
        have : (D w) a = 0 := by rw [hw0]; rfl
        rw [dualDer_apply] at this
        rw [mul_comm]; exact this
      · intro h
        refine ⟨(CartierDual.toDual k A).symm φ, ?_, by simp⟩
        refine LinearMap.mem_ker.2 (CartierDual.ext_apply fun c => ?_)
        exact h _ (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self f))
    have h6 : Module.finrank k (LinearMap.ker (D : CartierDual k A →ₗ[k] CartierDual k A)) =
        Module.finrank k Ik.dualAnnihilator := by
      rw [← h5]
      exact LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _
        (CartierDual.toDual k A).injective _)
    rw [← h1, hdim, h6, h2]
    congr 1
    omega
  · intro g hgI hg
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 hgI
    have hzf : z f ≠ 0 := by rwa [hεD] at hz
    let a : k := z (b * f) / z f
    refine ⟨a, ?_⟩
    let u : CartierDual k A →ₗ[k] k :=
      CartierDual.evalAt k A (b * f) - a • CartierDual.evalAt k A f
    have hua : ∀ w : CartierDual k A, u w = w (b * f) - a * w f := fun w => rfl
    have hu0 := hu u (fun w w' => by
      rw [hua, hua, hua, mul_apply_prim hg, mul_apply_prim hf]
      show _ = (w (b * f) - a * w f) * w' 1 + w 1 * (w' (b * f) - a * w' f)
      ring) (fun w hw => by
      have h1 : ∀ c, w (f * c) = 0 := fun c => by
        have : (D w) c = 0 := by rw [hw]; rfl
        rwa [dualDer_apply] at this
      have h2 : w f = 0 := by simpa using h1 1
      have h3 : w (b * f) = 0 := by rw [mul_comm]; exact h1 b
      rw [hua, h2, h3]; simp) (by
      rw [hua]
      simp only [a]
      field_simp
      ring)
    refine CartierDual.eq_of_forall_apply (R := k) fun w => ?_
    have := congr($hu0 w)
    rw [hua] at this
    simp only [LinearMap.zero_apply, sub_eq_zero] at this
    rw [this, map_smul]
    rfl
end GlobalTheory.CompanionTheory.Ar.HopfCount
