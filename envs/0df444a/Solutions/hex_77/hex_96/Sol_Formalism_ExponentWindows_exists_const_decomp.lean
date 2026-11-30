-- Prove2me | solution 1 for Formalism.ExponentWindows.exists_const_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T22:24:30.258992+00:00
-- url     : https://prove2.me/submissions/482a1c8d-77e9-46af-9af1-9d95b18fcd2d

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
import Definitions.hex_b6.hex_3f.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LinExtEqZeroOfMemExt
import Theorems.hex_80.hex_89.Thm_Formalism_ExponentWindows_noZeroSMulDivisors_quot

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open PowerSeries
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (ϖ : O) (hϖ : Irreducible ϖ) (F C : Submodule O (Fin r → O))
    (hF : Saturated ϖ F) (c k : ℕ) (d : Fin r → O)
    (hkey : ∀ (φ : (Fin r → O) →ₗ[O] O) (n : ℕ), (∀ v ∈ F, φ v = 0) →
      (∀ v ∈ C, φ v ∈ Ideal.span {ϖ ^ n}) → ϖ ^ (k + min n c) ∣ ϖ ^ c * φ d) :
    ∃ (lam lam' : Fin r → O), lam' ∈ C ∧ ϖ ^ c • d - ϖ ^ (k + c) • lam - ϖ ^ k • lam' ∈ F := by
  classical
  haveI := noZeroSMulDivisors_quot ϖ hϖ F hF
  haveI : Module.Free O ((Fin r → O) ⧸ F) := Module.free_of_finite_type_torsion_free'
  obtain ⟨m, snf⟩ := Submodule.smithNormalForm
    (Module.Free.chooseBasis O ((Fin r → O) ⧸ F)) (C.map F.mkQ)
  have hcoord : ∀ v ∈ C, ∀ j, ∃ t : Fin m → O,
      snf.bM.equivFun (F.mkQ v) j = ∑ l, t l * (snf.a l * (if snf.f l = j then (1 : O) else 0)) := by
    intro v hv j
    have hx : F.mkQ v ∈ C.map F.mkQ := Submodule.mem_map_of_mem hv
    obtain ⟨t, e⟩ : ∃ t : Fin m → O, F.mkQ v = ∑ l, t l • (snf.a l • snf.bM (snf.f l)) := by
      refine ⟨snf.bN.repr ⟨F.mkQ v, hx⟩, ?_⟩
      have h1 := congrArg Subtype.val (snf.bN.sum_repr ⟨F.mkQ v, hx⟩)
      simp only [Submodule.coe_sum, Submodule.coe_smul, snf.snf] at h1
      exact h1.symm
    refine ⟨t, ?_⟩
    rw [e]
    simp only [map_sum, map_smul, Module.Basis.equivFun_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
  let Φ : _ → (Fin r → O) →ₗ[O] O := fun j =>
    LinearMap.proj j ∘ₗ snf.bM.equivFun.toLinearMap ∘ₗ F.mkQ
  have hΦ : ∀ j v, Φ j v = snf.bM.equivFun (F.mkQ v) j := fun j v => rfl
  have hΦF : ∀ j, ∀ v ∈ F, Φ j v = 0 := fun j v hv => by
    rw [hΦ, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero F).mpr hv, map_zero]
    rfl
  have hj : ∀ j, ∃ l μ : O, ϖ ^ c * snf.bM.equivFun (F.mkQ d) j = ϖ ^ (k + c) * l + ϖ ^ k * μ ∧
      μ • snf.bM j ∈ C.map F.mkQ := by
    intro j
    by_cases hjr : ∃ i, snf.f i = j
    · obtain ⟨i, rfl⟩ := hjr
      have hai : snf.a i ≠ 0 := by
        intro h0
        have h1 := snf.snf i
        rw [h0, zero_smul] at h1
        exact snf.bN.ne_zero i (Subtype.ext h1)
      obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hai hϖ
      have hC : ∀ v ∈ C, Φ (snf.f i) v ∈ Ideal.span {ϖ ^ n} := by
        intro v hv
        obtain ⟨t, ht⟩ := hcoord v hv (snf.f i)
        rw [hΦ, ht, Finset.sum_eq_single i]
        · rw [if_pos rfl, mul_one, hu]
          exact Ideal.mem_span_singleton'.mpr ⟨t i * u, by ring⟩
        · intro l _ hl
          rw [if_neg (fun h => hl (snf.f.injective h)), mul_zero, mul_zero]
        · intro h
          exact absurd (Finset.mem_univ i) h
      have key := hkey (Φ (snf.f i)) n (hΦF _) hC
      rw [hΦ] at key
      rcases le_or_gt c n with hcn | hnc
      · rw [min_eq_right hcn] at key
        obtain ⟨w, hw⟩ := key
        exact ⟨w, 0, by linear_combination hw, by simp⟩
      · rw [min_eq_left hnc.le] at key
        obtain ⟨w, hw⟩ := key
        refine ⟨0, ϖ ^ n * w, by rw [hw]; ring, ?_⟩
        have hs : ((u⁻¹ : Oˣ) : O) * w * ((u : O) * ϖ ^ n) = ϖ ^ n * w := by
          linear_combination (w * ϖ ^ n) * u.inv_mul
        have e : (ϖ ^ n * w) • snf.bM (snf.f i) = (((u⁻¹ : Oˣ) : O) * w) • (snf.bN i : _) := by
          rw [snf.snf i, smul_smul, hu, hs]
        rw [e]
        exact Submodule.smul_mem _ _ (snf.bN i).2
    · have hC : ∀ v ∈ C, Φ j v ∈ Ideal.span {ϖ ^ c} := by
        intro v hv
        obtain ⟨t, ht⟩ := hcoord v hv j
        have h0 : ∀ l, (if snf.f l = j then (1 : O) else 0) = 0 := fun l =>
          if_neg (fun h => hjr ⟨l, h⟩)
        rw [hΦ, ht]
        simp [h0]
      have key := hkey (Φ j) c (hΦF _) hC
      rw [hΦ, min_self] at key
      obtain ⟨w, hw⟩ := key
      exact ⟨w, 0, by linear_combination hw, by simp⟩
  choose L M hLM using hj
  have hq₂ : snf.bM.equivFun.symm M ∈ C.map F.mkQ := by
    rw [Module.Basis.equivFun_symm_apply]
    exact Submodule.sum_mem _ (fun j _ => (hLM j).2)
  obtain ⟨lam', hlam'C, hlam'⟩ := Submodule.mem_map.mp hq₂
  obtain ⟨lam, hlam⟩ := F.mkQ_surjective (snf.bM.equivFun.symm L)
  refine ⟨lam, lam', hlam'C, ?_⟩
  have hlam2 : (Submodule.Quotient.mk lam : (Fin r → O) ⧸ F) = snf.bM.equivFun.symm L := hlam
  have hlam2' : (Submodule.Quotient.mk lam' : (Fin r → O) ⧸ F) = snf.bM.equivFun.symm M := hlam'
  rw [← Submodule.Quotient.mk_eq_zero F]
  apply snf.bM.equivFun.injective
  rw [map_zero]
  funext j
  have h1 := (hLM j).1
  rw [Submodule.mkQ_apply] at h1
  simp only [Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, map_sub, map_smul,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hlam2, hlam2',
    LinearEquiv.apply_symm_apply]
  linear_combination h1
end Formalism.ExponentWindows
