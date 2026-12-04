-- Prove2me | solution 1 for GlobalTheory.TwistChoice.exists_coeff_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:53:44.065796+00:00
-- url     : https://prove2.me/submissions/e5dbf041-bfd0-467d-be2c-2da4258b32e8

import Mathlib
import Definitions.hex_53.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsDvrExtensionEmbedding
import Definitions.hex_b1.hex_51.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCharDescent
import Theorems.hex_08.hex_6f.Thm_GlobalTheory_TwistChoice_exists_intMap
import Theorems.hex_f5.hex_f6.Thm_GlobalTheory_TwistChoice_induces_of_ideal
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_9d.hex_0a.Thm_GlobalTheory_exists_complete_dvr_ext_numberField_sqrt
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped Pointwise
open GlobalTheory GlobalTheory.TwistChoice
namespace GlobalTheory.TwistChoice
theorem _root_.solution (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (L₀ : IntermediateField ℚ L)
    (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [IsAdicComplete (IsLocalRing.maximalIdeal W) W]
    (i : L₀ →+* FractionRing W) (v : HeightOneSpectrum (𝓞 L))
    (h : ∀ x : 𝓞 L₀, algebraMap (𝓞 L₀) (𝓞 L) x ∈ v.asIdeal ↔
      ∃ y ∈ IsLocalRing.maximalIdeal W, algebraMap W (FractionRing W) y = i (x : L₀)) :
    ∃ (O : Type) (_ : CommRing O) (_ : IsDomain O) (_ : IsDiscreteValuationRing O) (_ : Algebra W O)
      (e : L →+* FractionRing O), Function.Injective (algebraMap W O) ∧ Module.Finite W O ∧ IsLocalHom (algebraMap W O) ∧
      (∀ x : L, v.valuation L x ≤ 1 ↔ e x ∈ (algebraMap O (FractionRing O)).range) ∧
      ∀ (x : L₀) (y z : W), i x * algebraMap W (FractionRing W) z = algebraMap W (FractionRing W) y →
        e x * algebraMap O (FractionRing O) (algebraMap W O z) = algebraMap O (FractionRing O) (algebraMap W O y) := by
  classical
  obtain ⟨O, Kf, _, _, _, _, _, ι, j, w, eK, hfr, hcomp, hfin, -, -, hext⟩ :=
    GlobalTheory.exists_complete_dvr_ext_numberField_sqrt W (FractionRing W) L₀ L i (algebraMap L₀ L) 1
  let _ : Algebra W O := j.toAlgebra
  have : IsFractionRing O Kf := hfr
  let τ : Kf ≃ₐ[O] FractionRing O := IsLocalization.algEquiv (nonZeroDivisors O) Kf (FractionRing O)
  have hτ : ∀ y : O, τ (algebraMap O Kf y) = algebraMap O (FractionRing O) y := fun y => τ.commutes y
  let e1 : L →+* FractionRing O := (τ : Kf →+* FractionRing O).comp eK
  have hWinj : Function.Injective (algebraMap W (FractionRing W)) := IsFractionRing.injective W (FractionRing W)
  have hOinj : Function.Injective (algebraMap O (FractionRing O)) := IsFractionRing.injective O (FractionRing O)
  have hjinj : Function.Injective j := by
    intro a b hab
    apply hWinj
    apply ι.injective
    rw [hcomp, hcomp, hab]
  have hjfin : Module.Finite W O := hfin
  have hjint : Algebra.IsIntegral W O := inferInstance
  have : FaithfulSMul W O := (faithfulSMul_iff_algebraMap_injective W O).mpr hjinj
  have hjloc : IsLocalHom (algebraMap W O) := inferInstance
  have hjmem : ∀ a : W, j a ∈ IsLocalRing.maximalIdeal O ↔ a ∈ IsLocalRing.maximalIdeal W := by
    intro a
    rw [IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
    exact not_congr (isUnit_map_iff (algebraMap W O) a)
  obtain ⟨ψ, hψ⟩ := exists_intMap (L := L₀) (O := W) i
  obtain ⟨φ1, hφ1⟩ := exists_intMap (L := L) (O := O) e1
  have hφψ : ∀ x : 𝓞 L₀, φ1 (algebraMap (𝓞 L₀) (𝓞 L) x) = j (ψ x) := by
    intro x
    apply hOinj
    rw [hφ1]
    have hc : (((algebraMap (𝓞 L₀) (𝓞 L) x : 𝓞 L) : L)) = algebraMap L₀ L (x : L₀) := rfl
    show τ (eK _) = _
    rw [hc, hext, ← hψ, hcomp, hτ]
  let P' : Ideal (𝓞 L) := (IsLocalRing.maximalIdeal O).comap φ1
  have hP'prime : P'.IsPrime := Ideal.comap_isPrime _ _
  let p : Ideal (𝓞 L₀) := v.asIdeal.comap (algebraMap (𝓞 L₀) (𝓞 L))
  have hover : P'.comap (algebraMap (𝓞 L₀) (𝓞 L)) = p := by
    ext x
    simp only [Ideal.mem_comap, P', p]
    rw [hφψ, hjmem, h x]
    constructor
    · intro hx
      exact ⟨ψ x, hx, hψ x⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← hWinj (hyx.trans (hψ x).symm)]
  have hv1 : v.asIdeal ∈ Ideal.primesOver p (𝓞 L) := ⟨v.isPrime, ⟨rfl⟩⟩
  have hP1 : P' ∈ Ideal.primesOver p (𝓞 L) := ⟨hP'prime, ⟨hover.symm⟩⟩
  obtain ⟨σ, hσ⟩ := Ideal.exists_comap_galRestrict_eq (𝓞 L₀) L₀ L (𝓞 L) hP1 hv1
  let e : L →+* FractionRing O := e1.comp (σ : L ≃ₐ[L₀] L).toRingHom
  have he_int : ∀ x : 𝓞 L, e (x : L) =
      algebraMap O (FractionRing O) (φ1 (galRestrict (𝓞 L₀) L₀ L (𝓞 L) σ x)) := by
    intro x
    rw [hφ1]
    show e1 (σ (algebraMap (𝓞 L) L x)) = e1 (algebraMap (𝓞 L) L (galRestrict (𝓞 L₀) L₀ L (𝓞 L) σ x))
    rw [algebraMap_galRestrict_apply]
  have hv' : ∀ x : 𝓞 L, x ∈ v.asIdeal ↔
      ∃ y ∈ IsLocalRing.maximalIdeal O, algebraMap O (FractionRing O) y = e (x : L) := by
    intro x
    rw [← hσ]
    simp only [P', Ideal.mem_comap]
    rw [he_int]
    constructor
    · intro hx
      exact ⟨_, hx, rfl⟩
    · rintro ⟨y, hy, hyx⟩
      rwa [← hOinj hyx]
  refine ⟨O, inferInstance, inferInstance, inferInstance, j.toAlgebra, e, hjinj, hjfin, hjloc,
    fun x => induces_of_ideal e v hv' x, ?_⟩
  intro x y z hxyz
  have hσx : σ (algebraMap L₀ L x) = algebraMap L₀ L x := σ.commutes x
  have key : ι (i x) * algebraMap O Kf (j z) = algebraMap O Kf (j y) := by
    rw [← hcomp, ← hcomp, ← map_mul, hxyz]
  calc e ↑x * algebraMap O (FractionRing O) (algebraMap W O z)
      = τ (ι (i x) * algebraMap O Kf (j z)) := by
        rw [map_mul, hτ]
        show τ (eK (σ (algebraMap L₀ L x))) * _ = _
        rw [hσx, hext]
        try rfl
    _ = algebraMap O (FractionRing O) (algebraMap W O y) := by
        rw [key, hτ]
        try rfl
end GlobalTheory.TwistChoice
