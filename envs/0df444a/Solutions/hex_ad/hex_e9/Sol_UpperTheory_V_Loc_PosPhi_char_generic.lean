-- Prove2me | solution 1 for UpperTheory.V.Loc.PosPhi.char_generic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:12:25.633962+00:00
-- url     : https://prove2.me/submissions/bb0b82f5-b4c2-4454-aa06-2715d4697edb

import Definitions.hex_29.hex_cc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_LocalPublishedTheorems
import Definitions.hex_59.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrysOfInertia
import Definitions.hex_5a.hex_55.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_CharFil
import Definitions.hex_b1.hex_0b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_OpenField
import Definitions.hex_49.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrIff
import Definitions.hex_26.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_IsCrField
import Definitions.hex_2b.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_Z1fMap
import Definitions.hex_6b.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoRightExact
import Definitions.hex_9b.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallineAndJumps
import Definitions.hex_9f.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSumOfIsCrys
import Definitions.hex_8e.hex_66.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineBoundsCrystallineDeRhamConcreteRings
import Definitions.hex_d2.hex_06.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PhiMul
import Definitions.hex_1c.hex_87.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsMoreExtra
import Definitions.hex_34.hex_af.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PadicHodgeTheory_PosExact
import Theorems.hex_f8.hex_58.Thm_UpperTheory_V_Loc_PosPhi_eq_zero_of_ctr
import Theorems.hex_dd.hex_d7.Thm_UpperTheory_V_Loc_PosPhi_mem_Dcris
import Theorems.hex_8e.hex_57.Thm_UpperTheory_V_Loc_PosPhi_sub_sigma_ne_one
import Theorems.hex_52.hex_73.Thm_UpperTheory_V_Loc_PosPhi_act_mul
import Theorems.hex_7a.hex_b7.Thm_UpperTheory_V_Loc_PosPhi_phi_mul
import Theorems.hex_13.hex_96.Thm_UpperTheory_V_Loc_PosPhi_ctr_act
import Theorems.hex_20.hex_0b.Thm_UpperTheory_V_Loc_PosPhi_ctr_phi
import Theorems.hex_39.hex_91.Thm_UpperTheory_V_Loc_PosPhi_ctr_mul
import Theorems.hex_c7.hex_b5.Thm_UpperTheory_V_Loc_PosPhi_mulLeft_eq
import Theorems.hex_9d.hex_d7.Thm_UpperTheory_V_Loc_PosPhi_galois_action_mul_unramified
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_97.hex_73.Thm_GlobalTheory_DRFil_mem_Dcris
import Theorems.hex_9a.hex_72.Thm_GlobalTheory_DeRhamSplit_act_mul
import Theorems.hex_a3.hex_33.Thm_UpperTheory_Reformulated_B_Qf14_phi_mul
import Theorems.hex_d9.hex_eb.Thm_UpperTheory_Reformulated_B_Qh15_act_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.Gal TensorProduct Module UpperTheory.V.Loc Topology
noncomputable section
open UpperTheory UpperTheory.V UpperTheory.V.Loc UpperTheory.V.Loc.PosPhi
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR) {E : Type} [Field E] [Algebra Qp E]
namespace UpperTheory.V.Loc.PosPhi
theorem _root_.solution [CharZero Qp] [FiniteDimensional Qp E] [Nontrivial B] (κ : G →* Eˣ)
    (hspan : ∃ (m : ℕ) (b : Fin m → B) (d : Fin m → E ⊗[Qp] B), (∀ i, d i ∈ Dcris PD (chRep κ⁻¹)) ∧
      (1 : E ⊗[Qp] B) = ∑ i, AlgebraTensorModule.map (LinearMap.id : E →ₗ[E] E) (LinearMap.mulLeft Qp (b i)) (d i))
    (hsurj : ∀ y ∈ Dcris PD (chRep κ⁻¹), ∃ z ∈ Dcris PD (chRep κ⁻¹), z - φVB PD (LL := E) z = y)
    (x : E ⊗[Qp] B) (hx : x ∈ Dcris PD (chRep κ)) (hφ : φVB PD (LL := E) x = x) : x = 0 := by
  rw [mem_Dcris] at hx
  have hinv : ∀ (μ : E →ₗ[Qp] Qp), ∀ y ∈ Dcris PD (chRep κ⁻¹), ∃ c : K₀, algebraMap K₀ B c = ctr B μ (x * y) := by
    intro μ y hy
    rw [mem_Dcris] at hy
    refine PD.invB _ fun g => ?_
    rw [← ctr_act, ← act_mul PD κ, hx, hy]
  have hzero : ∀ y ∈ Dcris PD (chRep κ⁻¹), x * y = 0 := by
    intro y hy
    refine eq_zero_of_ctr _ fun μ => ?_
    obtain ⟨c, hc⟩ := hinv μ y hy
    by_contra hne
    have hc0 : c ≠ 0 := by rintro rfl; exact hne (by rw [← hc, map_zero])
    have hy' : y * ((1 : E) ⊗ₜ[Qp] algebraMap K₀ B c⁻¹) ∈ Dcris PD (chRep κ⁻¹) := by
      rw [mem_Dcris] at hy ⊢
      intro g
      rw [galois_action_mul_unramified, hy]
    obtain ⟨z, hz, hzy⟩ := hsurj _ hy'
    obtain ⟨e, he⟩ := hinv μ z hz
    have h1 : ctr B μ (x * (z - φVB PD (LL := E) z)) = 1 := by
      rw [hzy, ← mul_assoc, ctr_mul, ← hc, ← map_mul, mul_inv_cancel₀ hc0, map_one]
    have h2 : x * φVB PD (LL := E) z = φVB PD (LL := E) (x * z) := by rw [phi_mul, hφ]
    rw [mul_sub, map_sub, h2, ctr_phi, ← he, PD.φ_K₀, ← map_sub, ← map_one (algebraMap K₀ B)] at h1
    exact sub_sigma_ne_one PD e ((algebraMap K₀ B).injective h1)
  obtain ⟨m, b, d, hd, h1⟩ := hspan
  rw [← mul_one x, h1, Finset.mul_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [mulLeft_eq, ← mul_assoc, hzero _ (hd i), zero_mul]
end UpperTheory.V.Loc.PosPhi
