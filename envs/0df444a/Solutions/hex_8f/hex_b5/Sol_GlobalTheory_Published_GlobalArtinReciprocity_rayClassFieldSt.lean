-- Prove2me | solution 1 for GlobalTheory.Published.GlobalArtinReciprocity.rayClassFieldSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:21:25.580896+00:00
-- url     : https://prove2.me/submissions/84c42b2b-a7f3-4624-8962-cdff0ad4cfec

import Mathlib
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_eb.hex_9b.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_NonemptyAlgHomOfIsRayOfDvd
import Definitions.hex_c3.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenConnectedComponentOfOneInf
import Definitions.hex_e8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteGaloisInertiaLiftsAbsoluteInertiaRat
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_f1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitOpenAndCongrOpen
import Definitions.hex_2a.hex_41.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleCharacterTrivialOnLocalUnits
import Definitions.hex_21.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemConnectedComponentOfOneOfPos
import Theorems.hex_fb.hex_ed.Thm_GlobalTheory_RayFromArtin_unramIn_of_ine
import Theorems.hex_d3.hex_49.Thm_GlobalTheory_RayFromArtin_isFrob_restrict
import Theorems.hex_26.hex_e5.Thm_GlobalTheory_RayFromArtin_exists_field
import Theorems.hex_f5.hex_5c.Thm_GlobalTheory_RayFromArtin_isOpen_rayIdl
import Theorems.hex_a1.hex_d0.Thm_GlobalTheory_RayFromArtin_infConn_le_rayIdl
import Theorems.hex_77.hex_3b.Thm_GlobalTheory_RayFromArtin_localIdele_mem_rayIdl
import Theorems.hex_b3.hex_29.Thm_GlobalTheory_RayFromArtin_isUnifAt_unif
import Theorems.hex_c0.hex_70.Thm_GlobalTheory_RayFromArtin_unifIdl_mem_rayGrp_iff
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_1f.hex_94.Thm_GlobalTheory_HeckeGal_toAb_surjective
import Theorems.hex_46.hex_e5.Thm_GlobalTheory_Published_rayClassFieldSt_iff_artinIso
import Theorems.hex_46.hex_3c.Thm_GlobalTheory_RayFieldCompare_extend_primeElt
import Theorems.hex_35.hex_a3.Thm_GlobalTheory_RayFieldCompare_isFrob_unique
import Theorems.hex_08.hex_1b.Thm_GlobalTheory_RayMaximal_closure_isFrob_eq_top
import Theorems.hex_a3.hex_17.Thm_ReciprocityTheory_Gal_exists_isPlaceOver


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host GlobalTheory.HeckeGal
open GlobalTheory.IndefiniteRowSideFullHecke.RayPrincipalIdeals GlobalTheory.RayFieldCompare GlobalTheory.Mem.Chr GlobalTheory.Mem.LocTriv
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.Published
open GlobalTheory.RayFromArtin
namespace GlobalTheory.Published
namespace GlobalArtinReciprocity
theorem _root_.solution : GlobalArtinReciprocity → RayClassFieldSt := by
  intro H
  rw [rayClassFieldSt_iff_artinIso]
  intro K _ _ 𝔪 hm
  obtain ⟨art, ha⟩ := H K (AlgebraicClosure K)
  have hU : IsOpen (rayGrp 𝔪 : Set (Ideles K)) := Subgroup.isOpen_mono le_sup_right (isOpen_rayIdl hm)
  let θ : Ideles K →* Ideles K ⧸ rayGrp 𝔪 := QuotientGroup.mk' _
  have hθ : θ.ker = rayGrp 𝔪 := QuotientGroup.ker_mk' _
  have hker : art.ker ≤ θ.ker := by
    rw [ha.ker, hθ]
    exact Subgroup.topologicalClosure_minimal _ (sup_le_sup_left (infConn_le_rayIdl 𝔪) _)
      (Subgroup.isClosed_of_isOpen _ hU)
  let ρ := art.liftOfSurjective ha.quot.surjective ⟨θ, hker⟩
  have hρ : ∀ x, ρ (art x) = θ x := fun x => art.liftOfRightInverse_comp_apply _ _ ⟨θ, hker⟩ x
  have hρo : IsOpen (ρ.ker : Set (Gab K (AlgebraicClosure K))) := by
    rw [← ha.quot.isQuotientMap.isOpen_preimage]
    convert hU using 1
    ext x
    rw [Set.mem_preimage, SetLike.mem_coe, SetLike.mem_coe, MonoidHom.mem_ker, hρ, ← MonoidHom.mem_ker, hθ]
  let φ := ρ.comp (GlobalTheory.HeckeGal.toAb K (AlgebraicClosure K))
  have hφ : Function.Surjective φ := fun b => by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective _ b
    obtain ⟨σ, hσ⟩ := toAb_surjective (art x)
    exact ⟨σ, by rw [MonoidHom.comp_apply, hσ, hρ]⟩
  obtain ⟨L, _, _, hL⟩ := exists_field φ (hρo.preimage QuotientGroup.continuous_mk)
  have : NumberField L := NumberField.of_module_finite K L
  have hk2 : φ.ker ≤ (AlgEquiv.restrictNormalHom (F := K) (K₁ := AlgebraicClosure K) L).ker := fun σ => (hL σ).2
  let e := φ.liftOfSurjective hφ ⟨_, hk2⟩
  have he : ∀ σ, e (φ σ) = AlgEquiv.restrictNormalHom L σ := fun σ =>
    φ.liftOfRightInverse_comp_apply _ _ ⟨_, hk2⟩ σ
  have he1 : ∀ b, e b = 1 ↔ b = 1 := fun b => by
    obtain ⟨σ, rfl⟩ := hφ b
    rw [he, hL]
  let ψ : idealsPrimeTo 𝔪 →* (L ≃ₐ[K] L) := e.comp (θ.comp (unifIdl 𝔪))⁻¹
  have hψ : ∀ 𝔭 h, GlobalTheory.NT.UnramIn L 𝔭 ∧ GlobalTheory.NT.IsFrob L 𝔭 (ψ (primeElt 𝔪 𝔭 h)) := fun v hv => by
    refine ⟨unramIn_of_ine (Ω := AlgebraicClosure K) L fun A hA σ hσ => ?_, ?_⟩
    · obtain ⟨x, hx, e⟩ := (ha.ine v A hA _).2 ⟨σ, hσ, rfl⟩
      rw [hL, MonoidHom.comp_apply, ← e, hρ, ← MonoidHom.mem_ker, hθ]
      exact Subgroup.mem_sup_right (localIdele_mem_rayIdl hv hx)
    · obtain ⟨A, hA⟩ := exists_isPlaceOver (AlgebraicClosure K) v
      obtain ⟨σ, hσ, e'⟩ := (ha.frob v A hA _).1 ⟨_, isUnifAt_unif v, rfl⟩
      have : ψ (primeElt 𝔪 v hv) = AlgEquiv.restrictNormalHom L σ := by
        rw [← he, MonoidHom.comp_apply, MonoidHom.inv_apply, MonoidHom.comp_apply, unifIdl, extend_primeElt, ← hρ,
          ← e', map_inv (GlobalTheory.HeckeGal.toAb K _), map_inv ρ, inv_inv]
        rfl
      rw [this]
      exact isFrob_restrict L hA hσ
  have hkψ : ψ.ker = (rayPrincipal 𝔪).subgroupOf (idealsPrimeTo 𝔪) := by
    ext J
    rw [← unifIdl_mem_rayGrp_iff hm, ← hθ, MonoidHom.mem_ker, MonoidHom.mem_ker, MonoidHom.comp_apply, he1,
      MonoidHom.inv_apply, inv_eq_one, MonoidHom.comp_apply]
  have hsurj : Function.Surjective ψ := by
    rw [← MonoidHom.range_eq_top, eq_top_iff, ← GlobalTheory.RayMaximal.closure_isFrob_eq_top L hm, Subgroup.closure_le]
    rintro σ ⟨𝔭, h, hσ⟩
    exact ⟨primeElt 𝔪 𝔭 h, isFrob_unique L (hψ 𝔭 h).1 (hψ 𝔭 h).2 hσ⟩
  exact ⟨L, inferInstance, inferInstance, inferInstance, inferInstance,
    (QuotientGroup.quotientMulEquivOfEq hkψ.symm).trans (QuotientGroup.quotientKerEquivOfSurjective ψ hsurj), hψ⟩
end GlobalArtinReciprocity
end GlobalTheory.Published
