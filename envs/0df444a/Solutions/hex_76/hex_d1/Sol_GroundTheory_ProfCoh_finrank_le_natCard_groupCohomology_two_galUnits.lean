-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_le_natCard_groupCohomology_two_galUnits
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T05:27:08.11648+00:00
-- url     : https://prove2.me/submissions/75ebfb40-0136-41e5-8c46-bdbe19a0840a

import Mathlib
import Definitions.hex_43.hex_4d.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderInfRes
import Definitions.hex_e3.hex_a8.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderScalars
import Definitions.hex_c8.hex_00.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_UnramifiedRes
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_0c.hex_c8.Def_GroundTheory_LocalFields_FiniteExtension
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
import Theorems.hex_e2.hex_66.Thm_GroundTheory_ProfCoh_unitsInfl_comp_unitsRes_eq_zero
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_96.hex_95.Thm_GroundTheory_LocalField_IsUnramified_residueDegree_eq_finrank
import Theorems.hex_c6.hex_da.Thm_GroundTheory_LocalField_exists_isPrimitiveRoot_card_pow_sub_one
import Theorems.hex_20.hex_b6.Thm_GroundTheory_LocalField_finiteExtensionStructure_isNonarchimedeanLocalField
import Theorems.hex_bb.hex_58.Thm_GroundTheory_LocalField_finiteExtensionStructure_valuativeExtension
import Theorems.hex_28.hex_7b.Thm_GroundTheory_LocalField_isUnramifiedSubextension_adjoin
import Theorems.hex_c6.hex_49.Thm_GroundTheory_LocalField_isUnramifiedSubextension_adjoin_spec
import Theorems.hex_3d.hex_4a.Thm_GroundTheory_LocalField_isUnramified_iff
import Theorems.hex_5e.hex_2b.Thm_GroundTheory_LocalField_isUnramified_tower_iff
import Theorems.hex_d1.hex_a9.Thm_GroundTheory_LocalField_ramificationIndex_mul_residueDegree
import Theorems.hex_08.hex_74.Thm_GroundTheory_LocalField_residueDegree_eq_finrank
import Theorems.hex_f0.hex_f5.Thm_GroundTheory_LocalField_valuativeExtension_trans
import Theorems.hex_40.hex_4f.Thm_GroundTheory_ProfCoh_finite_groupCohomology_two_galUnits
import Theorems.hex_1c.hex_be.Thm_GroundTheory_ProfCoh_natCard_groupCohomology_two_galUnits_of_isCyclic
import Theorems.hex_07.hex_7e.Thm_GroundTheory_ProfCoh_natCard_le_of_unitsInfl_comp_unitsRes_eq_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory CategoryTheory.Limits groupCohomology GroundTheory.LocalField ValuativeRel
  IntermediateField
variable {K L : Type} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra K L] [ValuativeExtension K L] [FiniteDimensional K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution :
    Module.finrank K L ≤ Nat.card (groupCohomology (galUnits K L) 2) := by
  classical
  set n := Module.finrank K L with hn_def
  have hn : n ≠ 0 := Module.finrank_pos.ne'

  set q := Nat.card 𝓀[K] with hq_def
  set f := Module.finrank 𝓀[K] 𝓀[L] with hf_def
  have hQ : Nat.card 𝓀[L] = q ^ f := by
    have := Fintype.ofFinite 𝓀[K]
    have := Fintype.ofFinite 𝓀[L]
    rw [hq_def, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Module.card_eq_pow_finrank (K := 𝓀[K]) (V := 𝓀[L])]
  have hf : f ≠ 0 := by
    have := ramificationIndex_mul_residueDegree K L
    rw [residueDegree_eq_finrank] at this
    exact right_ne_zero_of_mul (this.trans_ne hn)
  have hq : 1 < q := Finite.one_lt_card

  let Ω := AlgebraicClosure L
  obtain ⟨ζ, hζ⟩ := exists_isPrimitiveRoot_card_pow_sub_one (K := L) (Ksep := Ω) hn
  rw [hQ, ← pow_mul] at hζ

  let L0 : IntermediateField K Ω := (IsScalarTower.toAlgHom K L Ω).fieldRange
  let eL : L ≃ₐ[K] L0 := AlgEquiv.ofInjectiveField (IsScalarTower.toAlgHom K L Ω)
  have : IsGalois K L0 := IsGalois.of_algEquiv eL
  have : FiniteDimensional K L0 := LinearEquiv.finiteDimensional eL.toLinearEquiv
  obtain ⟨hKζ, -, hKζgal, -⟩ :=
    isUnramifiedSubextension_adjoin_spec (K := K) (Ksep := Ω) (mul_ne_zero hf hn) hζ
  have := hKζgal
  have : FiniteDimensional K K⟮ζ⟯ := hKζ.1
  let M0 : IntermediateField K Ω := L0 ⊔ K⟮ζ⟯
  let φL : L →ₐ[K] M0 := (IsScalarTower.toAlgHom K L Ω).codRestrict M0.toSubalgebra
    fun x => (le_sup_left : L0 ≤ M0) ⟨x, rfl⟩
  let : Algebra L M0 := φL.toRingHom.toAlgebra
  have : IsScalarTower K L M0 := IsScalarTower.of_algebraMap_eq fun x => (φL.commutes x).symm
  have : FiniteDimensional L M0 := Module.Finite.of_restrictScalars_finite K L M0
  let := (finiteExtensionStructure L M0).rel
  let := (finiteExtensionStructure L M0).top
  have : IsNonarchimedeanLocalField M0 := finiteExtensionStructure_isNonarchimedeanLocalField L M0
  have : ValuativeExtension L M0 := finiteExtensionStructure_valuativeExtension L M0
  have : ValuativeExtension K M0 := valuativeExtension_trans K L M0
  let ζM : M0 := ⟨ζ, (le_sup_right : K⟮ζ⟯ ≤ M0) (mem_adjoin_simple_self K ζ)⟩
  have hζM : IsPrimitiveRoot ζM (q ^ (f * n) - 1) :=
    (IsPrimitiveRoot.map_iff_of_injective (f := M0.val) M0.val.injective).1 hζ

  have hF := isUnramifiedSubextension_adjoin (K := L) (Ksep := M0) hn
    (show IsPrimitiveRoot ζM (Nat.card 𝓀[L] ^ n - 1) by rw [hQ, ← pow_mul]; exact hζM)
  have htop : L⟮ζM⟯ = ⊤ := by
    rw [eq_top_iff]
    rintro x -
    have hle : M0 ≤ ((L⟮ζM⟯).restrictScalars K).map M0.val := by
      refine sup_le ?_ ?_
      · rintro _ ⟨y, rfl⟩
        exact ⟨algebraMap L M0 y, (L⟮ζM⟯).algebraMap_mem y, rfl⟩
      · rw [adjoin_simple_le_iff]
        exact ⟨ζM, mem_adjoin_simple_self L ζM, rfl⟩
    obtain ⟨y, hy, hyx⟩ := hle x.2
    have : y = x := Subtype.ext hyx
    exact this ▸ hy
  have : IsUnramified L M0 := by
    have h1 : IsUnramified L L⟮ζM⟯ := (isUnramified_iff _ _).2 hF.1.ramificationIndex_eq_one
    have hfr : Module.finrank L⟮ζM⟯ M0 = 1 := by
      have h := Module.finrank_mul_finrank L L⟮ζM⟯ M0
      have h' : Module.finrank L L⟮ζM⟯ = Module.finrank L M0 := by
        rw [htop]
        exact IntermediateField.finrank_top'
      rw [h'] at h
      exact (Nat.mul_eq_left Module.finrank_pos.ne').1 h
    have h2 : IsUnramified L⟮ζM⟯ M0 := by
      rw [isUnramified_iff]
      have := ramificationIndex_mul_residueDegree L⟮ζM⟯ M0
      rw [hfr] at this
      exact Nat.eq_one_of_mul_eq_one_right this
    exact (isUnramified_tower_iff L L⟮ζM⟯ M0).2 ⟨h1, h2⟩

  have hdvd : q ^ n - 1 ∣ q ^ (f * n) - 1 := by
    have := Nat.sub_dvd_pow_sub_pow (q ^ n) 1 f
    rwa [one_pow, ← pow_mul, mul_comm] at this
  have hpos : 0 < q ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_pow hn hq)
  set k := (q ^ (f * n) - 1) / (q ^ n - 1) with hk_def
  have hk0 : k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd
    (Nat.sub_pos_of_lt (Nat.one_lt_pow (mul_ne_zero hf hn) hq)) hdvd) hpos).ne'
  have hkdvd : k ∣ q ^ (f * n) - 1 := Nat.div_dvd_of_dvd hdvd
  have hζk : IsPrimitiveRoot (ζM ^ k) (q ^ n - 1) := by
    have := hζM.pow_of_dvd hk0 hkdvd
    rwa [hk_def, Nat.div_div_self hdvd
      (Nat.sub_pos_of_lt (Nat.one_lt_pow (mul_ne_zero hf hn) hq)).ne'] at this
  obtain ⟨hE, hEn, hEgal, hEcyc, -⟩ :=
    isUnramifiedSubextension_adjoin_spec (K := K) (Ksep := M0) hn hζk
  have := hEgal
  have := hEcyc
  have : FiniteDimensional K K⟮ζM ^ k⟯ := hE.1
  have : IsUnramified K K⟮ζM ^ k⟯ := (isUnramified_iff _ _).2 hE.ramificationIndex_eq_one

  have hvanish := unitsInfl_comp_unitsRes_eq_zero K L K⟮ζM ^ k⟯ M0 (by rw [hEn])
  have := finite_groupCohomology_two_galUnits (K := K) (L := L)
  have hle := natCard_le_of_unitsInfl_comp_unitsRes_eq_zero K K⟮ζM ^ k⟯ L M0 hvanish
  rw [natCard_groupCohomology_two_galUnits_of_isCyclic, hEn] at hle
  exact hle
end GroundTheory.ProfCoh
