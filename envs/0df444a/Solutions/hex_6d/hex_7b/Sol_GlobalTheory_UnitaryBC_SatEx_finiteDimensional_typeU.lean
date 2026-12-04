-- Prove2me | solution 1 for GlobalTheory.UnitaryBC.SatEx.finiteDimensional_typeU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T22:31:44.39872+00:00
-- url     : https://prove2.me/submissions/0d00fd6c-09cd-43bf-9afd-93d7982ae736

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_b1.hex_57.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSatAtConstOne
import Definitions.hex_36.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivLocProdTriv
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_8d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSatakeParameterSphericalUnramifiedUnitary
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_ac.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsSatakeParameterDefiniteUnitaryInertPlace
import Theorems.hex_e9.hex_ff.Thm_Formalism_FrobeniusOrbits_Cond_aut
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_CuspRep_LocEx_mem_fix
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_26.hex_99.Thm_GlobalTheory_UnitarySwap_SelfDual_inter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.CuspRep.LocEx Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.UnitaryBC GlobalTheory.UnitaryBC.SatEx
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {π : Submodule ℂ (UA E n → ℂ)} {w : HeightOneSpectrum (𝓞 E)} {H : Type} [Group H]
namespace GlobalTheory.UnitaryBC.SatEx
theorem _root_.solution [TopologicalSpace H] (hπ : IsAutRepU π) {j : H →* UA E n} {p : UA E n →* H}
    (hjf : ∀ h, j h ∈ finU E n) (hjc : Continuous j) (hpc : Continuous p)
    (hdec : ∀ x, cLoc w ((j (p x))⁻¹ * x) = 1) {L : Subgroup (finU E n)} (hL : IsOpen (L : Set (finU E n)))
    {C : Submodule ℂ (infU E n → ℂ)}
    (hfin : ∀ L : Subgroup (finU E n), IsOpen (L : Set (finU E n)) → FiniteDimensional ℂ (Submodule.span ℂ
      {ψ : UA E n → ℂ | (∀ γ ∈ ratU E n, ∀ g, ψ (γ * g) = ψ g) ∧ (∀ k ∈ L, ∀ g, ψ (g * (k : UA E n)) = ψ g) ∧
        ∀ g, (fun y : infU E n => ψ (g * (y : UA E n))) ∈ C}))
    (K' : Subgroup H) (hK' : IsOpen (K' : Set H)) :
    FiniteDimensional ℂ ↥(typeU π w L C ⊓ fixed (pull π hπ.stable j) K') := by
  let jp : finU E n →* finU E n := ((j.comp p).comp (finU E n).subtype).codRestrict (finU E n) fun k => hjf _
  have hjp : Continuous jp := (hjc.comp (hpc.comp continuous_subtype_val)).subtype_mk _
  let L' : Subgroup (finU E n) := L ⊓ K'.comap (p.comp (finU E n).subtype) ⊓ L.comap jp
  have ho : IsOpen (L' : Set (finU E n)) :=
    (hL.inter (hK'.preimage (hpc.comp continuous_subtype_val))).inter (hL.preimage hjp)
  have := hfin L' ho
  refine FiniteDimensional.of_injective ((π.subtype ∘ₗ (typeU π w L C ⊓ fixed (pull π hπ.stable j) K').subtype).codRestrict
    (Submodule.span ℂ {ψ : UA E n → ℂ | (∀ γ ∈ ratU E n, ∀ g, ψ (γ * g) = ψ g) ∧
      (∀ k ∈ L', ∀ g, ψ (g * (k : UA E n)) = ψ g) ∧ ∀ g, (fun y : infU E n => ψ (g * (y : UA E n))) ∈ C})
    fun v => Submodule.subset_span ⟨(hπ.aut _ v.1.2).left, fun k hk g => ?_, v.2.1.2⟩)
    fun v v' e => Subtype.ext (Subtype.ext (by have e' := congrArg Subtype.val e; exact e'))
  have h1 : RU E n ((j (p k))⁻¹ * k) v.1.1 = v.1.1 :=
    v.2.1.1 ((jp k)⁻¹ * k) (L.mul_mem (L.inv_mem hk.2) hk.1.1) (hdec k)
  have h2 := mem_fix.1 v.2.2 _ hk.1.2
  have h3 : RU E n k v.1.1 = v.1.1 := by
    rw [show (k : UA E n) = j (p k) * ((j (p k))⁻¹ * k) from (mul_inv_cancel_left _ _).symm, map_mul,
      Module.End.mul_apply, h1]
    exact congrArg Subtype.val h2
  exact congrFun h3 g
end GlobalTheory.UnitaryBC.SatEx
