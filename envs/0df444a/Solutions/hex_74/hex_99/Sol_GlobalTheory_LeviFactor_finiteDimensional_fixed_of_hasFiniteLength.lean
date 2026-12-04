-- Prove2me | solution 1 for GlobalTheory.LeviFactor.finiteDimensional_fixed_of_hasFiniteLength
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T17:00:05.058943+00:00
-- url     : https://prove2.me/submissions/6c4046b8-817e-4b28-b92a-069a01dc2806

import Mathlib
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_e2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SmRep
import Definitions.hex_c7.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOpenNormalisedSubgroupSubset
import Definitions.hex_53.hex_16.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContractsTensorProductChain
import Definitions.hex_96.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SchurAdmissibleAlt
import Definitions.hex_0f.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivExteriorTensorOfIrreducibleProdRep
import Definitions.hex_c7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InjectiveTensorLiftEquivariantMapsOfIrreducible
import Definitions.hex_5e.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIrreducibleSmoothQuotient
import Definitions.hex_ae.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIrreducibleSecondFactorOfIrreducibleProduct
import Definitions.hex_18.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsLocCompAndIsLocLoc
import Definitions.hex_e6.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivPiExteriorTensorBlockLevi
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_19.hex_fe.Thm_GlobalTheory_CuspRep_LocEx_mem_fix
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_41.hex_87.Thm_GlobalTheory_SmGL_IrrQuot_exists_irreducible_smooth_quotient
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.CuspRep.LocEx Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.LeviFactor
variable {G H V W : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.LeviFactor
theorem _root_.solution
    (hG : ∀ (Y : Type) [AddCommGroup Y] [Module ℂ Y] (π : Representation ℂ G Y),
      IsSmooth π → π.IsIrreducible → IsAdmissible π)
    {ρ : Representation ℂ G V} (hρ : IsSmooth ρ) (hl : HasFiniteLength ρ) (K : Subgroup G)
    (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) : FiniteDimensional ℂ (fixed ρ K) := by
  obtain ⟨h1, h2⟩ := (hasFiniteLength_iff_wellFounded ρ).1 hl
  have key : ∀ S : Subrepresentation ρ, FiniteDimensional ℂ (fixed S.toRepresentation K) := by
    intro S
    induction S using WellFoundedLT.induction with
    | ind S ih =>
    rcases subsingleton_or_nontrivial S.toSubmodule with h0 | h0
    · infer_instance
    let ι : S.toRepresentation.IntertwiningMap ρ := ⟨S.toSubmodule.subtype, fun g => rfl⟩
    have hι : Function.Injective ι := Subtype.val_injective
    have hs : IsSmooth S.toRepresentation := (IsSubquotient.of_injective ι hι).isSmooth hρ
    have hf : HasFiniteLength S.toRepresentation :=
      IsFiniteLength.of_injective hl
        (f := Representation.IntertwiningMap.equivLinearMapAsModule _ _ ι) hι
    obtain ⟨Y, _, _, τ, hτs, hτi, q, hq⟩ := IrrQuot.exists_irreducible_smooth_quotient _ hs hf h0
    have hfin := (hG Y τ hτs hτi).2 K hKo hKc
    let T : Subrepresentation ρ := GlobalTheory.JHMult.subMap ι q.ker
    have hTS : T < S := by
      refine lt_of_le_of_ne (by rintro _ ⟨v, -, rfl⟩; exact v.2) fun e => ?_
      have := ((GlobalTheory.CuspRep.isIrreducible_iff τ).1 hτi).1
      obtain ⟨y, hy⟩ := exists_ne (0 : Y)
      obtain ⟨v, rfl⟩ := hq y
      have hv : (v : V) ∈ T.toSubmodule := by rw [e]; exact v.2
      obtain ⟨w, hw, hwv⟩ := hv
      obtain rfl : w = v := Subtype.ext hwv
      exact hy hw
    have hT := ih T hTS
    let f : fixed S.toRepresentation K →ₗ[ℂ] fixed τ K :=
      q.toLinearMap.restrict fun v hv => mem_fix.2 fun k hk => by
        show τ k (q v) = q v
        rw [← q.isIntertwining, mem_fix.1 hv k hk]
    have hker : FiniteDimensional ℂ (LinearMap.ker f) := by
      let j : LinearMap.ker f →ₗ[ℂ] fixed T.toRepresentation K :=
        { toFun := fun v => ⟨⟨v.1.1.1, v.1.1, congrArg Subtype.val v.2, rfl⟩,
            mem_fix.2 fun k hk => Subtype.ext (congrArg (fun z : S.toSubmodule => (z : V)) (mem_fix.1 v.1.2 k hk))⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      exact FiniteDimensional.of_injective j fun a b e =>
        Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z => z.1.1) e)))
    exact Module.Finite.of_exact (f := (LinearMap.ker f).subtype) (g := f.rangeRestrict)
      (by rw [LinearMap.exact_iff, LinearMap.ker_rangeRestrict, Submodule.range_subtype])
      f.surjective_rangeRestrict
  have := key ⊤
  let j : fixed ρ K →ₗ[ℂ] fixed (⊤ : Subrepresentation ρ).toRepresentation K :=
    { toFun := fun v => ⟨⟨v.1, trivial⟩, mem_fix.2 fun k hk => Subtype.ext (mem_fix.1 v.2 k hk)⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact FiniteDimensional.of_injective j fun a b e => Subtype.ext (congrArg (fun z => z.1.1) e)
end GlobalTheory.LeviFactor
