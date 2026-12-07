-- Prove2me | solution 1 for GlobalTheory.TheRecTransport.exists_contra_equiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:04:39.40615+00:00
-- url     : https://prove2.me/submissions/76d84ead-b08b-4c64-ab9e-6d1f9ad433b7

import Mathlib
import Definitions.hex_13.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsTheRecOfIsRec
import Definitions.hex_18.hex_17.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ReciprocityUniqueOf
import Definitions.hex_10.hex_36.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TransportKeepsCuspidalTwistsCharacters
import Definitions.hex_84.hex_32.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoSymm
import Definitions.hex_4c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PlaceOverTransportRingIsoStatement
import Definitions.hex_52.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsTheRecOfIsRecLit
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_0e.Thm_GlobalTheory_AdelicU_IsSplitBasis_dual
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_a2.hex_a7.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_ext
import Theorems.hex_ff.hex_45.Thm_GlobalTheory_GLp_ParLabel_key
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.LocLanglands.FieldCompat GlobalTheory.LocLanglands.TransportGL
open GlobalTheory GlobalTheory.TheRecTransport
namespace GlobalTheory.TheRecTransport
theorem _root_.solution {H H' V V' : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [Group H'] [TopologicalSpace H'] [IsTopologicalGroup H'] [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
    (f : H →* H') (f' : H' →* H) (hf : Continuous f) (hf' : Continuous f') (hff : ∀ g, f (f' g) = g)
    (ρ : Representation ℂ H V) (ρ' : Representation ℂ H' V') (e : V ≃ₗ[ℂ] V')
    (he : ∀ g v, e (ρ g v) = ρ' (f g) (e v)) :
    ∃ d : smoothPart ρ.dual ≃ₗ[ℂ] smoothPart ρ'.dual, ∀ g l, d (contra ρ g l) = contra ρ' (f g) (d l) := by
  have key : ∀ g (l : Module.Dual ℂ V), e.symm.dualMap (ρ.dual g l) = ρ'.dual (f g) (e.symm.dualMap l) := by
    intro g l
    ext v
    obtain ⟨v, rfl⟩ := e.surjective v
    show l (ρ g⁻¹ (e.symm (e v))) = l (e.symm (ρ' (f g)⁻¹ (e v)))
    rw [← map_inv f, ← he, e.symm_apply_apply, e.symm_apply_apply]
  have hmap : (smoothPart ρ.dual).map (e.symm.dualMap : Module.Dual ℂ V →ₗ[ℂ] Module.Dual ℂ V') = smoothPart ρ'.dual := by
    apply le_antisymm
    · rintro _ ⟨l, hl, rfl⟩
      refine mem_smoothPart_of_nhds (Filter.mem_of_superset
        (((show IsOpen {g | ρ.dual g l = l} from hl).preimage hf').mem_nhds (by
          show ρ.dual (f' 1) l = l
          rw [map_one, map_one]; rfl)) fun g hg => ?_)
      have h1 : ρ.dual (f' g) l = l := hg
      show ρ'.dual g (e.symm.dualMap l) = e.symm.dualMap l
      rw [← hff g, ← key, h1]
    · intro l' hl'
      obtain ⟨l, rfl⟩ := e.symm.dualMap.surjective l'
      refine ⟨l, mem_smoothPart_of_nhds (Filter.mem_of_superset
        (((show IsOpen {g | ρ'.dual g (e.symm.dualMap l) = e.symm.dualMap l} from hl').preimage hf).mem_nhds
          (by
            show ρ'.dual (f 1) _ = _
            rw [map_one, map_one]; rfl)) fun g hg => ?_), rfl⟩
      have h1 : ρ'.dual (f g) (e.symm.dualMap l) = e.symm.dualMap l := hg
      show ρ.dual g l = l
      apply e.symm.dualMap.injective
      rw [key, h1]
  exact ⟨e.symm.dualMap.ofSubmodules _ _ hmap, fun g l => Subtype.ext (key g l)⟩
end GlobalTheory.TheRecTransport
