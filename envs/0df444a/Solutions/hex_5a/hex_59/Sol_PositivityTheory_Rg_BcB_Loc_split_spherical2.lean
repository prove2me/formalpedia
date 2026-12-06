-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.Loc.split_spherical2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:53:38.573484+00:00
-- url     : https://prove2.me/submissions/3148aa30-8b1e-40ac-9611-a84383a3593f

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_e7.hex_c5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LineOppositeParabolicUnitaryLeviSectionEq
import Definitions.hex_e1.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitPlaceUnitaryLocalPointsEquivGL
import Definitions.hex_a9.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousRetractionOntoUnitaryLocalPoints
import Definitions.hex_17.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleRepIsotypicOfCentraliserFactor
import Definitions.hex_27.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_FixedVectorVanishing_FixedEqZeroOfMemISup
import Theorems.hex_44.hex_80.Thm_PositivityTheory_Rg_BcB_Loc_fixed_eq_zero_of_mem_iSup
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_bc.hex_b8.Thm_GlobalTheory_CuspRep_CompUniq_isotypic
import Theorems.hex_5c.hex_41.Thm_GlobalTheory_DefU_AutSub_isIrreducible_rep
import Theorems.hex_5c.hex_56.Thm_GlobalTheory_DefU_LocRet_exists_ret
import Theorems.hex_18.hex_d8.Thm_GlobalTheory_LFun_IsParamVec_mem_fixed
import Theorems.hex_98.hex_62.Thm_GlobalTheory_LGrp_mem_fixed
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_b4.hex_56.Thm_GlobalTheory_locU_equiv_GL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.UnitaryBC
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.Loc
namespace PositivityTheory.Rg.BcB.Loc
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
    {π : Submodule ℂ (UA E n → ℂ)} (hπ : IsAutRepU π) {w : HeightOneSpectrum (𝓞 E)} (hw : IsSplitAt w)
    (P : GlobalTheory.CuspRep.SmIrr (GL (Fin n) (w.adicCompletion E)))
    (hc : IsCompAlong π (locU n w) ((cLoc w).comp (locU n w).subtype) P.ρ) (hu : IsUnramU π w) :
    GlobalTheory.LGrp.IsSpherical P.ρ (GlobalTheory.LFun.KGL w n) := by
  let p : locU n w →* GL (Fin n) (w.adicCompletion E) := (cLoc w).comp (locU n w).subtype
  obtain ⟨e, he⟩ := GlobalTheory.locU_equiv_GL E n w hw
  have hp : Function.Surjective p := fun g => ⟨e.symm g, (he _).symm.trans (e.apply_symm_apply g)⟩
  obtain ⟨φ, hφ, hφ0, hφK⟩ := hu
  obtain ⟨hσirr, f, hf0, hfm, hf⟩ := hc
  by_contra hns

  have hfix : ∀ v, (∀ k ∈ GlobalTheory.LFun.KGL w n, P.ρ k v = v) → v = 0 := fun v hv => by
    by_contra hv0
    exact hns ((Submodule.ne_bot_iff _).2 ⟨v, GlobalTheory.LGrp.mem_fixed.2 hv, hv0⟩)
  let Ψ : GlobalTheory.DefU.AutSub E n := ⟨π, hπ⟩
  let τ : Representation ℂ (locU n w) P.V := P.ρ.comp p

  have hirr : τ.IsIrreducible := by
    obtain ⟨h0, h1⟩ := (GlobalTheory.CuspRep.isIrreducible_iff _).1 hσirr
    refine (GlobalTheory.CuspRep.isIrreducible_iff _).2 ⟨h0, fun Y hY => h1 Y fun g v hv => ?_⟩
    obtain ⟨x, rfl⟩ := hp g
    exact hY x v hv
  let F : τ.IntertwiningMap (Ψ.rep.comp (locU n w).subtype) :=
    ⟨f.codRestrict _ hfm, fun x => LinearMap.ext fun v => Subtype.ext (hf x v)⟩
  have hF0 : F ≠ 0 := fun h => hf0 (LinearMap.ext fun v => congrArg Subtype.val (DFunLike.congr_fun h v))
  obtain ⟨r, -, -, hr⟩ := GlobalTheory.DefU.LocRet.exists_ret E n w
  have htop : (⨆ i : τ.IntertwiningMap (Ψ.rep.comp (locU n w).subtype), LinearMap.range i.toLinearMap) = ⊤ :=
    (GlobalTheory.CuspRep.CompUniq.isotypic (UA E n) (locU n w) Ψ.V P.V P.V Ψ.rep (locU n w).subtype τ τ
      Ψ.isIrreducible_rep hirr hirr (fun g => ⟨r g, fun y => hr g y⟩) F hF0).1
  have key := fixed_eq_zero_of_mem_iSup (Ψ.rep.comp (locU n w).subtype) τ hirr
    (fun i : τ.IntertwiningMap (Ψ.rep.comp (locU n w).subtype) => i.toLinearMap)
    (fun i g x => Representation.IntertwiningMap.isIntertwining _ _ i g x)
    (((GlobalTheory.LFun.KGL w n).comap p : Subgroup (locU n w)) : Set (locU n w))
    (fun v hv => hfix v fun k hk => by
      obtain ⟨x, rfl⟩ := hp k
      exact hv x hk)
    ⟨φ, hφ⟩ (htop ▸ Submodule.mem_top) (fun k hk => Subtype.ext (hφK k.1 k.2 hk))
  exact hφ0 (congrArg Subtype.val key)
end PositivityTheory.Rg.BcB.Loc
