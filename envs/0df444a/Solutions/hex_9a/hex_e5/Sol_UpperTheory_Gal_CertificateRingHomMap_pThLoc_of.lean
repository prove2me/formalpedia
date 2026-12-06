-- Prove2me | solution 1 for UpperTheory.Gal.CertificateRingHomMap.pThLoc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:45:58.644194+00:00
-- url     : https://prove2.me/submissions/d276c482-9498-4db8-9ecb-2dd7001e9eac

import Mathlib
import Definitions.hex_80.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_InvTMemSim
import Definitions.hex_20.hex_f8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ProjectiveAutomorphicHecke_PThLoc
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_f9.hex_6c.Thm_Formalism_L2_NT_IsTeich_injective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_13.hex_16.Thm_GlobalTheory_Mem_Th_RecFun_RowIsom_injective
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_aa.hex_0f.Thm_GlobalTheory_SmGL_Placing_Moves_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_3e.hex_66.Thm_UpperTheory_Gal_CertificateRingHomMap_comp_loc_of_apart
import Theorems.hex_58.hex_01.Thm_UpperTheory_Gal_CertificateRingHomMap_guf_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.DefU GlobalTheory.PRep Formalism.L2.Host GlobalTheory.HeckeGal UpperTheory.Gal.CertificateRingHomMap
open scoped Classical
namespace UpperTheory.Gal.CertificateRingHomMap
theorem _root_.solution :
    UpperTheory.Gal.CertificateRingHomMap.LocComm → UpperTheory.Gal.CertificateRingHomMap.OfUBij → UpperTheory.Gal.CertificateRingHomMap.ThLoc := by
  intro _ hB E _ _ _ n
  obtain ⟨-, hsurj⟩ := hB E n
  refine ⟨fun w hw y => ?_, fun hn x w z hz => ?_⟩
  · have hs : sim (th (loc hw y)) = 1 := by
      rw [sim_th, sim_loc, inv_one]
    obtain ⟨u, hu⟩ := hsurj _ hs
    have hmem : u.1 ∈ locU n w := by
      refine Subgroup.mem_inf.2 ⟨u.2, Subgroup.mem_iInf.2 fun u' => Subgroup.mem_iInf.2 fun h => MonoidHom.mem_ker.2 ?_⟩
      have h1 : comp u' (ofU u) = 1 := by
        rw [hu, comp_th, comp_loc_of_apart hw h, map_one]
      exact h1
    have hw' : cLoc w u.1 = invT n _ y := by
      have h1 : comp w (ofU u) = invT n _ y := by
        rw [hu, comp_th, comp_loc]
      exact h1
    have hu' : u = locF hw (invT n _ y) := by
      have h2 : (⟨u.1, hmem⟩ : locU n w) = (locE hw).symm (invT n _ y) := by
        apply (locE hw).injective
        rw [locE_apply, (locE hw).apply_symm_apply]
        exact hw'
      exact Subtype.ext (congrArg (fun t : locU n w => t.1) h2)
    show _ = ofU (locF hw _)
    rw [← hu, hu']
  · refine guf_ext (by rw [sim_th, map_inv]) fun u => ?_
    have hsym : (comp u z).valᵀ = (comp u z).val := by
      by_cases h : SameK x (cj u) w
      · rw [((hz u).1 h), transpose_smul, transpose_one]
      · rw [((hz u).2 h), Units.val_one, transpose_one]
    rw [comp_th, map_inv]
    apply Units.ext
    rw [invT_val, Matrix.coe_units_inv, Matrix.transpose_nonsing_inv, hsym]
end UpperTheory.Gal.CertificateRingHomMap
