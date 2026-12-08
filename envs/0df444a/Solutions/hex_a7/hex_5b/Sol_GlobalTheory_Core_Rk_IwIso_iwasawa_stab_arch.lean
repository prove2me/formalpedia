-- Prove2me | solution 1 for GlobalTheory.Core.Rk.IwIso.iwasawa_stab_arch
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T01:58:42.157502+00:00
-- url     : https://prove2.me/submissions/9decec6a-68b3-4ad1-9323-febfa67b819b

import Definitions.hex_eb.hex_49.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PrinInf
import Definitions.hex_c0.hex_60.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsThetaFam
import Definitions.hex_be.hex_8f.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_SkewGramHalfModule
import Definitions.hex_d7.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsNormLeHeightPow_a73f111d375ada63
import Definitions.hex_19.hex_d0.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_PairwiseDisjointCell
import Definitions.hex_64.hex_7b.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HeckeLPartialContinuationHolds
import Definitions.hex_81.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDoubledHermitianSpaceRealPlace
import Definitions.hex_0b.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicColumnsRingIsoComplexStatement
import Definitions.hex_41.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittHyperbolicIsotropicColumnsAtRealPlaceStatement
import Definitions.hex_2f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemWittStabilizerOfKeepsIsotropicRealPlacesStatement
import Definitions.hex_cc.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaDecompositionIsotropicStabilizerArchimedean
import Theorems.hex_ec.hex_c3.Thm_GlobalTheory_Core_Rk_IwIso_iso_arch
import Theorems.hex_97.hex_b6.Thm_GlobalTheory_Core_Rk_IwIso_mem_stab_of_arch
import Theorems.hex_04.hex_ad.Thm_GlobalTheory_Core_Rk_IwIso_glue
import Theorems.hex_cb.hex_14.Thm_GlobalTheory_Core_Rk_IwIso_local_at_arch
import Theorems.hex_a8.hex_2a.Thm_GlobalTheory_Core_Rk_IwIso_mem_stabArch_of
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_19.hex_0e.Thm_GlobalTheory_AdelicU_mem_levelOpen
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.IwIso
open GlobalTheory.AdelicU Formalism.UG
set_option maxHeartbeats 2000000
namespace GlobalTheory.Core.Rk.IwIso
theorem _root_.solution : ∀ (D : D7) (T T₀ : HSp D) (r : ℕ) (d : HypDec T T₀ r) (b : GL (Fin T.rank) (AE D)), IsMaj T b → ∀ y ∈ GinfC T, ∃ q ∈ stab d, ∃ k ∈ Kmax T b, q ∈ GinfC T ∧ y = q * k := by
  intro D T T₀ r d b hb y hy
  have hloc := fun w : InfinitePlace D.host.F => local_at_arch (isCMExt_host D) T.gram w _ (hb w).choose
    (hb w).choose_spec _ (iso_arch d w) (matHom _ D.sp.cm.sig T.gram (projArch D.sp.cm.sig T.gram w y))
    (projArch D.sp.cm.sig T.gram w y).2
  choose kk hk hk1 hβ using hloc
  obtain ⟨k, hkw, hkf⟩ := glue D.sp.cm.sig T.gram (fun w => ⟨kk w, hk w⟩)
  have hfk : finHom T k = 1 := by
    have e : finHom T k = GlobalTheory.AdelicU.matHom (Af D.host.F) D.sp.cm.sig T.gram (projFin D.sp.cm.sig T.gram k) := rfl
    rw [e, hkf, map_one]
  refine ⟨y * k⁻¹, ?_, k, ?_, ?_, by group⟩
  · refine mem_stab_of_arch d _ ?_ fun w => ?_
    · show finHom T (y * k⁻¹) = 1
      rw [map_mul, map_inv, hfk, inv_one, mul_one]
      exact hy
    · obtain ⟨β, h⟩ := hβ w
      refine ⟨β, ?_⟩
      rw [MonoidHom.map_mul (projArch D.sp.cm.sig T.gram w), MonoidHom.map_inv (projArch D.sp.cm.sig T.gram w), hkw w,
        MonoidHom.map_mul]
      exact h
  · rw [Kmax, levelAll, Subgroup.mem_inf, mem_levelOpen, Subgroup.mem_iInf]
    refine ⟨fun v => ?_, fun w => ?_⟩
    · rw [← projFinLoc_projFin, hkf, map_one]
      exact one_mem _
    · refine Subgroup.mem_comap.2 ?_
      have h3 := mem_stabArch_of D.sp.cm.sig T.gram w _ ⟨kk w, hk w⟩ (hk1 w)
      rw [← hkw w] at h3
      exact h3
  · show finHom T (y * k⁻¹) = 1
    rw [map_mul, map_inv, hfk, inv_one, mul_one]
    exact hy
end GlobalTheory.Core.Rk.IwIso
