-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Frame.trace_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-05T18:45:46.136816+00:00
-- url     : https://prove2.me/submissions/ccf5c377-6725-4ce6-b8af-f3d329c03f78

import Mathlib
import Definitions.hex_ac.hex_39.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameA
import Definitions.hex_0c.hex_22.Def_Development_WeilBound_ThetaLifts_LatticeBasics_HgtFin
import Definitions.hex_60.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAddCharSymplecticLocalLatticeEqOne
import Definitions.hex_f0.hex_bd.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FrameB
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_36.hex_89.Thm_GlobalTheory_LatVacArith_psi_int
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Frame
open scoped Matrix TensorProduct
open NumberField IsDedekindDomain Filter GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.LFun.InertChart GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Doubling
open PositivityTheory.ThKH.Iwas Hgt
open Formalism.UG (bc)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {v : Pl F}
namespace GlobalTheory.ThK.Dbl.Frame
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (hv : PsiUnr ψ v) {z : E} (hz : InD z) :
    algebraMap F (Fv F v) (Algebra.trace F E z) ∈ v.adicCompletionIntegers F := by
  refine (hv _).1 fun y hy => ?_
  have := GlobalTheory.LatVacArith.psi_int hψ (Algebra.trace F E z) (fun a => ?_) (singleFin v y) (fun u => ?_)
  · refine Eq.trans (congrArg (fun t : Af F => ψ (pairA F 0 t)) (af_ext fun u => ?_)) this
    change Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F u (singleFin v _) = _
    rw [map_mul (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F u)]
    by_cases e : u = v
    · subst e; rw [evalV_singleFin_self, evalV_singleFin_self, mul_comm]; rfl
    · rw [evalV_singleFin_ne e, evalV_singleFin_ne e, zero_mul]
  · obtain ⟨k, hk⟩ := (IsIntegrallyClosed.isIntegral_iff (R := ℤ) (K := ℚ)).1 (hz (algebraMap (𝓞 F) (𝓞 E) a))
    refine ⟨k, Eq.trans ?_ hk.symm⟩
    rw [← smul_eq_mul, ← map_smul, Algebra.trace_trace, Algebra.smul_def]
    rfl
  · change Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F u (singleFin v y) ∈ _
    by_cases e : u = v
    · subst e; rwa [evalV_singleFin_self]
    · rw [evalV_singleFin_ne e]; exact zero_mem _
end GlobalTheory.ThK.Dbl.Frame
