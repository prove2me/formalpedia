-- Prove2me | solution 1 for GlobalTheory.ThK.ConeEuler.unitAt_unitArch_of_mem_idelesAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:26:46.088748+00:00
-- url     : https://prove2.me/submissions/1c94db10-077e-464b-af14-76b513246820

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
import Theorems.hex_50.hex_b7.Thm_GlobalTheory_ThK_ConeEuler_idemUnit_eq_one_of_at
import Theorems.hex_e2.hex_be.Thm_GlobalTheory_ThK_ConeEuler_idemUnit_eq_self_of_at
import Theorems.hex_2c.hex_89.Thm_GlobalTheory_ArchUniq_evI_eq_evIHom
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_0e.hex_68.Thm_GlobalTheory_LatVac_evFin_liftV
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_7c.hex_a0.Thm_GlobalTheory_ThK_evI_realAd_one
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.ThK.ConeEuler
theorem _root_.solution (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (l : (AE F E)ˣ) :
    (∀ v : Pl F, l ∈ idelesAt E (evFin F v) → unitAt E v l = l ∧ unitArch F E l = 1 ∧ ∀ w : Pl F, w ≠ v → unitAt E w l = 1) ∧
    (l ∈ idelesAt E (evI F) → unitArch F E l = l ∧ ∀ v : Pl F, unitAt E v l = 1) := by
  refine ⟨fun v hl => ⟨?_, ?_, fun w hw => ?_⟩, fun hl => ⟨?_, fun v => ?_⟩⟩
  · exact idemUnit_eq_self_of_at _ _ hl (by rw [map_sub, map_one, eFin, GlobalTheory.LatVac.evFin_liftV, sub_self])
  · exact idemUnit_eq_one_of_at _ _ hl (map_zero (evalV F v))
  · exact idemUnit_eq_one_of_at _ _ hl (evalV_singleFin_ne (Ne.symm hw) 1)
  · exact idemUnit_eq_self_of_at _ _ hl (by
      rw [GlobalTheory.ArchUniq.evI_eq_evIHom, map_sub, map_one, ← GlobalTheory.ArchUniq.evI_eq_evIHom, eInf, evI_realAd_one, sub_self])
  · exact idemUnit_eq_one_of_at _ _ hl (map_zero (InfiniteAdeleRing.ringEquiv_mixedSpace F))
end GlobalTheory.ThK.ConeEuler
