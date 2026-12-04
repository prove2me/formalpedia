-- Prove2me | solution 1 for Formalism.IndefR.Fin.LevelGroupLemmas.Lat.frMapAdj_genE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:45:46.087171+00:00
-- url     : https://prove2.me/submissions/98322cd6-c6bb-4fed-a6b7-aec73a1572f8

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_e5.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_PlaceS
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
import Definitions.hex_8d.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_InfPartOfSplitIdem
import Theorems.hex_75.hex_32.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_toEAf_liftE
import Theorems.hex_64.hex_85.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_frMapAdj_eq
import Theorems.hex_53.hex_dd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mul_vecMulVec_mul
import Theorems.hex_cb.hex_47.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_sR_sR
import Theorems.hex_97.hex_c1.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_GIE_GE
import Theorems.hex_54.hex_cd.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_GE_sR
import Theorems.hex_fe.hex_5b.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_adjO_toEAf
import Theorems.hex_98.hex_c6.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_vecMulVec_transpose
import Theorems.hex_9e.hex_cb.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_map_smul_vecMulVec
import Theorems.hex_fb.hex_fe.Thm_Reformulated_AutPerF_AcrisZero_map_map
import Theorems.hex_80.hex_66.Thm_Reformulated_AutPerF_Acris_map_map
import Theorems.hex_05.hex_9b.Thm_Reformulated_AutPerF_AinfInv_map_map
import Theorems.hex_8e.hex_96.Thm_Reformulated_AutPerF_Ainf_map_map
import Theorems.hex_0e.hex_c4.Thm_Reformulated_AutPerF_BcrisPlus_map_map
import Theorems.hex_79.hex_f6.Thm_Reformulated_AutPerF_Bcris_map_map
import Theorems.hex_fb.hex_8f.Thm_Reformulated_AutPerF_BdR_map_map
import Theorems.hex_93.hex_55.Thm_Reformulated_AutPerF_Bst_map_map
import Theorems.hex_3c.hex_9b.Thm_Reformulated_AutPerF_PFlat_map_map
import Theorems.hex_82.hex_bd.Thm_Reformulated_AutPerF_Tilt_map_map
import Theorems.hex_d8.hex_d6.Thm_Reformulated_AutPerF_tateModule_map_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin Formalism.IndefR.Fin.LevelGroupLemmas Formalism.IndefR.Fin.LevelGroupLemmas.Lat
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (S T : HSp D) (ΛS : Submodule (𝓞 D.host.E) (Fin S.rank → D.host.E))
  (ΛT : Submodule (𝓞 D.host.E) (Fin T.rank → D.host.E))
variable {S T ΛS ΛT}
set_option maxHeartbeats 2000000
namespace Formalism.IndefR.Fin.LevelGroupLemmas.Lat
theorem _root_.solution {βS : GL (Fin S.rank) (EAf D)} {βT : GL (Fin T.rank) (EAf D)} (c : EAf D)
    (τ : Fin T.rank → EAf D) (σ : Fin S.rank → EAf D) :
    frMapAdj S T βS βT (genE c τ σ) = sR D c • Matrix.vecMulVec
      (((βS⁻¹ : GL (Fin S.rank) (EAf D)) : Matrix (Fin S.rank) (Fin S.rank) (EAf D)) *ᵥ σ)
      (Matrix.vecMul (Matrix.vecMul (fun k => sR D (τ k)) (GE T)) (βT : Matrix (Fin T.rank) (Fin T.rank) (EAf D))) := by
  have hW : (genE c τ σ).map (toEAf D) = c • Matrix.vecMulVec τ (Matrix.vecMul (fun k => sR D (σ k)) (GE S)) := by
    unfold genE; rw [Matrix.map_map]; ext i j; exact toEAf_liftE _
  rw [frMapAdj_eq, adjO_toEAf, hW, map_smul_vecMulVec, vecMulVec_transpose, mul_vecMulVec_mul, mul_vecMulVec_mul]
  congr 2
  have e1 : (fun j => sR D (Matrix.vecMul (fun k => sR D (σ k)) (GE S) j)) = (GE S) *ᵥ σ := by
    funext j
    rw [RingHom.map_vecMul, ← Matrix.vecMul_transpose, ← GE_sR]
    congr 1
    funext k; exact sR_sR _
  rw [e1, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, GIE_GE, Matrix.mul_one]
end Formalism.IndefR.Fin.LevelGroupLemmas.Lat
