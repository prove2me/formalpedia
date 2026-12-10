-- Prove2me | solution 1 for GlobalTheory.PDivGroup.ker_relFrob_le_of_residueField
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-10T15:18:58.20651+00:00
-- url     : https://prove2.me/submissions/e7c2c498-c283-4d7e-aae9-353554f578b2

import Mathlib
import Definitions.hex_d8.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigExtMapRelFrobCompRigOfOmega
import Definitions.hex_39.hex_e4.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsUniquePairsToTower_c0fcb6aee1943f7a
import Definitions.hex_a1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneRanksFieldCharPStatement
import Definitions.hex_d1.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DieudonneModulesFreeFiniteStatement
import Definitions.hex_92.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackBasisStatement
import Definitions.hex_ed.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerschiebungFrobeniusKernelRange
import Theorems.hex_97.hex_3d.Thm_GlobalTheory_PDiv_ker_le_range_of_residueField
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_2c.hex_31.Thm_GlobalTheory_DeRham_IsKSValue_baseChange
import Theorems.hex_f9.hex_96.Thm_GlobalTheory_DeRham_IsLieImage_baseChange
import Theorems.hex_e9.hex_39.Thm_GlobalTheory_FamSiegel_baseChange
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_FlagTan_IsDef_baseChange
import Theorems.hex_55.hex_08.Thm_GlobalTheory_FlagTan_IsJacOrd_baseChange
import Theorems.hex_bd.hex_4b.Thm_GlobalTheory_FlagTan_IsJacVal_baseChange
import Theorems.hex_88.hex_09.Thm_GlobalTheory_FlagTan_IsKS_baseChange
import Theorems.hex_6a.hex_0f.Thm_GlobalTheory_FlagTan_IsShift_baseChange
import Theorems.hex_56.hex_dd.Thm_GlobalTheory_FlagTan_IsTanFrame_baseChange
import Theorems.hex_28.hex_13.Thm_GlobalTheory_FlagTan_IsVert_baseChange
import Theorems.hex_83.hex_73.Thm_GlobalTheory_FlagTan_IsWedgeOrd_baseChange
import Theorems.hex_18.hex_95.Thm_GlobalTheory_FlagTan_IsWedgeVal_baseChange
import Theorems.hex_c6.hex_bb.Thm_GlobalTheory_GtBaseChange_HasWeight_baseChange
import Theorems.hex_ba.hex_1d.Thm_GlobalTheory_IsBicharacter_baseChange
import Theorems.hex_f4.hex_9c.Thm_GlobalTheory_IsPerfectBicharacter_baseChange
import Theorems.hex_d6.hex_99.Thm_GlobalTheory_IsQuasiRegularSeq_baseChange
import Theorems.hex_57.hex_89.Thm_GlobalTheory_IsSymplecticBasis_baseChange
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
import Theorems.hex_18.hex_bc.Thm_GlobalTheory_KerPow_LocGen_baseChange
import Theorems.hex_26.hex_ac.Thm_GlobalTheory_PDivGroup_SemiHom_app_relFrob
import Theorems.hex_1e.hex_e8.Thm_GlobalTheory_PDivGroup_SemiHom_app_verschiebung
import Theorems.hex_9f.hex_d9.Thm_GlobalTheory_PDivGroup_SemiHom_rig_naturality
import Theorems.hex_a9.hex_c9.Thm_GlobalTheory_PDivGroup_range_rigExtMap_verschiebung_le
import Theorems.hex_09.hex_b2.Thm_GlobalTheory_PDivGroup_rigExtMap_relFrob_comp_rigOfOmega
import Theorems.hex_fd.hex_91.Thm_GlobalTheory_PolSpread_GrpModel_baseChange
import Theorems.hex_61.hex_8a.Thm_GlobalTheory_PureType_IsHomFamily_baseChange
import Theorems.hex_2c.hex_d9.Thm_GlobalTheory_Reg_Reframe_baseChange
import Theorems.hex_a3.hex_ac.Thm_GlobalTheory_SegreCoord_Loc_baseChange
import Theorems.hex_6f.hex_ce.Thm_GlobalTheory_ZM_Coord_baseChange
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct IsLocalRing
open GlobalTheory
open GlobalTheory.PDivGroup
open PDiv
variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
variable (h : (p : R) = 0) (G : PDivGroup p R)
variable [IsDomain R] [IsDiscreteValuationRing R] (h' : (p : ResidueField R) = 0)
  (bN : Function.Bijective (liftSemi (G.toBase (ResidueField R)).rig))
  (bM : Function.Bijective (liftSemi ((G.toBase (ResidueField R)).frobTwist h h').rig))
include bN bM
namespace GlobalTheory.PDivGroup
theorem _root_.solution (_ : Module.Finite R (frobTwist h G).RigExt)
    (_ : Module.Free R G.RigExt)
    (k : LinearMap.ker (rigExtMap (relFrob h' (G.baseChange (ResidueField R)))) ≤
      LinearMap.range (rigExtMap (verschiebung h' (G.baseChange (ResidueField R))))) :
    LinearMap.ker (rigExtMap (relFrob h G)) ≤ LinearMap.range (rigExtMap (verschiebung h G)) :=
  ker_le_range_of_residueField _ _ _ _ ((G.toBase (ResidueField R)).frobTwist h h').rig
    (G.toBase (ResidueField R)).rig (G.toBase (ResidueField R)).rig
    (fun z => LinearMap.range_le_ker_iff.2 (rigExtMap_relFrob_comp_rigOfOmega h G)
      (range_rigExtMap_verschiebung_le h G ⟨z, rfl⟩))
    (SemiHom.rig_naturality _ _ _ _ ((G.toBase (ResidueField R)).app_relFrob h h'))
    (SemiHom.rig_naturality _ _ _ _ ((G.toBase (ResidueField R)).app_verschiebung h h'))
    bM.1 bN.2 k
end GlobalTheory.PDivGroup
