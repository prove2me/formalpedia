-- Prove2me | solution 1 for GlobalTheory.Mem.GroupLoc.Dual.condAt_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T22:49:56.473827+00:00
-- url     : https://prove2.me/submissions/0d485131-3557-45a8-a0fa-6bf7983c4a3e

import Mathlib
import Definitions.hex_26.hex_76.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymAllowed
import Definitions.hex_9c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DimPartsAtIffBadAndOff
import Definitions.hex_b8.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjIdempotentSubOneMemPlaceIdeal
import Definitions.hex_ab.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormMiddleSymmetricFrameNotOneAt
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianE0SymmetricFrame
import Definitions.hex_ed.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnipotentDualVectorPairingSymmetricFrameModPlace
import Definitions.hex_47.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagDualVectorPairingSymmetricFrameModPlace
import Definitions.hex_06.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianZ0SymmetricFrame
import Definitions.hex_4b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InModIffForallPlaceMemSpanModulo
import Definitions.hex_ea.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPositionColumnCondIffCongruenceConj
import Theorems.hex_a3.hex_a8.Thm_GlobalTheory_Mem_GroupLoc_Dual_pres_w
import Theorems.hex_6f.hex_ec.Thm_GlobalTheory_Mem_GroupLoc_Dual_modW_mono
import Theorems.hex_d9.hex_f1.Thm_CrisExtensionUnit_Bridge_CrisLoc_CrisExtensionUnitLemmas_key
import Theorems.hex_9f.hex_9b.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_zero
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_42.hex_7f.Thm_Formalism_IndefR_Cx_CxData_HeckeRowsC_key
import Theorems.hex_30.hex_58.Thm_Formalism_IndefR_Cx_CxData_HeckeWC_key
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero
import Theorems.hex_e3.hex_49.Thm_Formalism_L2_SG_Pf_unitaryCongruence_K_inv
import Theorems.hex_e4.hex_47.Thm_Formalism_L2_SG_Pf_unitaryCongruence_inv_id
import Theorems.hex_2f.hex_78.Thm_Formalism_L2_SG_Pf_unitaryCongruence_lt_sub
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_ac.hex_09.Thm_Formalism_NormUnitaryCountingLemmas_CoefficientBoundLemmas_key
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_50.hex_8a.Thm_GlobalTheory_AmpleLocal_Sc_zero
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_b2.hex_c2.Thm_GlobalTheory_TypeDatumRefactor_key
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_73.hex_94.Thm_PI_ET_HornW_key
import Theorems.hex_eb.hex_f9.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_key
import Theorems.hex_0b.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_zero
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.AutomorphicEvaluation Formalism.L2.DIV Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ConcreteSettingExists MeasureTheory NumberField IsDedekindDomain GlobalTheory.Mem GlobalTheory.Mem.SRe
open scoped TensorProduct Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GroupLoc GlobalTheory.Mem.GroupLoc.Dual
open GlobalTheory.SeeConjRead (flagV)
open Formalism.L2.SG.Pf.unitaryCongruence GlobalTheory.Mem.SymChar GlobalTheory.Mem.SymFrame GlobalTheory.DimPartsCompare
variable {D : D7} (X : HidaSetting D)
namespace GlobalTheory.Mem.GroupLoc.Dual
theorem _root_.solution (w : HeightOneSpectrum (𝓞 D.host.E)) {x : X.B.I.Gf} (hx : x ∈ X.B.I.Kset) (h : CondAt X w x) :
    CondAt X w x⁻¹ := by
  obtain ⟨h1, h2, h3⟩ := h
  have key : ∀ (S : Set (VA X.B.I)) (y : VA X.B.I), (∀ s ∈ S, GroupLoc.ModW X w S ((X.B.I.fmat x⁻¹ - 1) *ᵥ s)) →
      GroupLoc.ModW X w S ((X.B.I.fmat x - 1) *ᵥ y) → GroupLoc.ModW X w S ((X.B.I.fmat x⁻¹ - 1) *ᵥ y) := fun S y hS hy => by
    rw [inv_id]
    exact neg_mem (pres_w X w (K_inv _ hx) S hS hy)
  have e1 : ∀ m : ℕ, ∀ a : Fin D.R.rS, a.1 < m →
      GroupLoc.ModW X w (X.e0 '' {b | b.1 < a.1}) ((X.B.I.fmat x⁻¹ - 1) *ᵥ X.e0 a) := by
    intro m
    induction m with
    | zero => intro a h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro a ha
      refine key _ _ ?_ (h1 a)
      rintro _ ⟨b, hb, rfl⟩
      have hb' : b.1 < a.1 := hb
      exact modW_mono X (Set.image_mono (lt_sub hb'.le)) (ih b (by omega))
  have e3 : ∀ m : ℕ, ∀ i : Fin D.R.k, i.1 < m →
      GroupLoc.ModW X w (Set.range X.e0 ∪ X.bw '' {j | j.1 < i.1}) ((X.B.I.fmat x⁻¹ - 1) *ᵥ X.bw i) := by
    intro m
    induction m with
    | zero => intro a h; exact absurd h (Nat.not_lt_zero _)
    | succ m ih =>
      intro i hi
      refine key _ _ ?_ (h3 i)
      rintro _ (⟨b, rfl⟩ | ⟨j, hj, rfl⟩)
      · exact modW_mono X ((Set.image_subset_range _ _).trans Set.subset_union_left) (e1 _ b (Nat.lt_succ_self _))
      · have hj' : j.1 < i.1 := hj
        exact modW_mono X (Set.union_subset_union_right _ (Set.image_mono (lt_sub hj'.le))) (ih j (by omega))
  refine ⟨fun a => e1 _ a (Nat.lt_succ_self _), key _ _ ?_ h2, fun i => e3 _ i (Nat.lt_succ_self _)⟩
  rintro _ ⟨b, rfl⟩
  exact modW_mono X (Set.image_subset_range _ _) (e1 _ b (Nat.lt_succ_self _))
end GlobalTheory.Mem.GroupLoc.Dual
