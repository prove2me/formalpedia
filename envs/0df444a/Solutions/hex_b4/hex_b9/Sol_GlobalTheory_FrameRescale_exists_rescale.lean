-- Prove2me | solution 1 for GlobalTheory.FrameRescale.exists_rescale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T19:47:23.309483+00:00
-- url     : https://prove2.me/submissions/50abf345-e1e1-4f12-8633-94d1bbe1eb93

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_4f.hex_9f.Def_Formalism_LocalToGlobal_IndefiniteReal_EvalTieTOne
import Definitions.hex_95.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalEmbedding
import Definitions.hex_a3.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RowLevelMatch
import Definitions.hex_d2.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__DiscreteSeriesClassificationIff_9075060b63dba916
import Definitions.hex_66.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiagGLConjApply
import Definitions.hex_c1.hex_56.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemHatIffOfSelfDual
import Definitions.hex_ec.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFrameRescaleConjReductionsDiagonal
import Theorems.hex_b9.hex_1d.Thm_GlobalTheory_FrameRescale_exists_unit_res
import Theorems.hex_2a.hex_0b.Thm_GlobalTheory_FrameRescale_upperLeftBlock_diagonal_conj_eq
import Theorems.hex_2f.hex_6a.Thm_GlobalTheory_FrameRescale_intGL_diagGL_val
import Theorems.hex_c0.hex_d7.Thm_GlobalTheory_FrameRescale_frGL_mul
import Theorems.hex_f8.hex_d2.Thm_GlobalTheory_FrameRescale_bc_conj
import Theorems.hex_ec.hex_8a.Thm_Formalism_FourierDecayAlt_P_B2x3_Grp_val_mul
import Theorems.hex_e8.hex_50.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_dn
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_2d.hex_cb.Thm_Formalism_L2_DIV_redFn_frGL
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_20.hex_27.Thm_GlobalTheory_SeeConjRead_diagGL_inv
import Theorems.hex_d5.hex_46.Thm_GlobalTheory_SeeConjRead_diagGL_val
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.AutomorphicEvaluation Formalism.L2.SG.RowDict Formalism.L2.SG.RowsJoinPinned Formalism.L2.SG.RowLevelMatch Formalism.L2.SG.PoincareInHH.PoincareSetting MeasureTheory NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.SeeConjRead
noncomputable section
open GlobalTheory GlobalTheory.FrameRescale
open Matrix
variable {D : D7}
local notation "𝒪" => Formalism.L2.Herm.intAf D.host.F D.host.E
set_option maxHeartbeats 1000000
namespace GlobalTheory.FrameRescale
theorem _root_.solution : ∀ {D : D7} {n r : ℕ} (hr : r ≤ n) (β : GL (Fin n) (EAf D)) (Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)), IsFrame β Λ → ∀ (Pg : Finset (Pl D.host.E)) (d : ∀ PP : Pl D.host.E, Fin r → (kP PP)ˣ), ∃ β' : GL (Fin n) (EAf D), IsFrame β' Λ ∧ (∀ M, M ∈ St β' ↔ M ∈ St β) ∧ ∀ PP ∈ Pg, ∀ M ∈ St β, upperLeftBlock hr (redFn β' PP M) = (diagGL (d PP))⁻¹ * upperLeftBlock hr (redFn β PP M) * diagGL (d PP) := by
  intro D n r hr β Λ hβ Pg d
  classical
  let dn : ∀ PP : Formalism.L2.DIV.Pl D.host.E, Fin n → (Formalism.L2.DIV.kP PP)ˣ :=
    fun PP j => if h : j.val < r then d PP ⟨j.val, h⟩ else 1
  choose u hu using fun j : Fin n => exists_unit_res (D := D) Pg (fun PP => dn PP j)
  refine ⟨β * Formalism.L2.DIV.intGL D.host.F D.host.E n (diagGL u), ?_, ?_, ?_⟩
  · intro x
    rw [hβ x]
    have hinv : ((β * Formalism.L2.DIV.intGL D.host.F D.host.E n (diagGL u))⁻¹).val = Matrix.diagonal (fun i => ((((u i)⁻¹ : (Formalism.L2.Herm.intAf D.host.F D.host.E)ˣ) : (Formalism.L2.Herm.intAf D.host.F D.host.E)) : EAf D)) *
          (β⁻¹).val := by
      rw [_root_.mul_inv_rev, Units.val_mul, ← map_inv, diagGL_inv, intGL_diagGL_val]
    rw [hinv]
    refine forall_congr' fun i => ?_
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_diagonal]
    have hm : ((u i : (Formalism.L2.Herm.intAf D.host.F D.host.E)) : EAf D) * ((((u i)⁻¹ : (Formalism.L2.Herm.intAf D.host.F D.host.E)ˣ) : (Formalism.L2.Herm.intAf D.host.F D.host.E)) : EAf D) = 1 := congrArg Subtype.val (u i).mul_inv
    constructor
    · intro h
      exact Subring.mul_mem _ ((u i)⁻¹ : (Formalism.L2.Herm.intAf D.host.F D.host.E)ˣ).val.2 h
    · intro h
      have h2 := Subring.mul_mem _ (u i).val.2 h
      rwa [← mul_assoc, hm, one_mul] at h2
  · intro M
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨diagGL u * y * (diagGL u)⁻¹, (frGL_mul β (diagGL u) y).symm⟩
    · rintro ⟨y, rfl⟩
      refine ⟨(diagGL u)⁻¹ * y * diagGL u, ?_⟩
      rw [frGL_mul]
      congr 1
      group
  · intro PP hPP M hM
    obtain ⟨y, rfl⟩ := hM
    have e1 : Formalism.L2.DIV.frGL β y =
        Formalism.L2.DIV.frGL (β * Formalism.L2.DIV.intGL D.host.F D.host.E n (diagGL u)) ((diagGL u)⁻¹ * y * diagGL u) := by
      rw [frGL_mul]
      congr 1
      group
    have hred : Formalism.UG.bc (Formalism.L2.DIV.resS D.host.F PP) (diagGL u) = diagGL (dn PP) := by
      apply Units.ext
      ext i j
      show Formalism.L2.DIV.resS D.host.F PP (((diagGL u : GL (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E)) : Matrix (Fin n) (Fin n) (Formalism.L2.Herm.intAf D.host.F D.host.E)) i j) =
        ((diagGL (dn PP) : GL (Fin n) (Formalism.L2.DIV.kP PP)) : Matrix (Fin n) (Fin n) (Formalism.L2.DIV.kP PP)) i j
      rw [diagGL_val, diagGL_val, Matrix.diagonal_apply, Matrix.diagonal_apply]
      split_ifs with h
      · subst h
        exact hu i PP hPP
      · exact map_zero _
    have e2 : Formalism.L2.DIV.redFn (β * Formalism.L2.DIV.intGL D.host.F D.host.E n (diagGL u)) PP (Formalism.L2.DIV.frGL β y) =
        (diagGL (dn PP))⁻¹ * Formalism.L2.DIV.redFn β PP (Formalism.L2.DIV.frGL β y) * diagGL (dn PP) := by
      have e3 := Formalism.L2.DIV.redFn_frGL (β * Formalism.L2.DIV.intGL D.host.F D.host.E n (diagGL u)) PP ((diagGL u)⁻¹ * y * diagGL u)
      have e4 := Formalism.L2.DIV.redFn_frGL β PP y
      rw [← e1] at e3
      rw [e3, e4, bc_conj, hred]
    refine (congrArg (Formalism.L2.DIV.upperLeftBlock hr) e2).trans (upperLeftBlock_diagonal_conj_eq hr (dn PP) (d PP) (fun i => ?_) _)
    show (if h : (Fin.castLE hr i).val < r then d PP ⟨(Fin.castLE hr i).val, h⟩ else 1) = d PP i
    rw [dif_pos (show (Fin.castLE hr i).val < r from i.2)]
    rfl
end GlobalTheory.FrameRescale
