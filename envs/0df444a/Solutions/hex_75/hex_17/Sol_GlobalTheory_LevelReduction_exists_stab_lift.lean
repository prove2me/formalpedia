-- Prove2me | solution 1 for GlobalTheory.LevelReduction.exists_stab_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:40:10.664088+00:00
-- url     : https://prove2.me/submissions/1a06ddef-3113-4d14-b089-e42659147313

import Mathlib
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_47.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulEqOneOfCovolumeIdentity
import Definitions.hex_59.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeoLevelActionIffGeoAct
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelGroupLiftExists
import Definitions.hex_1b.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeBasisHermitianSpaceStatement
import Definitions.hex_d1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompletedLatticeStabilizerIffBasisIntegralStatement
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_49.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PrincipalLevelEqHalfMarkingStabilizer
import Definitions.hex_35.hex_56.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLevelSubgroup
import Definitions.hex_e7.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryPart
import Theorems.hex_22.hex_e1.Thm_GlobalTheory_LevelReduction_map_eq_of_smul_eq
import Theorems.hex_27.hex_da.Thm_GlobalTheory_LevelReduction_exists_half_idem
import Theorems.hex_49.hex_ac.Thm_GlobalTheory_LevelReduction_exists_unitary_part
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_35.hex_6c.Thm_Formalism_L2_DIV_frGL_pullFr
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_d3.hex_1b.Thm_GlobalTheory_GeoActCompare_resI_oToS
import Theorems.hex_c1.hex_f2.Thm_GlobalTheory_GeoLevel_finR_rfl
import Theorems.hex_3e.hex_0f.Thm_GlobalTheory_GeoLevel_isBaseFrame_of_isLatBasis
import Theorems.hex_6e.hex_56.Thm_GlobalTheory_IdemSupport_mem_GfC_of_suppF
import Theorems.hex_9f.hex_02.Thm_GlobalTheory_IdemSupport_parts_cA
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_21.hex_e4.Thm_GlobalTheory_LevSplit_finE_mem_UA
import Theorems.hex_ba.hex_cc.Thm_GlobalTheory_LevSplit_finSw_cA
import Theorems.hex_37.hex_f8.Thm_GlobalTheory_LevSplit_sigR_int
import Theorems.hex_f7.hex_41.Thm_GlobalTheory_LevSplit_supp_fin
import Theorems.hex_b2.hex_aa.Thm_GlobalTheory_ParahoricLift_conj_inv_part
import Theorems.hex_74.hex_cb.Thm_GlobalTheory_ParahoricLift_hatL_selfDual
import Theorems.hex_14.hex_8e.Thm_GlobalTheory_ParahoricLift_mem_St_of_part
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
noncomputable section
open GlobalTheory GlobalTheory.LevelReduction
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj
open Formalism.L2.DIV (oToS idS frGL St pullFr)
open Formalism.IndefR.Lev (finE swapAE EAf)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level)
open GlobalTheory.LevSplit GlobalTheory.IdemSupport GlobalTheory.ParahoricLift GlobalTheory.GeoActCompare
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E}
namespace GlobalTheory.LevelReduction
theorem _root_.solution (l : Level H) {V : HSp D} {β : GL (Fin V.rank) (EAf D)}
    (hβ : GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts.IsLatBasis V rfl β) (Y₀ : Matrix (Fin V.rank) (Fin V.rank) (𝓞 D.host.E))
    (hY₀ : IsUnit (Ideal.Quotient.mk l.Mb Y₀.det)) :
    ∃ κ ∈ GfC V, ∃ h : GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts.finR V rfl κ ∈ St β,
      (pullFr β ⟨_, h⟩).1.map (resI D.host.F l.Mb (half_ne_bot l)) = Y₀.map (Ideal.Quotient.mk l.Mb) := by
  have hB := GlobalTheory.GeoLevel.isBaseFrame_of_isLatBasis V β hβ
  obtain ⟨e, p, he, he', hinf, hp, hres, hdiv⟩ := exists_half_idem l
  have hpp : p * p = p := Subtype.ext (by
    show (p : EAf D) * p = p
    rw [hp, ← RingHom.map_mul, he])
  obtain ⟨u, hu⟩ := hdiv _ hY₀
  obtain ⟨Y, hY⟩ : ∃ Y, Y = Y₀.map (oToS D.host.F D.host.E) := ⟨_, rfl⟩
  have hu' : u * Y.det = p := by
    rw [hY, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
    exact hu
  have hmm := conj_inv_part β p u Y hu' hpp
  rw [hp] at hmm
  obtain ⟨κ, hs, hκ⟩ := exists_unitary_part V he he' hinf _ _ hmm
  have hsf := supp_fin V (f := e + cA D e) hs
  rw [← hp] at hκ
  have hf : finSw D (e + cA D e) = p + Formalism.UG.sigR D.sp.cm.sig (Formalism.L2.Herm.Af D.host.F) p := by
    rw [RingHom.map_add, finSw_cA, hp]
  have hSt : finE V κ ∈ St β :=
    mem_St_of_part D.sp.cm.sig V.gram _ β hB.1 (hatL_selfDual hB) p u hpp (sigR_int p.2) Y hu' (finE V κ)
      (finE_mem_UA V κ) _ hf hsf hκ
  have hSt' : GlobalTheory.IndefiniteRowSideFullHecke.LatticeBasisLifts.finR V rfl κ ∈ St β := by rw [GlobalTheory.GeoLevel.finR_rfl]; exact hSt
  refine ⟨κ, mem_GfC_of_suppF V (f := e + cA D e) ?_ hs, hSt', ?_⟩
  · rw [map_add, (parts_cA e).1, hinf, map_zero, add_zero]
  · have h1 := (Formalism.L2.DIV.frGL_pullFr β ⟨_, hSt'⟩).trans (GlobalTheory.GeoLevel.finR_rfl V κ)
    rw [← h1] at hκ
    rw [map_eq_of_smul_eq _ β _ p hres _ Y hκ, hY]
    exact Matrix.ext fun i j => resI_oToS l.Mb (half_ne_bot l) _
end GlobalTheory.LevelReduction
