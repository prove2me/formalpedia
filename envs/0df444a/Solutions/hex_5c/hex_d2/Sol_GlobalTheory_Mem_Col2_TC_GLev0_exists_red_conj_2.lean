-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TC.GLev0.exists_red_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T22:27:45.020822+00:00
-- url     : https://prove2.me/submissions/012341bc-d9d6-41e9-8d5f-691d2d27ccd9

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_f2.hex_67.Thm_GlobalTheory_Mem_Col2_TC_GLev0_bc_conj
import Theorems.hex_cc.hex_e9.Thm_GlobalTheory_Mem_Col2_TC_GLev0_valued_conj_le
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_ae.hex_65.Thm_Formalism_L2_Pj_LawsCore_mul
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_08.hex_e3.Thm_Formalism_PairingDivisionLocalBalance_GeV_mul
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_0a.hex_26.Thm_GlobalTheory_CharVal_MaxV_mul
import Theorems.hex_35.hex_6b.Thm_GlobalTheory_CharVal_MaxV_unique
import Theorems.hex_a7.hex_05.Thm_GlobalTheory_ConjPoint_IsConj_mul
import Theorems.hex_d1.hex_f7.Thm_GlobalTheory_GO_PlTie_WtEq_unique
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_7d.hex_fb.Thm_GlobalTheory_IndefiniteRowSideFullHecke_TensorNormSquareBounds_IsTensorMap_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_fc.hex_da.Thm_GlobalTheory_JetConj_JetRel_mul
import Theorems.hex_52.hex_44.Thm_GlobalTheory_Mem_Chr_HChar_IsUnitary_mul
import Theorems.hex_61.hex_23.Thm_GlobalTheory_Mem_Chr_HChar_LevelLe_mul
import Theorems.hex_f8.hex_ed.Thm_GlobalTheory_Mem_Chr_HChar_ResEta_mul
import Theorems.hex_89.hex_51.Thm_GlobalTheory_Mem_Chr_HChar_TrivOn_mul
import Theorems.hex_ee.hex_fe.Thm_GlobalTheory_Mem_Chr_HChar_UnrAt_mul
import Theorems.hex_8f.hex_90.Thm_GlobalTheory_Mem_Col2_HasRes_unique
import Theorems.hex_67.hex_cc.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_congr
import Theorems.hex_c0.hex_80.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_mul
import Theorems.hex_38.hex_6a.Thm_GlobalTheory_Mem_Col2_LevRead_IsRed_unique
import Theorems.hex_66.hex_ae.Thm_GlobalTheory_Mem_Col2_LevRead_exists_isRed
import Theorems.hex_cf.hex_9c.Thm_GlobalTheory_Mem_Col2_LevRead_isRed_one
import Theorems.hex_16.hex_42.Thm_GlobalTheory_Mem_Col2_Reads_mul
import Theorems.hex_5e.hex_23.Thm_GlobalTheory_MulPull_HasGen_mul
import Theorems.hex_65.hex_eb.Thm_GlobalTheory_MulSplit_IsG_mul
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_90.hex_c2.Thm_GlobalTheory_PairingLevels_Rep_mul
import Theorems.hex_18.hex_3c.Thm_GlobalTheory_ThetaConj_CjF_mul
import Theorems.hex_e5.hex_52.Thm_GlobalTheory_ThetaConj_CjF_unique
import Theorems.hex_89.hex_d2.Thm_GlobalTheory_ThetaConj_Comm_mul
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_eb.hex_6a.Thm_GlobalTheory_WeilMul_CommV_mul
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_cb.hex_05.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution (S : StepLevel F E σ J T f bad) {w : HeightOneSpectrum (𝓞 E)} (hw : w.under (𝓞 F) = v)
    (hL : ∀ y, y ∈ latS (F := F) (v.adicCompletion F) (intV E v) S.Lb ↔ ∀ b, y b ∈ intV E v)
    {k x : GL (Fin n) (AfE F E)} (hk : bc (prV (E := E) v) k = 1) (hx : x ∈ S.U) :
    ∃ A : GL (Fin n) (𝓞 E ⧸ w.asIdeal), IsRed w (k⁻¹ * x⁻¹ * k) A.1 ∧ IsRed w x (A⁻¹).1 := by
  have einv : (k⁻¹ * x⁻¹ * k)⁻¹ = k⁻¹ * x * k := by group
  obtain ⟨A, hA⟩ := exists_isRed (P := w) (x := k⁻¹ * x⁻¹ * k) (valued_conj_le S hw hL hk (inv_mem hx))
    (by rw [einv]; exact valued_conj_le S hw hL hk hx)
  obtain ⟨A', hA'⟩ := exists_isRed (P := w) (x := k⁻¹ * x * k) (valued_conj_le S hw hL hk hx)
    (by rw [← einv, inv_inv]; exact valued_conj_le S hw hL hk (inv_mem hx))
  have h4 := hA'.mul hA
  rw [← einv, inv_mul_cancel] at h4
  have e1 : A' = A⁻¹ := eq_inv_of_mul_eq_one_left (Units.ext (h4.unique isRed_one))
  exact ⟨A, hA, e1 ▸ hA'.congr hw (bc_conj hk x)⟩
end GlobalTheory.Mem.Col2.TC.GLev0
