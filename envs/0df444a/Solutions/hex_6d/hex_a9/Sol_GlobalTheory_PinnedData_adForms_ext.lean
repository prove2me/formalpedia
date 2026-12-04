-- Prove2me | solution 1 for GlobalTheory.PinnedData.adForms_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:09:17.715479+00:00
-- url     : https://prove2.me/submissions/be8610aa-fa88-4831-ac21-70f5836aad9e

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Definitions.hex_6e.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRepsOfFiniteIndex
import Definitions.hex_10.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsFirstOfSecond
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_a2.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGaloisGe
import Definitions.hex_c2.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoeffExtRationalFormsValuesFieldStatement
import Definitions.hex_f2.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelAtEachIndexStatement
import Definitions.hex_04.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelCoefficientCompatibilityStatement
import Definitions.hex_2c.hex_18.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawOfSquaresSelfDualSplitLatticeStatement
import Definitions.hex_5c.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHarmonicCoefficientMapAtWeightsStatement
import Definitions.hex_5e.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNumberFieldHeckeCharacterSqrtNormValuesStatement
import Definitions.hex_9c.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjPrincipalFractionalIntegralIdempotentSumStatement
import Definitions.hex_03.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SelfDualVectorPairsIntegralFrameColumnsStatement
import Definitions.hex_a7.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InverseSelfDualFrameStandardSpaceIntegralStatement
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinnedData
variable {D : D7}
namespace GlobalTheory.PinnedData
theorem _root_.solution {Gr Γ : Type} [Group Gr] [Group Γ] (ι : Γ →* Gr) {Wc : Type} [NormedAddCommGroup Wc]
    [InnerProductSpace ℂ Wc] (ρ : Γ →* Module.End ℂ Wc) {J J' : Subgroup Gr} (χ : J →* ℂˣ) (hle : J' ≤ J) {I : Type}
    {y : I → Gr} (hy : Bridge.IsReps ι J' y) {f f' : Gr → Wc} (h1 : f ∈ Bridge.AdForms ι ρ J χ)
    (h2 : f' ∈ Bridge.AdForms ι ρ J χ) (h : ∀ k, f (y k) = f' (y k)) : f = f' := by
  funext g
  obtain ⟨k, ⟨γ, u, rfl⟩, -⟩ := hy g
  have m1 := h1 γ (y k) ⟨u, hle u.2⟩
  have m2 := h2 γ (y k) ⟨u, hle u.2⟩
  rw [h k] at m1
  exact m1.trans m2.symm
end GlobalTheory.PinnedData
