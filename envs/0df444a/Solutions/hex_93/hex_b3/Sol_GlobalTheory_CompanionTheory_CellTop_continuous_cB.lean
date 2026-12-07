-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CellTop.continuous_cB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:25:53.543485+00:00
-- url     : https://prove2.me/submissions/9921cdf9-d2d9-4ba3-b634-7c3b2b4d31dc

import Mathlib
import Definitions.hex_29.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_HermitianCellMeasures_CellDefs
import Definitions.hex_9f.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InCell
import Definitions.hex_3d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitOfRetract
import Definitions.hex_fe.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsNMapAdd
import Definitions.hex_e9.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousUnipotentBlockFamily
import Definitions.hex_e9.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsBUnique
import Definitions.hex_af.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardSymplecticFormSqNegOne
import Definitions.hex_0b.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LowerDiagonalOfUpperTriangularBlock
import Definitions.hex_40.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellConditionsOfSmulEq
import Definitions.hex_46.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MulNBlockInr
import Definitions.hex_d5.hex_4e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousOnTau
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_29.hex_d3.Thm_GlobalTheory_Eis_Conv_Bdd_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct Topology
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw PositivityTheory.Rg.Rsw.L PositivityTheory.Rg.Rsw.Cell
open IsDedekindDomain NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CellTop
open GlobalTheory.CompanionTheory.MuC
variable {D : D7} {p : ℕ}
namespace GlobalTheory.CompanionTheory.CellTop
theorem _root_.solution : Continuous (cB : G D p → Mx D p p) := by
  have hm : Continuous (mat : G D p → Mx D (p + p) (p + p)) := Units.continuous_val.comp continuous_subtype_val
  exact continuous_matrix fun i j => hm.matrix_elem _ _
end GlobalTheory.CompanionTheory.CellTop
