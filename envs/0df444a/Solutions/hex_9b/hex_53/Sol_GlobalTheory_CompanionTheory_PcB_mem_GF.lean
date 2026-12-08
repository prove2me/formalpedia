-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PcB.mem_GF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T06:38:54.716526+00:00
-- url     : https://prove2.me/submissions/1cb05b2f-18bf-45be-a4f7-ec51fdc3c56f

import Mathlib
import Definitions.hex_a6.hex_84.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_HeckeEta
import Definitions.hex_53.hex_a0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FourierZeroHolds
import Definitions.hex_04.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialConstantTermBound
import Theorems.hex_f1.hex_ca.Thm_P2M_GlobalTheory_CompanionTheory_PcB_mat_mul__6cc775ba4caf
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_56.hex_86.Thm_GlobalTheory_CompanionTheory_FourierN_blk4_map_alt
import Theorems.hex_79.hex_88.Thm_GlobalTheory_CompanionTheory_FourierN_continuous_halfTr
import Theorems.hex_ee.hex_bb.Thm_GlobalTheory_CompanionTheory_FourierN_exists_compact_cover
import Theorems.hex_39.hex_3d.Thm_GlobalTheory_CompanionTheory_FourierN_mat_injective
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_d8.hex_f5.Thm_GlobalTheory_MixModel_rat_injective
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_79.hex_29.Thm_GlobalTheory_SatakeWeyl_mat_injective
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_e4.hex_09.Thm_GlobalTheory_VolPairExists_mat_injective
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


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
open GlobalTheory.StdUnn GlobalTheory.StdUnn.Model PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC PositivityTheory.PfSWUS PositivityTheory.Rg.Rsw
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PcB
open GlobalTheory.CompanionTheory.FourierN (mat_injective continuous_halfTr blk4_map_alt exists_compact_cover)
variable {D : D7} {n ρ p : ℕ} {hn : ρ + p = n}
namespace GlobalTheory.CompanionTheory.PcB
theorem _root_.solution (g : G D n) (X Y : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E) (hX : mat g = rat X)
    (hY : mat g⁻¹ = rat Y) : g ∈ GF D n := by
  have e1 : mat g * mat g⁻¹ = 1 := (mat_mul' g g⁻¹).symm.trans (by rw [mul_inv_cancel]; rfl)
  have e2 : mat g⁻¹ * mat g = 1 := (mat_mul' g⁻¹ g).symm.trans (by rw [inv_mul_cancel]; rfl)
  have r1 : rat (1 : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E) = (1 : Mx D (n + n) (n + n)) :=
    Matrix.map_one _ (map_zero _) (map_one _)
  let x : GL (Fin (n + n)) D.host.E := ⟨X, Y,
    rat_injective (D := D) (by rw [rat_mul, r1, ← hX, ← hY]; exact e1),
    rat_injective (D := D) (by rw [rat_mul, r1, ← hX, ← hY]; exact e2)⟩
  have hm : x.1.map (incA D) = mat g := hX.symm
  refine ⟨x, ?_, Units.ext hm⟩
  apply rat_injective (D := D)
  have h2 : adj (mat g) * JR (AF D.host.F) (Jst D n) * mat g = JR (AF D.host.F) (Jst D n) := g.2
  rw [← hm] at h2
  erw [rat_mul, rat_mul]
  exact h2
end GlobalTheory.CompanionTheory.PcB
