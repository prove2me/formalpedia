-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelND.pairH_annih
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:39:09.175339+00:00
-- url     : https://prove2.me/submissions/76179e2d-0108-41b1-a302-100fee3c7c24

import Mathlib
import Definitions.hex_fa.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThetaPartD
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_15.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SecondOnCommonRangeOfSecond
import Definitions.hex_71.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousHermPart
import Definitions.hex_2d.hex_6c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsSelfDualSiegelWeilMeasures
import Theorems.hex_a5.hex_32.Thm_GlobalTheory_CompanionTheory_SiegelND_trF_add_left
import Theorems.hex_21.hex_35.Thm_GlobalTheory_CompanionTheory_SiegelND_trF_add_right
import Theorems.hex_28.hex_98.Thm_GlobalTheory_CompanionTheory_SiegelND_trF_adj
import Theorems.hex_dd.hex_d3.Thm_GlobalTheory_CompanionTheory_SiegelND_half_add_self
import Theorems.hex_92.hex_b7.Thm_GlobalTheory_CompanionTheory_SiegelND_pairing_one
import Theorems.hex_46.hex_ab.Thm_GlobalTheory_CompanionTheory_SiegelND_isHermND_one
import Theorems.hex_37.hex_d1.Thm_GlobalTheory_CompanionTheory_SiegelND_adj_mem_rat
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_29.hex_3c.Thm_GlobalTheory_AutFunCompare_adj_adj
import Theorems.hex_3b.hex_31.Thm_GlobalTheory_BadShare_Basic_adj_adj
import Theorems.hex_88.hex_4b.Thm_GlobalTheory_CovolumeOneSelfDual_unfold
import Theorems.hex_59.hex_d2.Thm_GlobalTheory_GramAnnih_ratMx_annihilator
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_74.hex_1f.Thm_GlobalTheory_LatVac_trace_tmul
import Theorems.hex_ac.hex_95.Thm_GlobalTheory_MixModel_adj_add
import Theorems.hex_1d.hex_dc.Thm_GlobalTheory_MixModel_adj_adj
import Theorems.hex_a7.hex_42.Thm_GlobalTheory_MixModel_mem_ratMx
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_e6.hex_d7.Thm_GlobalTheory_RealWeil_PosDet_half_add_self
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_3e.hex_6a.Thm_GlobalTheory_SplitHeckeLabel_trace_tmul
import Theorems.hex_2c.hex_60.Thm_GlobalTheory_SplitOnto_adj_add
import Theorems.hex_4d.hex_e1.Thm_GlobalTheory_SplitOnto_adj_adj
import Theorems.hex_04.hex_72.Thm_GlobalTheory_UnitarySplit_adj_add
import Theorems.hex_8e.hex_c8.Thm_GlobalTheory_UnitarySplit_adj_adj
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.adj_add
attribute [local simp] GlobalTheory.MixModel.adj_adj



set_option autoImplicit false
open scoped Matrix NNReal ENNReal ComplexConjugate TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel GlobalTheory.StdUnn PositivityTheory.GramSchwartzFunctions PositivityTheory.GramSchwartzFunctions.BC GlobalTheory.CompanionTheory.SiegelND
open GlobalTheory.IndefiniteRowSideFullHecke.ModerateGrowthSchwartz (schwartzA)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelND
variable {D : D7} {r : ℕ}
namespace GlobalTheory.CompanionTheory.SiegelND
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsCharAF D.host.F ψ) :
    (∀ x : hermA D r, (∀ γ ∈ ratHerm D r, pairH ψ γ x = 1) ↔ x ∈ ratHerm D r) ∧
      ∀ γ ∈ ratHerm D r, (∀ x, pairH ψ γ x = 1) → γ = 0 := by
  haveI : Module.Finite D.host.F D.host.E := Module.finite_of_finrank_pos (by rw [D.sp.cm.deg2]; norm_num)
  obtain ⟨h1, h2⟩ := GlobalTheory.GramAnnih.ratMx_annihilator D r r 1 isHermND_one ψ hψ
  refine ⟨fun x => ⟨fun h => ?_, fun hx γ hγ => ?_⟩, fun γ hγ h => ?_⟩
  · refine AddSubgroup.mem_comap.2 ((h1 x.1).1 fun γ hγ => ?_)
    have hg : γ + adj γ ∈ hermA D r := by
      change adj (γ + adj γ) = γ + adj γ
      rw [adj_add, adj_adj, add_comm]
    have := h ⟨γ + adj γ, hg⟩ (AddSubgroup.mem_comap.2 (add_mem hγ (adj_mem_rat hγ)))
    rw [pairing_one, ← this]
    unfold pairH
    have hx : adj x.1 = x.1 := x.2
    congr 1
    change _ = _ * trF (γ + adj γ) x.1
    rw [trF_add_left, ← trF_adj γ x.1, hx, half_add_self]
  · obtain ⟨a, ha⟩ := mem_ratMx.1 (AddSubgroup.mem_comap.1 hγ)
    obtain ⟨b, hb⟩ := mem_ratMx.1 (AddSubgroup.mem_comap.1 hx)
    have e : Matrix.trace (γ.1 * x.1) = (1 : AF D.host.F) ⊗ₜ[D.host.F] Matrix.trace (a * b) := by
      have ha' : rat a = γ.1 := ha
      have hb' : rat b = x.1 := hb
      rw [← ha', ← hb', ← rat_mul]
      exact (AddMonoidHom.map_trace (incA D) _).symm
    unfold pairH trF
    rw [e, GlobalTheory.LatVac.trace_tmul, one_mul, ← map_mul]
    exact hψ.2.2.1 _
  · refine Subtype.ext (h2 γ.1 (AddSubgroup.mem_comap.1 hγ) fun y => ?_)
    have hy : y + adj y ∈ hermA D r := by
      change adj (y + adj y) = y + adj y
      rw [adj_add, adj_adj, add_comm]
    have hγ' : adj γ.1 = γ.1 := γ.2
    have := h ⟨y + adj y, hy⟩
    rw [pairing_one, hγ', ← this]
    unfold pairH
    congr 1
    change _ = _ * trF γ.1 (y + adj y)
    rw [trF_add_right]
    have e : trF γ.1 (adj y) = trF γ.1 y := by
      conv_lhs => rw [← hγ']
      exact trF_adj _ _
    rw [e, half_add_self]
end GlobalTheory.CompanionTheory.SiegelND
