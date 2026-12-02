-- Prove2me | solution 1 for GlobalTheory.Ker.Inhab.selfD_mulAA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:21:17.050248+00:00
-- url     : https://prove2.me/submissions/2fb7e271-1236-4eaf-b122-48108b8111c1

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_27.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsSymplecticBasisOfSelfD
import Definitions.hex_68.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCharOfTrace
import Definitions.hex_10.hex_06.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EmbeddingXiZeroNeZero
import Definitions.hex_33.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_StdCharFinitePartRationalEqExpTrace
import Definitions.hex_95.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RationalHermitianRankOneLatticeSelfDual
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_3b.hex_95.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_ModelLatA
import Definitions.hex_ce.hex_a3.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Spaces
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
import Definitions.hex_e9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_MemMulAAOfTrace
import Theorems.hex_ab.hex_57.Thm_GlobalTheory_Ker_Inhab_mulAA_fg
import Theorems.hex_16.hex_5b.Thm_GlobalTheory_Ker_Inhab_herm_mem_NAA
import Theorems.hex_61.hex_26.Thm_GlobalTheory_Ker_Inhab_mem_mulAA_of_trace
import Theorems.hex_db.hex_b7.Thm_Formalism_IndefR_Fin_factPrincipalDatum
import Theorems.hex_08.hex_bc.Thm_Formalism_L2_Pj_trace_int_of_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.Inhab
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open ReciprocityTheory.ChartRestriction.G.PullbackSections.PfModelLatA
variable {D : D7}
namespace GlobalTheory.Ker.Inhab
theorem _root_.solution {T : HSp D} {L : Lt D.host.E T.rank} (hL : IsSelfDualC T L) (X : Data D.host.E T.rank)
    (hG : X.Gm = T.gramᵀ) (hκ : X.κ0 = 2 * D.host.xi0) : SelfD X (mulAA D L) := by
  have e : ∀ x y, EF X x y = -Algebra.trace ℚ D.host.E (D.host.xi0 * herm T.gramᵀ x y) := fun x y => by
    rw [EF_def, hG, hκ, mul_div_cancel_left₀ _ two_ne_zero, neg_mul, map_neg]
  refine ⟨mulAA_fg hL.1.fg, fun x => ⟨fun hx y hy => ?_, fun h => mem_mulAA_of_trace hL fun y hy => ?_⟩⟩
  · obtain ⟨n, hn⟩ := trace_int_of_mem Formalism.IndefR.Fin.factPrincipalDatum D (herm_mem_NAA hL hx hy)
    exact ⟨-n, by rw [e, hn, Int.cast_neg]⟩
  · obtain ⟨n, hn⟩ := h y hy
    exact ⟨-n, by rw [Int.cast_neg, ← hn, e, neg_neg]⟩
end GlobalTheory.Ker.Inhab
