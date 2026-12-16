-- Prove2me | solution 1 for GlobalTheory.RowOneCos.flatFB_src_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:50:23.619855+00:00
-- url     : https://prove2.me/submissions/cff42d4a-45f0-4d3e-b997-7b6dcab86e9c

import Mathlib
import Definitions.hex_3e.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ValueDoubleExact
import Definitions.hex_07.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_DoubleStepIntegrandBesselPeriodInvariantProof
import Definitions.hex_7a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapHandedFunctionVanishingPeriodInvariant
import Definitions.hex_8c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsSatisfyFlatLawsFinitePlaces
import Definitions.hex_85.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HeisenbergThetaMixedModelTargetOfMixedModelStatement
import Definitions.hex_61.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LatticeVacuumIffPlacewiseStatement
import Definitions.hex_d3.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeStabilizersFixWeilVacuumOnPlaceSeStatement
import Definitions.hex_65.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitNormVectorsOneOrbitSelfDualLatticeSplitStatement
import Definitions.hex_4f.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PlacewiseToAdelicDecompositionForallStatement
import Definitions.hex_1c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlatMapsHeisenbergTranslationLawStatement
import Definitions.hex_8c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_JacobiToBesselFlatMapSupportProofStatement
import Definitions.hex_b8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselToJacobiFirstStepFlatMapSupportAllStatement
import Definitions.hex_19.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicEqComponentAtPlaceMulOffPlaceStatement
import Definitions.hex_d7.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryAdelicTrivialAtPlacesSubgroupAntitoneStatement
import Definitions.hex_51.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BesselUnfoldingOrbitMemParabolicMulStabiliserStatement
import Definitions.hex_bf.hex_74.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InBigFb
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_f5.hex_63.Thm_GlobalTheory_AbLaw_FromCube_weil
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fc.hex_5b.Thm_GlobalTheory_Desc_weil_data_descend
import Theorems.hex_c1.hex_6e.Thm_GlobalTheory_FinPl_HandInvPf_flatFB_source
import Theorems.hex_1a.hex_7f.Thm_GlobalTheory_FinPl_HandInvPf_om_mul
import Theorems.hex_96.hex_ba.Thm_GlobalTheory_FlatRInv_heisO_eq_zero_iff
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_1d.hex_65.Thm_GlobalTheory_MixPer_Decomp_mem_jacGrp_iff
import Theorems.hex_fa.hex_90.Thm_GlobalTheory_SplitWeil_Model_om_mul
import Theorems.hex_1d.hex_89.Thm_GlobalTheory_SplitWeil_om_mul
import Theorems.hex_d5.hex_49.Thm_GlobalTheory_T_jacobiToBesselFlat_intertwines_weilAction
import Theorems.hex_12.hex_96.Thm_GlobalTheory_UnipMean_om_mul
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.Unf.FB GlobalTheory.FinPl GlobalTheory.FinPl.HandInvPf
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RowOneCos
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ}
namespace GlobalTheory.RowOneCos
theorem _root_.solution {σ : ℕ} {J : JacLev D (σ + 1)} {B : BesLev D σ} (s : StepFB ψ J B) {Ψ : WO J.W B.V → ℂ}
    (hΨ : IsThetaFunO ψ J.W B.V Ψ) {r : GA D J.W} (hr : r ∈ jacGrp J.d) (h : flatFB s (s.om (r, 1) Ψ) ≠ 0) :
    flatFB s Ψ ≠ 0 := by
  intro h0
  apply h
  obtain ⟨n, hn, a, rfl⟩ := (GlobalTheory.MixPer.Decomp.mem_jacGrp_iff J.d).1 hr
  have e := GlobalTheory.T.jacobiToBesselFlat_intertwines_weilAction D (GlobalTheory.Desc.weil_data_descend D) ψ σ J B s Ψ hΨ a 1
  rw [map_one, h0, map_zero] at e
  have hc := flatFB_source s (s.weil.om_pres (J.d.emb0 a, 1) Ψ hΨ) hn
  rw [← om_mul, one_mul, e, (GlobalTheory.FlatRInv.heisO_eq_zero_iff ψ _ _ _ 0).2 rfl, smul_zero] at hc
  exact hc
end GlobalTheory.RowOneCos
