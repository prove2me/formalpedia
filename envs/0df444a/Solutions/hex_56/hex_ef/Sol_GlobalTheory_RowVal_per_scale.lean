-- Prove2me | solution 1 for GlobalTheory.RowVal.per_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:44:04.417606+00:00
-- url     : https://prove2.me/submissions/6b8df21d-cc67-418c-9311-66e637f33853

import Mathlib
import Definitions.hex_e1.hex_f9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsRealFam
import Definitions.hex_ef.hex_12.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCombAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_ef.hex_77.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspAlongSmoothRows
import Definitions.hex_50.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaKernelGridRationalLeftInvariant
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SeeSawWeilBiActionCommutes
import Definitions.hex_8b.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPureTensorO
import Definitions.hex_e9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryEmbeddingContinuousMulRational
import Definitions.hex_01.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RowTestDefinitePeriodChangeOfMeasures
import Theorems.hex_04.hex_a4.Thm_GlobalTheory_RowVal_row_scale
import Theorems.hex_20.hex_e6.Thm_GlobalTheory_RowVal_jPer_smul_F
import Theorems.hex_db.hex_46.Thm_GlobalTheory_RowVal_jPer_scale
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e8.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx3_top
import Theorems.hex_82.hex_00.Thm_Formalism_FourierDecayAlt_P_Mx4_top
import Theorems.hex_ec.hex_32.Thm_Formalism_FourierDecayAlt_Q_EabGlW_hinv
import Theorems.hex_fa.hex_cf.Thm_Formalism_FourierDecayAlt_Q_LeftMultiplicationRule_hinv
import Theorems.hex_76.hex_e1.Thm_GlobalTheory_GalLift_Vec_theta_pureTensorO
import Theorems.hex_7f.hex_a4.Thm_GlobalTheory_HeckeParts_CentralRel_top
import Theorems.hex_de.hex_6a.Thm_ReciprocityTheory_L2DbarEstimates_F_chi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.RowUnf GlobalTheory.RowChain GlobalTheory.SeeSaw GlobalTheory.RowVal GlobalTheory.RowReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.RowVal
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.RowVal
theorem _root_.solution (W : G.Weil) {M M' : Vol G} {s : Node → NNReal} (hM : IsHaarDef M) (hM' : IsHaarDef M') (hs : Scales M M' s)
    (t : T) (φ : Fn G (.top 0)) (F : Fn G (.grid 0 D.R.m)) (hφ : GlobalTheory.Unf.IsContAut _ φ) (hF : GlobalTheory.Unf.IsContAut _ F)
    (C : BiFam G) (f : SchRow G) (hg : Good W C f) (P : PolRow G) :
    per W M t C f P φ F = sProd D s * per W M' t C f P φ F := by
  have hθ : ∀ i : Fin D.R.m, IsThetaFunO W.ψ _ _ (W.fock (.chi i D.R.m) (f i) (P i)) := fun i =>
    GlobalTheory.GalLift.Vec.theta_pureTensorO W.ψ_std W.θ_is _ _ _ _ (hg.2 i) (P i)
  obtain ⟨e1, hinv⟩ := row_scale W hM hM' hs F hF.1 D.R.m le_rfl _ hθ
  unfold per
  rw [e1, jPer_smul_F, jPer_scale W hM hM' hs t C hg.1 _ hinv _ 0 _ ⟨0, rfl⟩ φ hφ.1, sProd,
    Finset.prod_range_succ, Finset.range_eq_Ico]
  ring
end GlobalTheory.RowVal
