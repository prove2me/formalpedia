-- Prove2me | solution 1 for GlobalTheory.QProd.off_mono
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-09T23:31:06.923753+00:00
-- url     : https://prove2.me/submissions/bab0598e-64f3-4758-a30a-766d71935df2

import Mathlib
import Definitions.hex_45.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocK
import Definitions.hex_f4.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceLocalGroupClosedEmbeddingIntegralStatement
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_35.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_VacuumFixedByLevelPairAtSelfDualPlaces
import Definitions.hex_20.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistPlacesGroupEqProductLocalGroups
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_31.hex_61.Thm_Formalism_MainNotions_BridgeLemma_IsOrthogonalProjection_app

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.SplitWeil GlobalTheory.RootEx GlobalTheory.StepData GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.QPl ValuativeRel
open GlobalTheory.PosOne (toOne Covers TriPos)
open GlobalTheory.IndefiniteRowSideFullHecke.FourierJacobiAverage (app HasTensorVal fl opEFJ IsQuotIntFJ RFJ)
open GlobalTheory.IndefiniteRowSideFullHecke.FramePositiveSum (IsCO)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.QProd
open GlobalTheory.FinPl
theorem solution {D : D7} {V : HSp D} {R R' : Pl D → Prop} (hR : ∀ p, R' p → R p) {g : GA D V} (h : g ∈ grpOff V R) :
    g ∈ grpOff V R' := by
  have hle : idOff D R ≤ idOff D R' := by
    unfold idOff
    exact le_iInf fun w => iInf_le_of_le ⟨w.1, hR _ w.2⟩ le_rfl
  simp only [grpOff, congGrp, MonoidHom.mem_ker, MonoidHom.comp_apply] at h ⊢
  have e : Matrix.GeneralLinearGroup.map (n := Fin V.rank) (Ideal.Quotient.mk (idOff D R')) =
      (Matrix.GeneralLinearGroup.map (n := Fin V.rank) (Ideal.Quotient.factor hle)).comp
        (Matrix.GeneralLinearGroup.map (Ideal.Quotient.mk (idOff D R))) := by
    ext M i j
    simp
  rw [e, MonoidHom.comp_apply, h, map_one]
