-- Prove2me | solution 1 for GlobalTheory.AscFin.FrameBarBF.exists_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:46:53.567715+00:00
-- url     : https://prove2.me/submissions/7e9dfd3b-0dff-4f25-afe7-010a4238b0ba

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_a1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceHermitianFrameProperties
import Definitions.hex_cf.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SelfDualModulusShiftHalfMemCompletedModulusHom
import Definitions.hex_5f.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSmulMemHatLattice
import Definitions.hex_88.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitComponentIntegerResidueZeroIffMemPrime
import Definitions.hex_8a.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPlaceCharacterConductorIntegers
import Definitions.hex_d6.hex_28.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LatticeColumnsOffFiniteSet
import Definitions.hex_dd.hex_46.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitFrameOddLatticeRight
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9d.hex_c2.Thm_GlobalTheory_DecayCoord_exists_right_inv
import Theorems.hex_e6.hex_59.Thm_GlobalTheory_EntryTest_exists_right_inv
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_b3.hex_c4.Thm_GlobalTheory_IsoCompl_exists_right_inv
import Theorems.hex_a2.hex_90.Thm_GlobalTheory_PhiOneVal_residue_pr_int_eq_zero_iff
import Theorems.hex_87.hex_5b.Thm_GlobalTheory_TowerResNonzero_exists_right_inv
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
open ValuativeRel
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.FrameBarBF
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (p : GlobalTheory.FinPl.SplitPt D k)
variable {p}
namespace GlobalTheory.AscFin.FrameBarBF
theorem _root_.solution {w : HeightOneSpectrum (𝓞 D.host.E)} (hw : Formalism.L2.NTheta.IsIdemAt p.e w) {c : 𝓞 D.host.E}
    (hc : c ∉ w.asIdeal) : ∃ z ∈ 𝒪[k], p.pr (incA D (c : D.host.E)) * z = 1 := by
  obtain ⟨h, e⟩ := GlobalTheory.PhiOneVal.residue_pr_int_eq_zero_iff p w hw c
  have hu : IsUnit (⟨_, h⟩ : 𝒪[k]) := by
    by_contra hn
    exact hc (e.1 ((IsLocalRing.residue_eq_zero_iff _).2 hn))
  obtain ⟨y, hy⟩ := hu.exists_right_inv
  exact ⟨y, y.2, congrArg Subtype.val hy⟩
end GlobalTheory.AscFin.FrameBarBF
