-- Prove2me | solution 1 for GlobalTheory.LevChiRead.resRep_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:58:09.195496+00:00
-- url     : https://prove2.me/submissions/a156adea-ce70-4864-bc35-ded5ce9a9ff1

import Mathlib
import Definitions.hex_38.hex_00.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivChar
import Definitions.hex_3d.hex_12.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelCharacterApplyEqLevelFunctionSwap
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
import Definitions.hex_43.hex_08.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameKeepsMatricesSplitPlaceReductionLocalStatement
import Definitions.hex_9b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPlaceResidueMapEqReductionStatement
import Definitions.hex_86.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoFormsOff
import Definitions.hex_80.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsetTwistExceptionalPlaces
import Definitions.hex_92.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrameEquivApply
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_94.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleTwistOfTwistingCharacter
import Definitions.hex_94.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgebraicLevelCharacterEqTwistLevelCharacter
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_6e.hex_d5.Thm_GlobalTheory_SeriesTie_HeckeTie_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.StandardLattice Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2 Formalism.L2.Host Formalism.L2.DIV Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.TwInputs GlobalTheory.SeriesTie GlobalTheory.ExportSeries NumberField IsDedekindDomain
open Formalism.MainNotions.IntegralHeckeForms (TwOK)
open Formalism.AUTREP (GAf)
open GlobalTheory.FormInner (frameEquiv)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.MtRead
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.LevChiRead
open Formalism.L2.DIV
variable {D : D7}
namespace GlobalTheory.LevChiRead
theorem _root_.solution {L : Type} [Field L] [NumberField L] [IsCMField L] (s : ReciprocityTheory.Aut.SplitPlace L)
    (x : s.v.adicCompletion (maximalRealSubfield L)) (u : 𝓞 L) (hu : u ∉ s.w.asIdeal)
    (hux : Valued.v (s.i (u : L) - x) < 1) :
    NX.resRep s s.w x ∉ s.w.asIdeal ∧
      Ideal.Quotient.mk s.w.asIdeal (NX.resRep s s.w x) = Ideal.Quotient.mk s.w.asIdeal u := by
  have hex : ∃ u : 𝓞 L, u ∉ s.w.asIdeal ∧ Valued.v (s.i (u : L) - x) < 1 := ⟨u, hu, hux⟩
  unfold NX.resRep
  rw [dif_pos hex]
  obtain ⟨h1, h2⟩ := hex.choose_spec
  refine ⟨h1, Ideal.Quotient.eq.2 ?_⟩
  show _ ∈ s.ideal
  rw [s.split_mem_ideal]
  have e : s.i (((hex.choose - u : 𝓞 L)) : L) = (s.i (hex.choose : L) - x) - (s.i (u : L) - x) := by
    rw [show (((hex.choose - u : 𝓞 L)) : L) = (hex.choose : L) - (u : L) by push_cast; ring, map_sub]
    ring
  rw [e]
  exact lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt h2 hux)
end GlobalTheory.LevChiRead
