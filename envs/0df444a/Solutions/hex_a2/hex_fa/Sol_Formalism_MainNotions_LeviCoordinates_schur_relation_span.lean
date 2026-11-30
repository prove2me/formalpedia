-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.schur_relation_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T21:58:20.432928+00:00
-- url     : https://prove2.me/submissions/c4db4a0f-86db-40ce-9953-7315c90f0bd2

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_31.hex_c9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_SchurRelationAddSecond
import Theorems.hex_4d.hex_9d.Thm_Formalism_MainNotions_LeviCoordinates_pj_Q_zero1
import Theorems.hex_03.hex_1b.Thm_Formalism_MainNotions_LeviCoordinates_schur_relation_add_first
import Theorems.hex_13.hex_74.Thm_Formalism_MainNotions_LeviCoordinates_pj_Q_smul1
import Theorems.hex_bc.hex_60.Thm_Formalism_MainNotions_LeviCoordinates_pj_Q_zero2
import Theorems.hex_f0.hex_39.Thm_Formalism_MainNotions_LeviCoordinates_schur_relation_add_second
import Theorems.hex_de.hex_db.Thm_Formalism_MainNotions_LeviCoordinates_pj_Q_smul2
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_38.hex_65.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_add
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type} [MeasurableSpace G] (μ : Measure G) {Hs : Type} [NormedAddCommGroup Hs] [InnerProductSpace ℂ Hs]
  (σ : G → (Hs →L[ℂ] Hs)) (d : ℝ)
variable {μ σ d}
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution {S : Set Hs} {x' y' : Hs} (hS : ∀ a ∈ S, ∀ b ∈ S, pj_Q μ σ d a b x' y') :
    ∀ x ∈ Submodule.span ℂ S, ∀ y ∈ Submodule.span ℂ S, pj_Q μ σ d x y x' y' := by
  have h1 : ∀ x ∈ Submodule.span ℂ S, ∀ b ∈ S, pj_Q μ σ d x b x' y' := by
    intro x hx b hb
    induction hx using Submodule.span_induction with
    | mem a ha => exact hS a ha b hb
    | zero => exact pj_Q_zero1 _ _ _
    | add u v _ _ hu hv => exact schur_relation_add_first hu hv
    | smul a u _ hu => exact pj_Q_smul1 a hu
  intro x hx y hy
  induction hy using Submodule.span_induction with
  | mem b hb => exact h1 x hx b hb
  | zero => exact pj_Q_zero2 _ _ _
  | add u v _ _ hu hv => exact schur_relation_add_second hu hv
  | smul a u _ hu => exact pj_Q_smul2 a hu
end Formalism.MainNotions.LeviCoordinates
