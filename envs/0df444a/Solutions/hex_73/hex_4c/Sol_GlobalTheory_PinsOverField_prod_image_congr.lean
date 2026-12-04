-- Prove2me | solution 1 for GlobalTheory.PinsOverField.prod_image_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:29:38.63905+00:00
-- url     : https://prove2.me/submissions/b5e21023-f819-4752-ae06-3fe639b92aed

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_39.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_TupPrimeEmpty
import Definitions.hex_b2.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaField
import Definitions.hex_5e.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNumberFieldHeckeCharacterSqrtNormValues
import Definitions.hex_7d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PbEqOfTie
import Definitions.hex_ef.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LocKIntMem
import Definitions.hex_42.hex_af.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CoversAtOverField
import Definitions.hex_9a.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsNormalisedTupleDataOverCoefficientField
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f7.hex_7d.Thm_GlobalTheory_VeryAmplePow_key
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.PinsOverField
open GlobalTheory.CoverHalf GlobalTheory.TwistField GlobalTheory.PinnedData
open scoped nonZeroDivisors
namespace GlobalTheory.PinsOverField
theorem _root_.solution {α β γ M : Type} [DecidableEq β] [DecidableEq γ] [CommMonoid M] (s : Finset α) (f : α → β) (g : α → γ)
    (P : β → M) (Q : γ → M) (h : ∀ a ∈ s, ∀ b ∈ s, f a = f b ↔ g a = g b) (hv : ∀ a ∈ s, P (f a) = Q (g a)) :
    ∏ b ∈ s.image f, P b = ∏ c ∈ s.image g, Q c := by
  have key : ∀ b ∈ s.image f, ∃ a ∈ s, f a = b := fun b hb => Finset.mem_image.1 hb
  choose u hu1 hu2 using key
  refine Finset.prod_bij (fun b hb => g (u b hb)) (fun b hb => Finset.mem_image_of_mem _ (hu1 b hb)) ?_ ?_ ?_
  · intro b hb b' hb' e
    rw [← hu2 b hb, ← hu2 b' hb']
    exact (h _ (hu1 b hb) _ (hu1 b' hb')).2 e
  · intro c hc
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hc
    have hb := Finset.mem_image_of_mem f ha
    exact ⟨f a, hb, (h _ (hu1 _ hb) _ ha).1 (hu2 _ hb)⟩
  · intro b hb
    rw [← hv _ (hu1 b hb), hu2]
end GlobalTheory.PinsOverField
