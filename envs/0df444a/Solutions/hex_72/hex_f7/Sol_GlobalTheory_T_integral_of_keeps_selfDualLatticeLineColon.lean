-- Prove2me | solution 1 for GlobalTheory.T.integral_of_keeps_selfDualLatticeLineColon
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T06:40:36.707586+00:00
-- url     : https://prove2.me/submissions/f10e4d50-f787-4930-a14c-ba319c0277f7

import Mathlib
import Definitions.hex_93.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralOfKeepsSelfDualLatticeLineColon
import Mathlib
import Definitions.hex_fb.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_PlacesToAdeles
import Definitions.hex_31.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SpecialLinearGeneratedByTransvections
import Definitions.hex_22.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualLatticeAtPlaceLatticeCompletion
import Definitions.hex_bc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegralOfKeepsSelfDualLatticeLineColonStatement
import Theorems.hex_37.hex_93.Thm_GlobalTheory_ColonInt_colon_int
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.LatPair GlobalTheory.SplitWeil ValuativeRel IsLocalRing GlobalTheory.FinPl
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin ExtUnramAt CharUnramAt)
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (S S₀ : HSp D) (ρ : ℕ) (d : HypDec S S₀ ρ) (L : Lat S) (L₀ : Lat S₀) (v : Pl D), Tame D v → IsSelfDualC S L → MonoAt d L L₀ v → ∀ (i j : Fin ρ) (x : AE D), x - 1 ∈ idAt D (· = v) → (∀ r ∈ idAt D (· = v), (∀ a : AE D, colMul d.jX j a ∈ latV S L (· = v) → colMul d.jX i (r * a) ∈ latV S L (· = v)) → ∀ a : AE D, colMul d.jX j a ∈ latV S L (· = v) → colMul d.jX i (r * x * a) ∈ latV S L (· = v)) → x - 1 ∈ intAt D (· = v) := by
  first | exact @GlobalTheory.ColonInt.colon_int | exact GlobalTheory.ColonInt.colon_int | (intros; apply GlobalTheory.ColonInt.colon_int <;> assumption)
end _root_.GlobalTheory.T
