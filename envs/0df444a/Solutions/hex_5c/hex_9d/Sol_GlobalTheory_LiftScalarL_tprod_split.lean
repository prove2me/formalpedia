-- Prove2me | solution 1 for GlobalTheory.LiftScalarL.tprod_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:45:51.707324+00:00
-- url     : https://prove2.me/submissions/f5fb405d-082b-4627-b848-235fe3889333

import Mathlib
import Definitions.hex_5c.hex_a6.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_RealLowestKTypeCoeffSquareIntegrable
import Definitions.hex_d8.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormOfClassSums
import Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AeZeroOfSmall
import Definitions.hex_44.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TotallyDefiniteMass
import Definitions.hex_85.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockNormMinorProductDeltaAtEmbeddingPosStatement
import Definitions.hex_c6.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IntegralTsumOfFactor
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_96.hex_e2.Thm_GlobalTheory_LFun_Converges_hasProd
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult
open scoped TensorProduct InnerProductSpace
open GlobalTheory.IndefiniteRowSideFullHecke.TwistedLevelValues GlobalTheory.AdelicScalar GlobalTheory.LiftRows
open GlobalTheory GlobalTheory.LiftScalarL
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.LiftScalarL
theorem _root_.solution {α κ : Type} (g : α → κ → ℝ) (hm : ∀ p : α → Prop, Multipliable fun a : {v // p v} × κ => g a.1.1 a.2)
    (S : Finset α) : (∏' a : {v // v ∉ S} × κ, g a.1.1 a.2) * ∏' a : {v // v ∈ S} × κ, g a.1.1 a.2 =
      ∏' a : {v // v ∉ (∅ : Finset α)} × κ, g a.1.1 a.2 := by
  let e : ∀ p : α → Prop, {v // p v} × κ ≃ {x : α × κ | p x.1} := fun p =>
    ⟨fun a => ⟨(a.1.1, a.2), a.1.2⟩, fun x => (⟨x.1.1, x.2⟩, x.1.2), fun _ => rfl, fun _ => rfl⟩
  have h : ∀ p : α → Prop, HasProd ((fun x : α × κ => g x.1 x.2) ∘ (↑) : {x : α × κ | p x.1} → ℝ)
      (∏' a : {v // p v} × κ, g a.1.1 a.2) := fun p => (e p).hasProd_iff.1 (hm p).hasProd
  have h1 : HasProd (fun x : α × κ => g x.1 x.2) _ := HasProd.compl_mul (s := {x : α × κ | x.1 ∈ S}) (h (· ∉ S)) (h (· ∈ S))
  let e0 : {v // v ∉ (∅ : Finset α)} × κ ≃ α × κ :=
    ⟨fun a => (a.1.1, a.2), fun x => (⟨x.1, Finset.notMem_empty _⟩, x.2), fun _ => rfl, fun _ => rfl⟩
  exact (e0.hasProd_iff.2 h1).tprod_eq.symm
end GlobalTheory.LiftScalarL
