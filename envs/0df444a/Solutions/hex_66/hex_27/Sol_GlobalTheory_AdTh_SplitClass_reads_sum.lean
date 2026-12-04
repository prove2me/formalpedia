-- Prove2me | solution 1 for GlobalTheory.AdTh.SplitClass.reads_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:50:17.00893+00:00
-- url     : https://prove2.me/submissions/f9df5622-015e-48fd-9483-220bf416f84f

import Mathlib
import Definitions.hex_56.hex_01.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PerCEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_d5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CplxOfFrame
import Definitions.hex_01.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinTensAlgebraMap
import Definitions.hex_92.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjAGphiEqSum
import Definitions.hex_6c.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaReadingLinearInjectiveAtOrthonormalFrame
import Definitions.hex_d3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HxTranslateExponent
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_OmVacuumEqSplitFacSmulSum
import Definitions.hex_12.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumSplitPlaceReadsThetaClassically
import Theorems.hex_62.hex_c0.Thm_GlobalTheory_AdTh_SplitClass_reads_smul
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.SplitClass
open GlobalTheory.SplitScalar
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {θ : InfFam D} {V W : HSp D} {r g : ℕ} {hr : W.rank = r}
  {X : Data D.host.E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {idx : Fin g ≃ X.Ψ × Fin r} {x : Frame X.Ψ r}
namespace GlobalTheory.AdTh.SplitClass
theorem _root_.solution
    (hl : ∀ (f f' : WO V W → ℂ) (φ φ' : TF V.rank g), Reads θ V W hr X bas idx f φ x →
      Reads θ V W hr X bas idx f' φ' x → ∀ a b : ℂ, Reads θ V W hr X bas idx (a • f + b • f') (a • φ + b • φ') x)
    {f₀ : WO V W → ℂ} {φ₀ : TF V.rank g} (h₀ : Reads θ V W hr X bas idx f₀ φ₀ x) {ι : Type} (s : Finset ι)
    (c : ι → ℂ) {f : ι → WO V W → ℂ} {φ : ι → TF V.rank g} (h : ∀ i, Reads θ V W hr X bas idx (f i) (φ i) x) :
    Reads θ V W hr X bas idx (∑ i ∈ s, c i • f i) (∑ i ∈ s, c i • φ i) x := by
  induction s using Finset.induction_on with
  | empty =>
    have := reads_smul hl h₀ 0
    rwa [zero_smul, zero_smul] at this
  | insert i s hi ih =>
    have := hl _ _ _ _ (h i) ih (c i) 1
    rwa [one_smul, one_smul, ← Finset.sum_insert (f := fun i => c i • f i) hi,
      ← Finset.sum_insert (f := fun i => c i • φ i) hi] at this
end GlobalTheory.AdTh.SplitClass
