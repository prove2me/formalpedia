-- Prove2me | solution 1 for GlobalTheory.AdForm.TwSProof.foldr_keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T01:58:39.806485+00:00
-- url     : https://prove2.me/submissions/3810c058-4e4e-4b68-a4f9-0255e262b2b3

import Mathlib
import Definitions.hex_e3.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TwTransAlt
import Definitions.hex_45.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistRamifiedIffScalarFormsRamifiedStatement
import Definitions.hex_9f.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TwistTranslationsActAtLevelPrimeProofStatement
import Definitions.hex_42.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorsBijectiveAtPlaces
import Definitions.hex_fd.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_RamifiedOperatorBijectiveFiniteTranslationCombin
import Definitions.hex_67.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitPointsLieOverDistinctPlacesStatement
import Definitions.hex_fc.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LevelPrimeOperatorsActOnRamifiedColumns
import Theorems.hex_bd.hex_6a.Thm_GlobalTheory_AdForm_TwSProof_sOp_keeps
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_57.hex_f2.Thm_GlobalTheory_SplitCentral_hinj


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Forms Formalism.L2.Ker
open NumberField IsDedekindDomain Matrix MeasureTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.SeeSaw GlobalTheory.LatPair GlobalTheory.SplitWeil
open GlobalTheory.Unf GlobalTheory.Grow GlobalTheory.FinPl ValuativeRel IsLocalRing
open scoped TensorProduct Pointwise
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.AdForm GlobalTheory.AdForm.TwSProof
variable {D : D7} {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {ι : Type}
  {p : ι → SplitPt D k} {S : HSp D} {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.AdForm.TwSProof
theorem _root_.solution (hinj : Function.Injective fun i => (p i).v) (β : ∀ i, Frame (p i) S n) (Q : ι → Pair k n) (q : Unif k)
    (χ : ι → AddChar k Circle) (hχ : ∀ i, HasConductor (χ i) 1) (ε : ι → 𝓀[k]ˣ) (l : List ι) {φ : GA D S → ℂ}
    (hφ : IsContAut S φ ∧ ∀ i', GlobalTheory.FinPl.RamAt (β i') (Q i') φ) :
    IsContAut S (l.foldr (fun i φ' => sOp (β i) (Q i) q (resChar (χ i) (hχ i) q) (ε i) φ') φ) ∧
      ∀ i', GlobalTheory.FinPl.RamAt (β i') (Q i') (l.foldr (fun i φ' => sOp (β i) (Q i) q (resChar (χ i) (hχ i) q) (ε i) φ') φ) := by
  induction l with
  | nil => exact hφ
  | cons i l ih => exact sOp_keeps hinj β Q q χ hχ (ε i) i ih
end GlobalTheory.AdForm.TwSProof
