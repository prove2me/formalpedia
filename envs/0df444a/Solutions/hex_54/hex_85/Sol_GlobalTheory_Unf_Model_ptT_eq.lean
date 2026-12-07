-- Prove2me | solution 1 for GlobalTheory.Unf.Model.ptT_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:40:08.441103+00:00
-- url     : https://prove2.me/submissions/4077953b-0ddb-4225-8d70-acf4123d890a

import Mathlib
import Definitions.hex_6f.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CmHostImaginaryGeneratorNeZero
import Definitions.hex_cc.hex_6f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TraceInverseGramConjSmulEq
import Theorems.hex_15.hex_41.Thm_GlobalTheory_Unf_Model_kappa_mul
import Theorems.hex_e5.hex_94.Thm_GlobalTheory_Unf_Model_kappa_mul_jacobiEmbedding
import Theorems.hex_88.hex_44.Thm_GlobalTheory_Unf_Model_kappa_extX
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
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unf GlobalTheory.Unf.Model
variable {D : D7}
open GlobalTheory.IndefiniteRowSideFullHecke.SkewGramHalfModule
variable {ρ : ℕ} {B : BesLev D ρ} {L' : HSp D} {ζ' : Fin L'.rank → D.host.E} (l : Link B L' ζ')
namespace GlobalTheory.Unf.Model
theorem _root_.solution {W W₀ : HSp D} {σ : ℕ} (d : HypDec W W₀ σ) (n : GA D W) :
    ptT d B.L (yZero B.L σ B.ζ) n = l.κ W₀ (ptS d L' (zEll L' σ ζ') n) := by
  rw [ptS, kappa_mul_jacobiEmbedding, kappa_mul, kappa_extX, ptT]
end GlobalTheory.Unf.Model
