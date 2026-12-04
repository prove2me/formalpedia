-- Prove2me | solution 1 for GlobalTheory.SkewLat.DualPairConj.star_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T14:25:27.508073+00:00
-- url     : https://prove2.me/submissions/18dd8070-a3aa-4892-a721-4a87bea11252

import Mathlib
import Definitions.hex_f8.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHermitianLatticeLocalBases
import Definitions.hex_bb.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBlockSumSelfDualTraceSkewForm
import Definitions.hex_d3.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemPolarizationIdealOfMemConj
import Definitions.hex_f6.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledLatticeConjDirectSumTraceSelfDual
import Theorems.hex_44.hex_86.Thm_GlobalTheory_SkewLat_DualPairConj_mem_conj_scLat
import Theorems.hex_6c.hex_83.Thm_GlobalTheory_SkewLat_DualPair_int_of_inv_mul
import Theorems.hex_92.hex_21.Thm_GlobalTheory_TripleSpaceW_coe_conjO
import Theorems.hex_c0.hex_dc.Thm_GlobalTheory_TripleSpaceW_mem_conjSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField MeasureTheory Matrix
open scoped TensorProduct ComplexConjugate GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.FunObj GlobalTheory.ChiGrid GlobalTheory.SplitFlip GlobalTheory.SplitWeil GlobalTheory.StdFrames Formalism.L2.DIV
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryConjugation (skewGram)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open scoped nonZeroDivisors
open GlobalTheory.TripleSpaceW (conjSub mem_conjSub conjO coe_conjO)
open GlobalTheory.SkewLat (scLat pairLat)
open GlobalTheory.SkewLat.DualPair
noncomputable section
open GlobalTheory GlobalTheory.SkewLat GlobalTheory.SkewLat.DualPairConj
variable {D : D7}
namespace GlobalTheory.SkewLat.DualPairConj
theorem _root_.solution {n : ℕ} {Λ : Submodule (𝓞 D.host.E) (Fin n → D.host.E)} {a : D.host.E} (ha : a ∈ D.host.AA)
    {s : Fin n → D.host.E} (hs : s ∈ Λ) : star a • s ∈ conjSub (scLat D.host.AA (conjSub Λ)) := by
  refine mem_conj_scLat.2 fun c hc => ?_
  obtain ⟨b, hb⟩ := int_of_inv_mul hc ha
  rw [smul_smul, ← star_mul', ← hb, ← coe_conjO]
  exact Λ.smul_mem (conjO b) hs
end GlobalTheory.SkewLat.DualPairConj
