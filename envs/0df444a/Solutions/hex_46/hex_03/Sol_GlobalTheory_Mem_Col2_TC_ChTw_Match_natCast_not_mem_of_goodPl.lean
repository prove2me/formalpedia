-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.TC.ChTw.Match.natCast_not_mem_of_goodPl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-10T13:18:38.821736+00:00
-- url     : https://prove2.me/submissions/871b331c-7897-4d75-8c50-22d0d6d56ebf

import Mathlib
import Definitions.hex_a3.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalCondMoveDecoratedLattice
import Definitions.hex_ec.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PointDeterminantEqNormOneClassOfLevel
import Definitions.hex_9f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HermitianFormLastCoordinateUniformizerVectorSelf
import Definitions.hex_41.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TwistLocalConditionConjIffFrameChangeTrivial
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.ChTw GlobalTheory.Mem.Col2.TC.ChTw.Match
variable {B : Base} {X : PreX B.toPre}
namespace GlobalTheory.Mem.Col2.TC.ChTw.Match
theorem _root_.solution {F : Type} [Field F] [NumberField F] (E : Type) [Field E] [Algebra F E]
    {S : Set ℕ} {w : HeightOneSpectrum (𝓞 F)} (hw : GoodPl E S w) {g : ℕ} (hg : Nat.Prime g) (hgS : g ∈ S) :
    ((g : 𝓞 F) ∉ w.asIdeal) := by
  intro hmem
  have h0 : ((g : 𝓞 F ⧸ w.asIdeal)) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk w.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact hmem
  have hdvd : ringChar (𝓞 F ⧸ w.asIdeal) ∣ g := ringChar.dvd h0
  haveI : Nontrivial (𝓞 F ⧸ w.asIdeal) := Ideal.Quotient.nontrivial_iff.mpr w.isPrime.ne_top
  have hne : ringChar (𝓞 F ⧸ w.asIdeal) ≠ 1 := CharP.ringChar_ne_one
  rcases (Nat.dvd_prime hg).1 hdvd with h | h
  · exact hne h
  · apply hw.2.2
    show ringChar (𝓞 F ⧸ w.asIdeal) ∈ S
    rw [h]; exact hgS
end GlobalTheory.Mem.Col2.TC.ChTw.Match
