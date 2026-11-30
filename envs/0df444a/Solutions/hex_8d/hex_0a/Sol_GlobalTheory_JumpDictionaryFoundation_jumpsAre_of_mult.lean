-- Prove2me | solution 1 for GlobalTheory.JumpDictionaryFoundation.jumpsAre_of_mult
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:13:30.644746+00:00
-- url     : https://prove2.me/submissions/d0f5f058-0a2e-41ca-9873-56789dfdcbb5

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_04.hex_16.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_JumpDictionary
import Definitions.hex_0c.hex_6b.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_PrimeTypeRows
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_00.hex_87.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_TwistedGLEmbedding
import Definitions.hex_39.hex_f4.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_DeterminantInTorus
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Theorems.hex_e2.hex_b1.Thm_GlobalTheory_JumpDictionaryFoundation_mult_eq_count

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.JumpDictionaryFoundation
variable (D : D7)
variable (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
namespace GlobalTheory.JumpDictionaryFoundation
theorem _root_.solution {n : ℕ} (r : GE D.nd →* GL (Fin n) (D.nd.O i))
    (hc : Continuous fun g => ((r g : GL (Fin n) (D.nd.O i)) : Matrix (Fin n) (Fin n) (D.nd.O i)))
    (hd : Br.IsdRW D.loc D.nbr i w hw r) (τ : LocEmb D i w hw) (J : Multiset ℚ)
    (h1 : ∀ q ∈ J, ∃ a : ℤ, q = (a : ℚ))
    (h2 : ∀ a : ℤ, Br.jumpMult D.loc D.nbr i w hw r τ a = (J.count (a : ℚ) : ℤ)) :
    JumpsAre D i w hw r τ J := by
  refine ⟨h1, fun a => ?_, h2⟩
  obtain ⟨e1, e2⟩ := mult_eq_count D i w hw r hc hd τ a
  rw [h2 a, Nat.cast_inj] at e2
  rw [e1, ← Multiset.one_le_count_iff_mem, ← Multiset.one_le_count_iff_mem, e2]
end GlobalTheory.JumpDictionaryFoundation
