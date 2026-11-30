-- Prove2me | solution 1 for GlobalTheory.BlockComplement.sumEig_tw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:52:05.483638+00:00
-- url     : https://prove2.me/submissions/679f0a19-4a57-4e25-ae25-bc3faf21c215

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockComplement
open GlobalTheory.IndefiniteRowSideFullHecke.BlockRepresentationsSemisimple Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial
open scoped Pointwise
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R}
variable (N : NData R H what₂)
variable {N}
variable (A : NAut N) (i : N.Loc)
variable {A i}
namespace GlobalTheory.BlockComplement
theorem _root_.solution {a : ℕ} (π : A.CG a) (χ : A.CG 1) :
    ∀ᶠ w in Filter.cofinite, sumEig A χ w ≠ 0 ∧ sumEig A (A.tw π χ) w = sumEig A π w * sumEig A χ w := by
  filter_upwards [A.locG_unr_ae π, A.locG_unr_ae χ] with w h1 h2
  obtain ⟨c, hc⟩ := Multiset.card_eq_one.1 ((A.frobEig_card _ h2).trans (A.locG_dim χ w))
  have h0 := A.frobEig_ne_zero _ h2
  unfold sumEig
  rw [A.locG_tw, A.frobEig_char _ _ c h1 h2 (A.locG_dim χ w) hc, Multiset.sum_map_mul_right,
    Multiset.map_id', hc, Multiset.sum_singleton]
  rw [hc, Multiset.mem_singleton] at h0
  exact ⟨Ne.symm h0, rfl⟩
end GlobalTheory.BlockComplement
