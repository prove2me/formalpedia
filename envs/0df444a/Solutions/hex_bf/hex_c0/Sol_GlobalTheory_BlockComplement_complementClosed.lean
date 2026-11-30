-- Prove2me | solution 1 for GlobalTheory.BlockComplement.complementClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:51:44.360247+00:00
-- url     : https://prove2.me/submissions/1eda5ca8-ff6e-48fa-9ec1-4ba19abeed02

import Mathlib
import Definitions.hex_0a.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_BlockComplementLattice
import Definitions.hex_b9.hex_dd.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CongruenceMaxGalois
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_c5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsMatrixOfSaturated
import Definitions.hex_2b.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowLeSpan
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Theorems.hex_75.hex_96.Thm_GlobalTheory_BlockComplement_complementF
import Theorems.hex_88.hex_09.Thm_Formalism_MainNotions_Closed_imp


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
variable (D : D7)
variable {D}
namespace GlobalTheory.BlockComplement
theorem _root_.solution (hC : GlobalTheory.TwSys.Cheb) (𝒞 : FamClass)
    (hG : Closed 𝒞 fun Fm _ => ∀ x : ℝ, Fm.x1 < x → ∀ k : Fm.Ix x, GaloisRepsCusp (Fm.D x k)) :
    ComplementClosed 𝒞 :=
  Closed.imp hG fun Fm _ _ h => complementF hC Fm h
end GlobalTheory.BlockComplement
