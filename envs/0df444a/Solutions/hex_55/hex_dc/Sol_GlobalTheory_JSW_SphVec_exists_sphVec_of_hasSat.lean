-- Prove2me | solution 1 for GlobalTheory.JSW.SphVec.exists_sphVec_of_hasSat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T22:52:37.220335+00:00
-- url     : https://prove2.me/submissions/10d6064c-a894-43e1-9942-dcff09bbbfad

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_aa.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HasSatakeGLOfIsSatVecGL
import Definitions.hex_42.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFixedOfMemISup
import Definitions.hex_01.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalTranslationCompCommutingOperator
import Definitions.hex_69.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGlobalSphericalVectorOfSatakeFamily
import Theorems.hex_b1.hex_ab.Thm_GlobalTheory_JSW_SphVec_exists_sphVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.SphVec
open GlobalTheory.CuspRep GlobalTheory.PRep GlobalTheory.LFun
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace GlobalTheory.JSW.SphVec
theorem _root_.solution (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (π : CuspSub E a)
    (S : Finset (HeightOneSpectrum (𝓞 E))) (B : HeightOneSpectrum (𝓞 E) → Multiset ℂˣ)
    (h : ∀ w ∉ S, HasSatGL w (π.locRep w) (B w)) :
    ∃ φ ∈ π.V, φ ≠ 0 ∧ ∀ w ∉ S, ∀ k ∈ KGL w a, act (.fin (locGL E a w k)) φ = φ :=
  exists_sphVec π S fun w hw => ⟨B w, h w hw⟩
end GlobalTheory.JSW.SphVec
