-- Prove2me | solution 1 for GlobalTheory.PlaceOrbit.good_aut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T18:29:21.133681+00:00
-- url     : https://prove2.me/submissions/98693309-9c07-47a3-93d0-cb42637d12ea

import Mathlib
import Definitions.hex_2a.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LamV
import Definitions.hex_26.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCompletionEquiv
import Definitions.hex_bf.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FrobOrderSpec
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_51.hex_47.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_ICIntCp
import Definitions.hex_1a.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_WittFractionToCpAlgebraMap
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_19.hex_58.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_HostFacts
import Definitions.hex_d4.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLocIdOfCompletions
import Theorems.hex_68.hex_39.Thm_GlobalTheory_PlaceOrbit_good_plc
import Theorems.hex_92.hex_60.Thm_GlobalTheory_PlaceOrbit_good_approx

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsLocalRing Formalism.UG Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.G GlobalTheory.GO.PlWitt
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PlaceOrbit
variable {E : Type} [Field E] [NumberField E] {p n : ℕ} [hp : Fact p.Prime]
namespace GlobalTheory.PlaceOrbit
theorem _root_.solution {Q : HeightOneSpectrum (𝓞 E)} {i j : E →+* Qn p n} (h : Good Q i) (τ : E ≃ₐ[ℚ] E)
    (e : ∀ x, j x = i (τ x)) : Good (plc j) j :=
  good_plc fun y => by
    obtain ⟨x, z, hz, e'⟩ := good_approx h y
    refine ⟨τ⁻¹ • x, z, hz, ?_⟩
    rw [e', e]
    exact congrArg i (τ.apply_symm_apply _).symm
end GlobalTheory.PlaceOrbit
