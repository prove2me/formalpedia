-- Prove2me | solution 1 for GlobalTheory.PlaceOrbit.isArithFrobAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T22:52:13.977229+00:00
-- url     : https://prove2.me/submissions/0bb63abb-4df9-4134-8481-5b554c32afdd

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
import Theorems.hex_93.hex_c5.Thm_GlobalTheory_PlaceOrbit_liesOver_of_mem
import Theorems.hex_92.hex_ec.Thm_Formalism_BasicNotions_liesOver_of_mem
import Theorems.hex_cc.hex_5f.Thm_GlobalTheory_GO_PlWitt_fr_pow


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
theorem _root_.solution {Q : HeightOneSpectrum (𝓞 E)} {i : E →+* Qn p n} (h : Good Q i) (hQ : (p : 𝓞 E) ∈ Q.asIdeal)
    (τ : E ≃ₐ[ℚ] E) (e : ∀ x, Fr p n (i x) = i (τ x)) : IsArithFrobAt ℤ τ Q.asIdeal := by
  obtain ⟨g, hg, -, hk⟩ := h
  intro x
  have hc : Nat.card (ℤ ⧸ Q.asIdeal.under ℤ) = p := by
    rw [← (liesOver_of_mem Q hQ).over, Nat.card_congr (Int.quotientSpanNatEquivZMod p).toEquiv, Nat.card_zmod]
  obtain ⟨a, ha, ha'⟩ := fr_pow 1 (g x)
  rw [pow_one] at ha ha'
  have h1 : a = g (τ • x) := IsFractionRing.injective (Wn p n) (Qn p n) (by rw [← ha, ← hg, ← hg, e]; rfl)
  rw [hc, hk, map_sub, map_sub, map_pow, map_pow, ← ha', h1]
  exact sub_self _
end GlobalTheory.PlaceOrbit
