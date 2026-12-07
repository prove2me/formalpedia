-- Prove2me | solution 2 for GlobalTheory.ToricRational.exists_classTerms
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:35:49.877912+00:00
-- url     : https://prove2.me/submissions/24ac4127-b136-4387-8c47-93bed1e7a9f6

import Mathlib
import Definitions.hex_ab.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsValueTiedOfIsToricElt
import Definitions.hex_02.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToricSumEqHeckeLValueMulAuxiliaryFactorsStatement
import Definitions.hex_8c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeLNeZeroNat
import Definitions.hex_1e.hex_03.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCMValueHeckeCharacterAuxiliarySetOfEmpty
import Theorems.hex_f1.hex_4f.Thm_GlobalTheory_ToricRational_isCMValueHeckeCharacter_auxiliarySet_of_empty
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_03.hex_a4.Thm_GlobalTheory_CMVal_ObjModel_exists_isHeckeL
import Theorems.hex_8d.hex_83.Thm_GlobalTheory_ToricDenom_isToricSum_iff
import Theorems.hex_26.hex_bc.Thm_GlobalTheory_ToricDistribution_exists_isHeckeL


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom GlobalTheory.ToricDistribution
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (lamF upIdele)
open GlobalTheory GlobalTheory.ToricRational
attribute [local instance 10000] GlobalTheory.GalChar.isTorsionFree_field
variable {R : Ranks} {H : Host R} {I : Type} [Fintype I] {φ : I → H.E →+* ℂ} {s : ℕ} {κ : I → ℕ} {𝔣 : Ideal (OF H.E)} {χ : HChar H.E}
namespace GlobalTheory.ToricRational
theorem _root_.solution (hL : ToricSumFormula) (hU : UnramFin H.E) (hD : IsHostDatum H φ s κ 𝔣 χ)
    {Q : Finset (HeightOneSpectrum (OF H.E))} (hQ : IsFinSetSplitPlacesCoprimeConductor 𝔣 Q) :
    Finite (PicO (condQ 𝔣 Q)) ∧ ∃ T : PicO (condQ 𝔣 Q) → ℂ, ∀ q, IsClassTerm φ s κ (condQ 𝔣 Q) χ q.out (T q) := by
  have : IsCMField H.E := H.isCMField_hostE
  have hv := isCMValueHeckeCharacter_auxiliarySet_of_empty hQ hD.2.2.2.2.2
  obtain ⟨Λ, hΛ⟩ := exists_isHeckeL hD.2.2.2.2.1 hQ hv
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hD.2.2.2.2.1.2.1
  obtain ⟨P₀, -⟩ := (hD.2.2.2.2.1.2.2 ⟨M, hM.isPrime, fun h => hD.2.2.2.2.1.1 (le_bot_iff.1 (h ▸ hle))⟩
    (Ideal.dvd_iff_le.2 hle)).1
  have : ∀ q : HeightOneSpectrum (OF H.E), ∃ P, q ∈ Q → Over P q := fun q => by
    by_cases hq : q ∈ Q
    · obtain ⟨P, -, -, hP, -⟩ := (hQ q hq).1
      exact ⟨P, fun _ => hP⟩
    · exact ⟨P₀, fun h => absurd h hq⟩
  choose Pq hPq using this
  obtain ⟨h1, T, hT, -⟩ := (isToricSum_iff _ _ _ _ _ _).1
    (hL _ I φ hD.1 s κ 𝔣 Q χ Pq Λ hU hD.2.2.1 hD.2.2.2.2.1 hQ hv hPq hΛ)
  exact ⟨h1, T, hT⟩
end GlobalTheory.ToricRational
