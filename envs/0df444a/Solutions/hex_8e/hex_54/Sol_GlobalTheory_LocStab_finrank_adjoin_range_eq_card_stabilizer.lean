-- Prove2me | solution 1 for GlobalTheory.LocStab.finrank_adjoin_range_eq_card_stabilizer
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:10:21.752545+00:00
-- url     : https://prove2.me/submissions/ee9dd067-5fca-4a8d-b56a-da3a94051799

import Definitions.hex_20.hex_14.Def_Formalism_SharpRestriction_LevelLetterCocycles_QuotientHomNonvanishingBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_49.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FinrankLocalFieldEqCardDecompositionGroup
import Theorems.hex_d9.hex_81.Thm_GlobalTheory_LocStab_ringHom_ext
import Theorems.hex_8f.hex_ed.Thm_GlobalTheory_LocStab_root_of_stab
import Theorems.hex_5d.hex_e5.Thm_GlobalTheory_LocStab_stab_of_root
import Theorems.hex_ca.hex_bb.Thm_GlobalTheory_LocStab_adjoin_range_eq
import Theorems.hex_df.hex_a8.Thm_GlobalTheory_LocStab_exists_aut_of_root

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.MainNotions.N
open scoped Pointwise
open GlobalTheory GlobalTheory.LocStab
open Polynomial
variable {E : Type} [Field E] [NumberField E]
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.LocStab
theorem _root_.solution :
    ∀ (l : ℕ) [Fact l.Prime] (E : Type) [Field E] [NumberField E] (c : E →+* PadicAlgCl l)
      [IsGalois ℚ E] (v : HeightOneSpectrum (𝓞 E)),
      (∀ x : 𝓞 E, x ∈ v.asIdeal ↔ ‖c (x : E)‖ < 1) →
      Module.finrank ℚ_[l] (IntermediateField.adjoin ℚ_[l] (Set.range c)) =
        Nat.card (MulAction.stabilizer (E ≃ₐ[ℚ] E) v.asIdeal) := by
  intro l _ E _ _ c _ v hc
  obtain ⟨α, hα⟩ := Field.exists_primitive_element ℚ E
  have hint : IsIntegral ℚ_[l] (c α) := Algebra.IsIntegral.isIntegral _
  rw [adjoin_range_eq c hα, IntermediateField.adjoin.finrank hint]
  set g := minpoly ℚ_[l] (c α) with hg
  have hg0 : g ≠ 0 := minpoly.ne_zero hint
  have hsep : g.Separable := (minpoly.irreducible hint).separable
  have hcard : Fintype.card (g.rootSet (PadicAlgCl l)) = g.natDegree :=
    card_rootSet_eq_natDegree hsep (IsAlgClosed.splits _)
  rw [← hcard, ← Nat.card_eq_fintype_card]
  symm
  refine Nat.card_congr (Equiv.ofBijective
    (fun s => ⟨c (s.1 α), mem_rootSet.2 ⟨hg0, root_of_stab c α s.1 v hc s.2⟩⟩) ⟨?_, ?_⟩)
  · rintro ⟨s, hs⟩ ⟨t, ht⟩ h
    have h1 : c (s α) = c (t α) := congrArg Subtype.val h
    have h2 : s α = t α := c.injective h1
    have h3 := ringHom_ext hα (s : E →+* E) (t : E →+* E) h2
    apply Subtype.ext
    ext x
    exact DFunLike.congr_fun h3 x
  · rintro ⟨r, hr⟩
    obtain ⟨s, rfl⟩ := exists_aut_of_root c α (mem_rootSet.1 hr).2
    exact ⟨⟨s, stab_of_root c hα s v hc (mem_rootSet.1 hr).2⟩, rfl⟩
end GlobalTheory.LocStab
