-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EtaleSections.exists_algHom_away_of_etale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:03:45.623144+00:00
-- url     : https://prove2.me/submissions/b0773b03-599f-4961-a645-87a4fa8cf7d8

import Mathlib
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_f1.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StandardEtaleLocalSection
import Definitions.hex_7d.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EtaleSurjectiveLocalSection
import Theorems.hex_b1.hex_5b.Thm_GlobalTheory_CompanionTheory_EtaleSection_exists_section_standardEtale


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EtaleSections
namespace GlobalTheory.CompanionTheory.EtaleSections
theorem _root_.solution {S : Type} [CommRing S] (hA : Aic S) (hL : Loc S)
    (B : Type) [CommRing B] [Algebra S B] [Algebra.Etale S B] (Q : Ideal B) [hQ : Q.IsPrime]
    (hm : (Q.comap (algebraMap S B)).IsMaximal) :
    ∃ e : S, IsIdempotentElem e ∧ e ∉ Q.comap (algebraMap S B) ∧
      Nonempty (B →ₐ[S] Localization.Away e) := by
  obtain ⟨g, hg, hstd⟩ := Algebra.IsEtaleAt.exists_isStandardEtale (R := S) Q
  let Bg := Localization.Away g
  have hdisj : Disjoint (Submonoid.powers g : Set B) (Q : Set B) := by
    rw [Set.disjoint_left]
    rintro _ ⟨n, rfl⟩ hn
    exact hg (hQ.mem_of_pow_mem n hn)
  have hQ' : (Q.map (algebraMap B Bg)).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) Bg Q hQ hdisj
  have hcomap : (Q.map (algebraMap B Bg)).comap (algebraMap B Bg) = Q :=
    IsLocalization.under_map_of_isPrime_disjoint (Submonoid.powers g) Bg hQ hdisj
  have hc : (Q.map (algebraMap B Bg)).comap (algebraMap S Bg) = Q.comap (algebraMap S B) := by
    rw [IsScalarTower.algebraMap_eq S B Bg, ← Ideal.comap_comap, hcomap]
  obtain ⟨e, he, hem, ⟨ψ⟩⟩ := GlobalTheory.CompanionTheory.EtaleSection.exists_section_standardEtale hA hL Bg (Q.map (algebraMap B Bg)) hQ' (hc ▸ hm)
  exact ⟨e, he, hc ▸ hem, ⟨ψ.comp (IsScalarTower.toAlgHom S B Bg)⟩⟩
end GlobalTheory.CompanionTheory.EtaleSections
