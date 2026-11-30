-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.lattice_facts_of_normal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:02:54.388966+00:00
-- url     : https://prove2.me/submissions/5a5d0cf9-e1da-4882-b648-a9dd7a27ab41

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_35.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHoldsStatement
import Definitions.hex_82.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeImageLatticeStatement
import Definitions.hex_66.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeDivisorIdealLatticeStatement
import Definitions.hex_8c.hex_af.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFactsOfNormalHolds
import Theorems.hex_b0.hex_f6.Thm_GlobalTheory_T_hodge_annihilator_lattice_holds
import Theorems.hex_8c.hex_bf.Thm_GlobalTheory_T_hodge_divisor_ideal_lattice
import Theorems.hex_e8.hex_14.Thm_GlobalTheory_T_hodge_image_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num
namespace GlobalTheory.CompanionTheory.Ar.Num
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → p.Prime → IsNoetherianRing R → IsFractionRing R Ω → IsIntegrallyClosedIn R Ω → ∀ φ : Equiv.Perm Sg, D.TestFacts R p w χ φ → D.Good₁ R p χ → D.Good₂ R p χ → D.Facts R p w χ φ := by
  intro o Ω _ _ _ F _ _ _ n Sg r s D R p w χ hc hb hp hn hf hi φ ht h1 h2
  have hleaf := GlobalTheory.T.hodge_annihilator_lattice_holds D R p w χ hc hb hp hn hf hi φ ht h1
  have hseq := GlobalTheory.T.hodge_image_lattice D R p w χ hc hb hp hn hf hi φ ht h1 h2
  obtain ⟨hdx, honto, hinj⟩ := GlobalTheory.T.hodge_divisor_ideal_lattice D R p w χ hc hb hp hn hf hi φ ht h1 h2
  exact
    { le_af := hleaf
      im := fun τ => (hseq τ).1
      ker := fun τ => (hseq τ).2
      dx := hdx
      onto := honto
      inj := hinj }
end GlobalTheory.CompanionTheory.Ar.Num
