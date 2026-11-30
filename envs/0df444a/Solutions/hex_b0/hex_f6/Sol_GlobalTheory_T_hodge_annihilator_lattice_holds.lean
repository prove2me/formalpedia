-- Prove2me | solution 1 for GlobalTheory.T.hodge_annihilator_lattice_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:05:39.543669+00:00
-- url     : https://prove2.me/submissions/8a9ba518-086f-47f4-a13b-a2d0136a99bb

import Mathlib
import Definitions.hex_4b.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHolds
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_35.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHoldsStatement
import Theorems.hex_bd.hex_4f.Thm_GlobalTheory_CompanionTheory_Ar_Num_hodge_annihilator_lattice


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → p.Prime → IsNoetherianRing R → IsFractionRing R Ω → IsIntegrallyClosedIn R Ω → ∀ φ : Equiv.Perm Sg, D.TestFacts R p w χ φ → D.Good₁ R p χ → ∀ τ, mulLat w (stdLat R _) ≤ D.af R p (χ τ) := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.hodge_annihilator_lattice | exact GlobalTheory.CompanionTheory.Ar.Num.hodge_annihilator_lattice | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.hodge_annihilator_lattice <;> assumption)
end _root_.GlobalTheory.T
