-- Prove2me | solution 1 for GlobalTheory.T.generic_torsion_unramified_prime
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:24:02.24525+00:00
-- url     : https://prove2.me/submissions/21cd10b6-db1c-41a6-ae8a-f547f8bfa389

import Mathlib
import Definitions.hex_e5.hex_30.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionUnramifiedPrime
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_f5.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericTorsionUnramifiedPrimeStatement
import Theorems.hex_7a.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_htLattice_eq_dR_of_charZero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O₀ : Type) [CommRing O₀] (β : O₀ →+* c.F) (Y : Model Xo c β) (S : Finset ℕ) (Ω : Type) [Field Ω] (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (𝔐 : HodgeCpt Y S y) (p : ℕ) [Fact p.Prime], p ∈ S → Nonempty (GenTors 𝔐 p) → ¬ (p : ℤ) ∣ NumberField.discr E → ∀ (t : CMType H ⊕ CMType H) (q : Cpt 𝔐.ξ), (∀ r : ℕ, r.Prime → ¬ InFibre 𝔐.ξ r q) → 𝔐.HT p t q = 𝔐.dR t q := by
  first | exact @GlobalTheory.CompanionTheory.Ar.Num.FamEx.htLattice_eq_dR_of_charZero | exact GlobalTheory.CompanionTheory.Ar.Num.FamEx.htLattice_eq_dR_of_charZero | (intros; apply GlobalTheory.CompanionTheory.Ar.Num.FamEx.htLattice_eq_dR_of_charZero <;> assumption)
end _root_.GlobalTheory.T
