-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps.C_X_smul_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:40:00.371328+00:00
-- url     : https://prove2.me/submissions/67c6745a-3deb-4592-8ec1-98b2a16ee88d

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_08.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsHomLocBijectiveGrSum
import Definitions.hex_5d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsFinsetSum
import Theorems.hex_d3.hex_b1.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_X_smul_of
import Theorems.hex_3a.hex_34.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_BiOps_C_smul_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
open DirectSum
variable {ι κ : Type} {R : Type} [CommRing R]
  {W : ℕ → ℤ → Type} [∀ e t, AddCommGroup (W e t)] [∀ e t, Module R (W e t)]
  {W' : ℕ → ℤ → Type} [∀ e t, AddCommGroup (W' e t)] [∀ e t, Module R (W' e t)]
open GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps
variable (D : BiOps (R := R) W ι κ) (D' : BiOps (R := R) W' ι κ)
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps
theorem _root_.solution (l : κ) (e : ℕ) (t : ℤ) (a : W e t) :
    (MvPolynomial.C (MvPolynomial.X l) : MvPolynomial ι (MvPolynomial κ R)) • D.of e t a =
      D.of (e + 1) t (D.y l e t a) := by
  rw [C_smul_of, NSum.X_smul_of]
  rfl
end GlobalTheory.CompanionTheory.FormalAlg.Lift.BiOps
