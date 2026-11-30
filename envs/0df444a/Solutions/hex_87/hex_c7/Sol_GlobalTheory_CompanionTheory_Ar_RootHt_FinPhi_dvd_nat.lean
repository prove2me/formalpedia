-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi.dvd_nat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:41:58.552865+00:00
-- url     : https://prove2.me/submissions/18d93e16-5ff1-4971-ac35-282b69f1dc51

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_1c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPointStatement
import Definitions.hex_b9.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundGeneric
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
variable {L : Type} [Field L] [NumberField L] {B T : Type} [AddCommGroup B] [Module (𝓞 L) B]
  [AddCommGroup T] [Module L T] [Module (𝓞 L) T] [IsScalarTower (𝓞 L) L T]
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
theorem _root_.solution (c : 𝓞 L) (hc : c ≠ 0) : ∃ (n : ℕ) (d : 𝓞 L), n ≠ 0 ∧ (n : 𝓞 L) = d * c := by
  obtain ⟨d, k, hk, h⟩ := Algebra.IsAlgebraic.exists_smul_eq_mul ℤ (1 : 𝓞 L) hc
  refine ⟨k.natAbs, if 0 ≤ k then d else -d, by simpa using hk, ?_⟩
  have h' : (k : 𝓞 L) = c * d := by simpa [zsmul_eq_mul] using h
  rcases le_total 0 k with h0 | h0
  · have : ((k.natAbs : ℤ)) = k := Int.natAbs_of_nonneg h0
    have e : ((k.natAbs : ℕ) : 𝓞 L) = (k : 𝓞 L) := by
      rw [← this]; simp
    by_cases h1 : 0 ≤ k
    · simp only [h1, if_true]; rw [e, h', mul_comm]
    · exact absurd h0 h1
  · have : ((k.natAbs : ℤ)) = -k := Int.ofNat_natAbs_of_nonpos h0
    have e : ((k.natAbs : ℕ) : 𝓞 L) = -(k : 𝓞 L) := by
      have := congrArg (fun q : ℤ => (q : 𝓞 L)) this
      simpa using this
    by_cases h1 : 0 ≤ k
    · have : k = 0 := le_antisymm h0 h1
      exact absurd this hk
    · simp only [h1, if_false]; rw [e, h']; ring
end GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
