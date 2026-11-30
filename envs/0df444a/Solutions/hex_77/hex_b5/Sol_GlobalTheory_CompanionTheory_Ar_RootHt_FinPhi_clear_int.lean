-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi.clear_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:54:12.592202+00:00
-- url     : https://prove2.me/submissions/8cad8b75-69a9-47f1-9b9a-87e711ccd5d1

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
import Theorems.hex_87.hex_c7.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinPhi_dvd_nat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
variable {L : Type} [Field L] [NumberField L] {B T : Type} [AddCommGroup B] [Module (𝓞 L) B]
  [AddCommGroup T] [Module L T] [Module (𝓞 L) T] [IsScalarTower (𝓞 L) L T]
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
theorem _root_.solution [Module.Projective (𝓞 L) B] (j : B →ₗ[𝓞 L] T) (h : IsBaseChange L j) :
    Function.Injective j ∧ ∀ t : T, ∃ (n : ℕ) (x : B), n ≠ 0 ∧ j x = n • t := by
  haveI : IsLocalizedModule (nonZeroDivisors (𝓞 L)) j :=
    (isLocalizedModule_iff_isBaseChange (nonZeroDivisors (𝓞 L)) L j).2 h
  constructor
  · intro x y hxy
    obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists (nonZeroDivisors (𝓞 L)) j).1 hxy
    have hc0 : (c : 𝓞 L) ≠ 0 := nonZeroDivisors.ne_zero c.2
    exact smul_right_injective B hc0 hc
  · intro t
    obtain ⟨⟨x, c⟩, hx⟩ := IsLocalizedModule.surj (nonZeroDivisors (𝓞 L)) j t
    obtain ⟨n, d, hn, hd⟩ := dvd_nat (c : 𝓞 L) (nonZeroDivisors.ne_zero c.2)
    refine ⟨n, d • x, hn, ?_⟩
    have : (n : 𝓞 L) • t = n • t := Nat.cast_smul_eq_nsmul _ _ _
    rw [← this, hd, map_smul, ← hx, mul_smul]
    rfl
end GlobalTheory.CompanionTheory.Ar.RootHt.FinPhi
