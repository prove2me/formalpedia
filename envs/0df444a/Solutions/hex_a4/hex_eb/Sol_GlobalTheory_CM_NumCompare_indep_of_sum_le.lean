-- Prove2me | solution 1 for GlobalTheory.CM.NumCompare.indep_of_sum_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T01:58:51.493328+00:00
-- url     : https://prove2.me/submissions/ee95d64f-aaad-4ef9-b2bd-c842457f89b4

import Mathlib
import Definitions.hex_fb.hex_eb.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ConclusionsAtIdentity
import Definitions.hex_9e.hex_e7.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_DegreeIdentityCharacter
import Definitions.hex_4a.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsKroneckerCharIff
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_d0.hex_19.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CubeLBPairingIsoIffWeilPairingCompatibleOverRing
import Definitions.hex_8d.hex_54.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPullback
import Definitions.hex_02.hex_81.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HasTypeBaseChange
import Definitions.hex_cf.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieAlgebraEigenDecompositionCMSignature
import Definitions.hex_a7.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_DegreeLieLatticesCmTripleBaseChange
import Definitions.hex_91.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueExtendRingOfIntegersHom
import Definitions.hex_97.hex_85.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_BarEqOfLamEqMultiplier
import Definitions.hex_3b.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqOfLeOfISupIndep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.NumCompare
open GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.DegreeIdentityCharacter
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {K : Type} [Field K] [NumberField K]
variable {ρ : 𝓞 K} {σ₁ : K →+* ℂ} {p q : ℕ}
variable {k V J : Type} [Field k] [AddCommGroup V] [Module k V]
variable [FiniteDimensional k V] [Fintype J]
namespace GlobalTheory.CM.NumCompare
theorem _root_.solution {N : J → Submodule k V} {n : J → ℕ} (h : ⨆ i, N i = ⊤) (hn : ∀ i, Module.finrank k (N i) ≤ n i)
    (hd : ∑ i, n i ≤ Module.finrank k V) : iSupIndep N ∧ ∀ i, Module.finrank k (N i) = n i := by
  classical
  have hs : Function.Surjective (DirectSum.coeLinearMap N) := by
    rw [← LinearMap.range_eq_top, DirectSum.range_coeLinearMap, h]
  have h₁ := LinearMap.finrank_le_finrank_of_surjective hs
  have h₂ : ∑ i, Module.finrank k (N i) ≤ ∑ i, n i := Finset.sum_le_sum fun i _ => hn i
  have he : Module.finrank k (DirectSum J fun i => N i) = Module.finrank k V := by
    rw [Module.finrank_directSum] at h₁ ⊢
    omega
  refine ⟨DirectSum.IsInternal.submodule_iSupIndep
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).2 hs, hs⟩, fun i => ?_⟩
  rw [Module.finrank_directSum] at he
  exact (Finset.sum_eq_sum_iff_of_le fun i _ => hn i).1 (by omega) i (Finset.mem_univ _)
end GlobalTheory.CM.NumCompare
