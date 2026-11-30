-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SmoothChange.exists_prime_of_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:01:46.909159+00:00
-- url     : https://prove2.me/submissions/15d02d40-8b82-4754-82d7-2ae7fd2be454

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_82.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsCompatibleAlongMap
import Theorems.hex_84.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_chQ_mem_regAt
import Theorems.hex_d5.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_SmoothChange_isLocalRing_regAt
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SmoothChange
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [CharZero Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {κ : Type} {x : κ → Ω} {c : κ} {p : Cpt ξ}
namespace GlobalTheory.CompanionTheory.Ar.SmoothChange
theorem _root_.solution (tie : CoordTie ℤ ξ x) (hc : InChart ξ x c p) (hp : p ∈ genFib ξ) :
    ∃ P : Ideal (chRing ℚ x c), P.IsPrime ∧ ∀ s : chRing ℚ x c, s ∉ P ↔ unitAt ξ p (s : Ω) := by
  haveI := isLocalRing_regAt tie.gen p
  let f : chRing ℚ x c →+* regAt ξ p :=
    RingHom.codRestrict (algebraMap (chRing ℚ x c) Ω) (regAt ξ p) fun s => chQ_mem_regAt tie hc hp s.2
  refine ⟨Ideal.comap f (IsLocalRing.maximalIdeal _), inferInstance, fun s => ?_⟩
  rw [Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, not_not]
  constructor
  · intro hu
    obtain ⟨t, ht⟩ := hu.exists_right_inv
    have ht' : (s : Ω) * (t : Ω) = 1 := congrArg (fun u : regAt ξ p => (u : Ω)) ht
    have h0 : (s : Ω) ≠ 0 := left_ne_zero_of_mul_eq_one ht'
    refine ⟨h0, (f s).2, ?_⟩
    rw [← eq_inv_of_mul_eq_one_right ht']
    exact t.2
  · rintro ⟨h0, _, h2⟩
    exact IsUnit.of_mul_eq_one (⟨_, h2⟩ : regAt ξ p) (Subtype.ext (mul_inv_cancel₀ h0))
end GlobalTheory.CompanionTheory.Ar.SmoothChange
