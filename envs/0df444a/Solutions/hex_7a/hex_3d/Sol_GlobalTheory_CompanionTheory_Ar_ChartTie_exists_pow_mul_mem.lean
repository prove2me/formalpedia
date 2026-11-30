-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartTie.exists_pow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T09:48:09.922317+00:00
-- url     : https://prove2.me/submissions/7dd8a22e-11ce-433a-820f-73c4b028a65b

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Theorems.hex_30.hex_83.Thm_GlobalTheory_T_prime_chart_existsUnique_point
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.ChartTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
  {c : κ} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.ChartTie
theorem _root_.solution (hT : CoordTie ℤ ξ x) (hc : x c ≠ 0) {f a : Ω} (hf : f ∈ chartRing ℤ x c)
    (ha : ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p f → a ∈ regAt ξ p) :
    ∃ n : ℕ, f ^ n * a ∈ chartRing ℤ x c := by
  classical
  let A := Algebra.adjoin ℤ (Set.range fun j => x j / x c)
  let J : Ideal A :=
    { carrier := {s | (s : Ω) * a ∈ A}
      add_mem' := fun {s t} hs ht => by
        show ((s + t : A) : Ω) * a ∈ A
        have hs' : (s : Ω) * a ∈ A := hs
        have ht' : (t : Ω) * a ∈ A := ht
        have := add_mem hs' ht'
        simpa [add_mul] using this
      zero_mem' := by
        show ((0 : A) : Ω) * a ∈ A
        simp
      smul_mem' := fun b s hs => by
        show ((b * s : A) : Ω) * a ∈ A
        have hs' : (s : Ω) * a ∈ A := hs
        have := mul_mem b.2 hs'
        simpa [_root_.mul_assoc] using this }
  have hmem : (⟨f, hf⟩ : A) ∈ J.radical := by
    rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
    rintro P ⟨hJP, hP⟩
    by_contra hfP
    obtain ⟨p, ⟨hpc, hpu⟩, -⟩ := GlobalTheory.T.prime_chart_existsUnique_point X Ω ξ ℤ κ x hT c hc P hP
    have hu := (hpu ⟨f, hf⟩).1 hfP
    obtain ⟨s, hs, hsu, hsa⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ κ x hT c p hpc a).1 (ha p hpc hu)
    have hsJ : (⟨s, hs⟩ : A) ∈ J := hsa
    exact (hpu ⟨s, hs⟩).2 hsu (hJP hsJ)
  obtain ⟨n, hn⟩ := hmem
  have hn' : (((⟨f, hf⟩ : A) ^ n : A) : Ω) * a ∈ A := hn
  have hn'' : f ^ n * a ∈ A := by simpa using hn'
  exact ⟨n, hn''⟩
end GlobalTheory.CompanionTheory.Ar.ChartTie
