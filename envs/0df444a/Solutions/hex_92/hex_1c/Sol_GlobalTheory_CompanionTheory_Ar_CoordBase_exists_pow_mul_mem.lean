-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.CoordBase.exists_pow_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T09:34:44.107825+00:00
-- url     : https://prove2.me/submissions/2909ac4e-b781-45dd-8131-b502d3a0fb07

import Mathlib
import Definitions.hex_43.hex_97.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_CoordsAt
import Definitions.hex_98.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkSpecializes
import Definitions.hex_ff.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtFractionNoetherianClosed
import Definitions.hex_37.hex_65.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordOverIntOfFiniteOrder
import Theorems.hex_0b.hex_84.Thm_GlobalTheory_CompanionTheory_Ar_CoordBase_genMap_germ_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CoordBase
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.CoordBase
theorem _root_.solution {U : X.Opens} (hU : IsAffineOpen U) (hg : genPt ξ ∈ U)
    (hc : ∀ q ∈ U, genPt ξ ⤳ q) (f : Γ(X, U)) (a : Ω)
    (ha : ∀ (q : X) (hq : q ∈ U), IsUnit (X.presheaf.germ U q hq f) → a ∈ regAt ξ ⟨q, hc q hq⟩) :
    ∃ (n : ℕ) (b : Γ(X, U)), val U hg b = val U hg f ^ n * a := by
  let I : Ideal Γ(X, U) :=
    { carrier := {u | ∃ t, val U hg t = val U hg u * a}
      add_mem' := by
        rintro u v ⟨t, ht⟩ ⟨s, hs⟩
        exact ⟨t + s, by rw [map_add, map_add, ht, hs, add_mul]⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c u ⟨t, ht⟩
        exact ⟨c * t, by rw [smul_eq_mul, map_mul, map_mul, ht, _root_.mul_assoc]⟩ }
  suffices hf : f ∈ I.radical by
    obtain ⟨n, t, ht⟩ := hf
    exact ⟨n, t, by rw [ht, map_pow]⟩
  rw [Ideal.radical_eq_sInf, Ideal.mem_sInf]
  rintro P ⟨hIP, hP⟩
  by_contra hfP
  let q : U := ⟨hU.fromSpec ⟨P, hP⟩, hU.range_fromSpec.le ⟨⟨P, hP⟩, rfl⟩⟩
  have hq : hU.primeIdealOf q = ⟨P, hP⟩ :=
    hU.fromSpec.isOpenEmbedding.injective (hU.fromSpec_primeIdealOf _)
  letI := TopCat.Presheaf.algebra_section_stalk X.presheaf q
  have hloc := hU.isLocalization_stalk q
  rw [hq] at hloc
  have hunit : ∀ u, u ∉ P → IsUnit (X.presheaf.germ U q.1 q.2 u) := fun u hu =>
    IsLocalization.map_units (M := P.primeCompl) (X.presheaf.stalk q.1) ⟨u, hu⟩
  obtain ⟨s, hs⟩ := ha q.1 q.2 (hunit f hfP)
  obtain ⟨⟨t, u⟩, e⟩ := IsLocalization.surj P.primeCompl s
  have e' : s * X.presheaf.germ U q.1 q.2 u.1 = X.presheaf.germ U q.1 q.2 t := e
  refine u.2 (hIP ⟨t, ?_⟩)
  have h2 := congrArg (genMap ξ ⟨q.1, hc _ q.2⟩) e'
  rw [map_mul, hs, genMap_germ_val U hg ⟨q.1, hc _ q.2⟩ q.2, genMap_germ_val U hg ⟨q.1, hc _ q.2⟩ q.2] at h2
  rw [← h2, mul_comm]
end GlobalTheory.CompanionTheory.Ar.CoordBase
