-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.exists_local_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:31:50.759336+00:00
-- url     : https://prove2.me/submissions/ce30b658-2ea7-4798-a6b4-d248345bb6c9

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_f5.hex_5a.Thm_GlobalTheory_T_regAt_iff_chart_localization


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
variable {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
namespace GlobalTheory.CompanionTheory.Ar.TiePoints
theorem _root_.solution {o : Type} [CommRing o] [Algebra o Ω] {κ : Type} {x : κ → Ω}
    (T : CoordTie o ξ x) {c : κ} {p : Cpt ξ} (hp : InChart ξ x c p)
    (ψ : Algebra.adjoin o (Set.range fun j => x j / x c) →+* R)
    (hψ : ∀ s, IsUnit (ψ s) ↔ unitAt ξ p (s : Ω)) :
    ∃ φ : regAt ξ p →+* R, IsLocalHom φ ∧
      ∀ (s : Algebra.adjoin o (Set.range fun j => x j / x c)) (hs : (s : Ω) ∈ regAt ξ p),
        φ ⟨s, hs⟩ = ψ s := by
  have hmem : ∀ s : Algebra.adjoin o (Set.range fun j => x j / x c), (s : Ω) ∈ regAt ξ p :=
    fun s => (T.ring c hp.1 s).1 s.2 p hp
  let i : Algebra.adjoin o (Set.range fun j => x j / x c) →+* regAt ξ p :=
    RingHom.codRestrict ((Algebra.adjoin o (Set.range fun j => x j / x c)).val :
      _ →+* Ω) (regAt ξ p) hmem
  let M : Submonoid (Algebra.adjoin o (Set.range fun j => x j / x c)) :=
    Submonoid.comap ψ (IsUnit.submonoid R)
  letI : Algebra (Algebra.adjoin o (Set.range fun j => x j / x c)) (regAt ξ p) := i.toAlgebra
  have hM : ∀ s : M, unitAt ξ p ((s : Algebra.adjoin o (Set.range fun j => x j / x c)) : Ω) :=
    fun s => (hψ s).1 s.2
  haveI hloc : IsLocalization M (regAt ξ p) := by
    refine (isLocalization_iff M _).2 ⟨fun s => ?_, fun a => ?_, fun {a b} e => ?_⟩
    · obtain ⟨h0, _, hinv⟩ := hM s
      exact IsUnit.of_mul_eq_one ⟨_, hinv⟩ (Subtype.ext (mul_inv_cancel₀ h0))
    · obtain ⟨s, hsA, hu, hsa⟩ :=
        (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ o κ x T c p hp a).1 a.2
      refine ⟨(⟨s * a, hsa⟩, ⟨⟨s, hsA⟩, (hψ ⟨s, hsA⟩).2 hu⟩), Subtype.ext ?_⟩
      exact mul_comm (a : Ω) s
    · have : a = b := Subtype.ext (congrArg (fun q : regAt ξ p => (q : Ω)) e)
      exact ⟨1, by rw [this]⟩
  let φ : regAt ξ p →+* R := IsLocalization.lift (M := M) (g := ψ) (fun s => s.2)
  have hφ : ∀ s, φ (i s) = ψ s := fun s => IsLocalization.lift_eq (M := M) (g := ψ) _ s
  refine ⟨φ, ⟨fun a ha => ?_⟩, fun s hs => hφ s⟩
  obtain ⟨⟨b, s⟩, e⟩ := IsLocalization.surj M a
  have e' : φ a * ψ s = ψ b := by
    have h1 := congrArg φ e
    rw [map_mul] at h1
    exact (congrArg (φ a * ·) (hφ s).symm).trans (h1.trans (hφ b))
  have hb : IsUnit (ψ b) := e' ▸ ha.mul s.2
  obtain ⟨b0, _, binv⟩ := (hψ b).1 hb
  have ev : (a : Ω) * (s : Algebra.adjoin o (Set.range fun j => x j / x c)) = b :=
    congrArg Subtype.val e
  refine IsUnit.of_mul_eq_one ⟨_, mul_mem (hmem s) binv⟩ (Subtype.ext ?_)
  change (a : Ω) * (((s : Algebra.adjoin o (Set.range fun j => x j / x c)) : Ω) * (b : Ω)⁻¹) = 1
  rw [← mul_assoc, ev, mul_inv_cancel₀ b0]
end GlobalTheory.CompanionTheory.Ar.TiePoints
