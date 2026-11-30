-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TiePoints.existsUnique_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:37:24.875881+00:00
-- url     : https://prove2.me/submissions/d1621bc3-c74d-4f7e-b930-050e6656ae9d

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_1f.hex_47.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueCentreLocalHomStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_3a.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalRingPointsExistsUnique
import Theorems.hex_5f.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_unique
import Theorems.hex_02.hex_ea.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_mul
import Theorems.hex_38.hex_b0.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_exists_valAt
import Theorems.hex_2e.hex_75.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_valAt_inv
import Theorems.hex_99.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_map_aeval_int
import Theorems.hex_16.hex_ff.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_aeval_ratio_eq_zero
import Theorems.hex_76.hex_5e.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_ratio_update
import Theorems.hex_94.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_TiePoints_exists_local_ext
import Theorems.hex_36.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ValHom_exists_valAt_hom
import Theorems.hex_05.hex_32.Thm_GlobalTheory_T_existsUnique_centre_local_hom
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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TiePoints
open AlgebraicGeometry CategoryTheory MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R] {z : Spec (CommRingCat.of R) ⟶ X}
variable {K : Type} [Fintype K] {J : K → Type} {y : (Σ k, J k) → Ω}
set_option maxHeartbeats 2000000
namespace GlobalTheory.CompanionTheory.Ar.TiePoints
theorem _root_.solution (T : CoordTie ℤ ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩))
    (w : (Σ k, J k) → R) (hu : ∀ k, ∃ c, IsUnit (w ⟨k, c⟩))
    (hk : ∀ g ∈ mCoordIdeal y, aeval w g = 0) :
    ∃! z : Spec (CommRingCat.of R) ⟶ X, genPt ξ ⤳ centre z ∧ CoordsAt ξ y z w := by
  classical
  have hξ := T.gen
  choose c hc using hu
  have hyne : ∀ p, IsUnit (w p) → y p ≠ 0 := by
    intro p hp e
    have h1 : (MvPolynomial.X p : MvPolynomial (Σ k, J k) ℤ) ∈ mCoordIdeal y := by
      change mConeMap y (MvPolynomial.X p) = 0
      simp [mConeMap, e]
    have h2 := hk _ h1
    rw [aeval_X] at h2
    exact hp.ne_zero h2
  have hy : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => hyne _ (hc k)
  have hxc : (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) c ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun k _ => hy k
  obtain ⟨x, hx⟩ : ∃ x : ((k : K) → J k) → Ω, x = fun c' => ∏ k, y ⟨k, c' k⟩ := ⟨_, rfl⟩
  rw [← hx] at T hxc
  let t : (Σ k, J k) → Ω := fun p => y p / y ⟨p.1, c p.1⟩
  have htA : ∀ p, t p ∈ Algebra.adjoin ℤ (Set.range fun j => x j / x c) := by
    rintro ⟨k, i⟩
    have h1 : t ⟨k, i⟩ = x (Function.update c k i) / x c := by
      rw [hx]
      exact (ratio_update y c hy k i).symm
    rw [h1]
    exact Algebra.subset_adjoin ⟨_, rfl⟩
  let π : MvPolynomial (Σ k, J k) ℤ →ₐ[ℤ] Algebra.adjoin ℤ (Set.range fun j => x j / x c) :=
    aeval (fun p => ⟨t p, htA p⟩)
  have hπ : ∀ f, ((π f : Algebra.adjoin ℤ (Set.range fun j => x j / x c)) : Ω) = aeval t f :=
    fun f => by
      change (Algebra.adjoin ℤ (Set.range fun j => x j / x c)).val (aeval _ f) = _
      rw [MvPolynomial.comp_aeval_apply]
      rfl
  have hsurj : Function.Surjective π := by
    intro a
    have h1 : Algebra.adjoin ℤ (Set.range fun j => x j / x c) ≤
        (aeval t : MvPolynomial (Σ k, J k) ℤ →ₐ[ℤ] Ω).range := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨j, rfl⟩
      refine ⟨∏ k, MvPolynomial.X ⟨k, j k⟩, ?_⟩
      change aeval t (∏ k, MvPolynomial.X ⟨k, j k⟩) = _
      rw [map_prod, hx]
      simp only [aeval_X, t]
      exact Finset.prod_div_distrib _ _
    obtain ⟨f, hf⟩ := h1 a.2
    exact ⟨f, Subtype.ext ((hπ f).trans hf)⟩
  let u : K → R := fun k => (((hc k).unit⁻¹ : Rˣ) : R)
  have hu1 : ∀ k, w ⟨k, c k⟩ * u k = 1 := fun k => (hc k).mul_val_inv
  have huu : ∀ k, IsUnit (u k) := fun k => Units.isUnit _
  let s : (Σ k, J k) → R := fun p => w p * u p.1
  have hker : ∀ f, π f = 0 → aeval s f = 0 := by
    intro f hf
    refine aeval_ratio_eq_zero y c hy w u hu1 hk f ?_
    rw [← show _ = aeval t f from hπ f, hf]
    rfl
  let ψ : Algebra.adjoin ℤ (Set.range fun j => x j / x c) →+* R :=
    RingHom.liftOfSurjective (π : _ →+* _) hsurj
      ⟨(aeval s : MvPolynomial (Σ k, J k) ℤ →ₐ[ℤ] R), fun f hf => RingHom.mem_ker.2 (hker f (RingHom.mem_ker.1 hf))⟩
  have hψ : ∀ f, ψ (π f) = aeval s f := fun f =>
    RingHom.liftOfRightInverse_comp_apply _ _ _ _ f
  have hψt : ∀ p, ψ ⟨t p, htA p⟩ = s p := fun p => by
    have h1 := hψ (MvPolynomial.X p)
    rwa [aeval_X, aeval_X] at h1
  let I : Ideal (Algebra.adjoin ℤ (Set.range fun j => x j / x c)) :=
    (IsLocalRing.maximalIdeal R).comap ψ
  haveI hIp : I.IsPrime := Ideal.comap_isPrime ψ _
  have hI : ∀ a, a ∉ I ↔ IsUnit (ψ a) := fun a => by
    simp [I, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  obtain ⟨p, ⟨hpc, hpu⟩, hpuniq⟩ := GlobalTheory.T.prime_chart_existsUnique_point X Ω ξ ℤ _ x T c hxc I hIp
  have hψu : ∀ a, IsUnit (ψ a) ↔ unitAt ξ p (a : Ω) := fun a => (hI a).symm.trans (hpu a)
  obtain ⟨φ, hφl, hφ⟩ := exists_local_ext T hpc ψ hψu
  obtain ⟨z, ⟨hzc, hzv⟩, hzuniq⟩ := GlobalTheory.T.existsUnique_centre_local_hom X Ω ξ hξ p R φ hφl
  have hmem : ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x c), (a : Ω) ∈ regAt ξ p :=
    fun a => (T.ring c hxc a).1 a.2 p hpc
  have hval : ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x c), ValAt ξ z (a : Ω) (ψ a) :=
    fun a => by
      rw [← hφ a (hmem a)]
      exact hzv ⟨a, hmem a⟩
  have hvt : ∀ q, ValAt ξ z (t q) (s q) := fun q => by
    rw [← hψt q]
    exact hval ⟨t q, htA q⟩
  refine ⟨z, ⟨?_, ?_⟩, ?_⟩
  · rw [hzc]
    exact p.2
  · refine ⟨fun k => ⟨c k, hc k⟩, fun k c' hcu => ⟨hyne _ hcu, fun i => ?_⟩⟩
    have hsu : IsUnit (s ⟨k, c'⟩) := hcu.mul (huu k)
    obtain ⟨h0, r', hr', hm⟩ := valAt_inv hξ (hvt ⟨k, c'⟩) hsu
    refine ⟨s ⟨k, i⟩ * r', ?_, ?_⟩
    · have h1 := valAt_mul hξ (hvt ⟨k, i⟩) hr'
      have h2 : t ⟨k, i⟩ * (t ⟨k, c'⟩)⁻¹ = y ⟨k, i⟩ / y ⟨k, c'⟩ := by
        have h3 := hy k
        have h4 := hyne _ hcu
        simp only [t]
        field_simp
      rwa [h2] at h1
    · calc w ⟨k, i⟩ = w ⟨k, i⟩ * (r' * s ⟨k, c'⟩) := by rw [hm, mul_one]
        _ = s ⟨k, i⟩ * r' * w ⟨k, c'⟩ := by
          simp only [s]
          ring
  · rintro z' ⟨h', hz'⟩
    apply hzuniq
    have hv' : ∀ q, ValAt ξ z' (t q) (s q) := by
      rintro ⟨k, i⟩
      obtain ⟨r, v, e⟩ := (hz'.2 k (c k) (hc k)).2 i
      have h1 : s ⟨k, i⟩ = r := by
        change w ⟨k, i⟩ * u k = r
        rw [e, mul_assoc, hu1, mul_one]
      rw [h1]
      exact v
    have hreg : ∀ q, t q ∈ regAt ξ ⟨centre z', h'⟩ := fun q => by
      obtain ⟨_, g, e, _⟩ := hv' q
      exact ⟨g, e⟩
    have hp'c : InChart ξ x c ⟨centre z', h'⟩ := by
      refine ⟨hxc, fun j => ?_⟩
      have h1 : x j / x c = ∏ k, t ⟨k, j k⟩ := by
        rw [hx]
        exact (Finset.prod_div_distrib _ _).symm
      rw [h1]
      exact prod_mem fun k _ => hreg _
    obtain ⟨φ', h1, h2⟩ := ValHom.exists_valAt_hom X Ω ξ R z' h' hξ
    have hmem' : ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x c),
        (a : Ω) ∈ regAt ξ ⟨centre z', h'⟩ :=
      fun a => (T.ring c hxc a).1 a.2 _ hp'c
    let i' : Algebra.adjoin ℤ (Set.range fun j => x j / x c) →+* regAt ξ ⟨centre z', h'⟩ :=
      RingHom.codRestrict ((Algebra.adjoin ℤ (Set.range fun j => x j / x c)).val : _ →+* Ω) _ hmem'
    have hcomp : ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x c), φ' ⟨a, hmem' a⟩ = ψ a := by
      intro a
      obtain ⟨f, rfl⟩ := hsurj a
      rw [hψ]
      have e1 : (φ'.comp i') (aeval (fun p => ⟨t p, htA p⟩) f) =
          aeval (fun q => (φ'.comp i') ⟨t q, htA q⟩) f := map_aeval_int _ _ f
      have e2 : (fun q => (φ'.comp i') ⟨t q, htA q⟩) = s := by
        funext q
        obtain ⟨_, e⟩ := (h1 _ _).1 (hv' q)
        exact e
      rw [e2] at e1
      exact e1
    have hval' : ∀ a : Algebra.adjoin ℤ (Set.range fun j => x j / x c),
        ValAt ξ z' (a : Ω) (ψ a) := fun a => (h1 _ _).2 ⟨hmem' a, hcomp a⟩
    have hpp : (⟨centre z', h'⟩ : Cpt ξ) = p := by
      refine hpuniq _ ⟨hp'c, fun a => (hI a).trans ?_⟩
      rw [← hcomp a]
      exact h2 ⟨a, hmem' a⟩
    refine ⟨congrArg Subtype.val hpp, fun a => ?_⟩
    have ha' : (a : Ω) ∈ regAt ξ ⟨centre z', h'⟩ := hpp ▸ a.2
    obtain ⟨r, hr⟩ := exists_valAt hξ h' ha'
    obtain ⟨σ, hσA, hσu, hσa⟩ := (GlobalTheory.T.regAt_iff_chart_localization X Ω ξ ℤ _ x T c p hpc a).1 a.2
    have e1 := valAt_mul hξ (hval' ⟨σ, hσA⟩) hr
    have e3 : ψ ⟨σ, hσA⟩ * r = ψ ⟨σ * a, hσa⟩ := valAt_unique hξ e1 (hval' ⟨σ * a, hσa⟩)
    have e4 : ψ ⟨σ, hσA⟩ * φ a = ψ ⟨σ * a, hσa⟩ := by
      rw [← hφ ⟨σ, hσA⟩ (hmem _), ← hφ ⟨σ * a, hσa⟩ (hmem _), ← map_mul]
      rfl
    have hun : IsUnit (ψ ⟨σ, hσA⟩) := (hψu _).2 hσu
    have e5 : r = φ a := hun.mul_left_cancel (e3.trans e4.symm)
    rw [← e5]
    exact hr
end GlobalTheory.CompanionTheory.Ar.TiePoints
