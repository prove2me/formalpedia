-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveVertPointNagata_proof_2a6012451f7c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:24:15.757908+00:00
-- url     : https://prove2.me/submissions/616b0bb8-ffca-46ad-82d3-c6b3910be003

import Mathlib
import Definitions.hex_90.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertPointNagata
import Definitions.hex_47.hex_5f.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_CurveCountObjects
import Definitions.hex_6e.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingPow
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_a6.hex_73.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertPointNagata
import Theorems.hex_51.hex_17.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointNagata_aeval_eq_eval__e50f1199a6e0
import Theorems.hex_34.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointNagata_isMultiHomog_comp_6b576089bb18
import Theorems.hex_d8.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointNagata_aeval_mul_of_isMultiHomog_1df7fe6be52b
import Theorems.hex_b8.hex_9d.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointNagata_aeval_C_mul_X_of_isMultiHomog_1c91891aa8ea
import Theorems.hex_88.hex_08.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointNagata_coeff_aeval_C_mul_X_fdb1c1401efd
import Theorems.hex_6d.hex_81.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_component_mem_5ccd5932e898
import Theorems.hex_41.hex_9e.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingPow_exists_component_not_mem_acd119a4b79d
import Theorems.hex_05.hex_6d.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mConeMap_of_isMultiHomog_507fb917434b
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_b3.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Targets_ne_zero_of_X_notMem_641fc42e6473
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open CurveVerticalPointNagata
namespace GroundTheory.Heights₂.Heights.Targets
namespace CurveVertPointNagata
theorem _root_.solution (hCh : CurveVertPointChart.Statement) : CurveVertPointNagata.Statement := by
  intro K _ ι _ Ω _ y s d hP hs hsP W hW c hc _ _ a b hb hab
  classical

  have hPW : mCoordIdeal y ≤ W := le_sup_left.trans hW.1.1.2
  have hPh : IsMultiHomogIdeal (mCoordIdeal y) := hP.2.1.2.1
  have hWh : IsMultiHomogIdeal W := isMultiHomogIdeal_of_mem_minimalPrimes hPh hs hW.1
  have hformP : ∀ (g : MRing ι) (e : K → ℕ), IsMultiHomog g e → g ∈ mCoordIdeal y → aeval y g = 0 := by
    intro g e hg hgP
    have h0 : mConeMap y g = 0 := hgP
    rw [LowerBoundFree.mConeMap_of_isMultiHomog y hg] at h0
    rcases mul_eq_zero.mp h0 with h | h
    · exact MvPolynomial.C_eq_zero.mp h
    · exact absurd h (Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (X_ne_zero _))
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => ne_zero_of_X_notMem fun h => hc k (hPW h)
  have hycp : ∀ e : K → ℕ, ∏ k, y ⟨k, c k⟩ ^ e k ≠ 0 := fun e =>
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hyc k)

  set m := curvePtIdeal y W with hm
  let Bm := Localization.AtPrime m
  let r : (Σ k, ι k) → Bm := fun p =>
    IsLocalization.mk' Bm (a p) (⟨b p, hb p⟩ : m.primeCompl)
  obtain ⟨φ, hφ, hφalg, hφmk, hφaeval⟩ : ∃ φ : Bm →+* Ω, Function.Injective φ ∧
      (∀ β : curveRing y, φ (algebraMap _ Bm β) = β) ∧
      (∀ (α : curveRing y) (β : m.primeCompl), (α : Ω) = (β : Ω) * φ (IsLocalization.mk' Bm α β)) ∧
      ∀ g : MRing ι, φ (aeval r g) = aeval (fun p => y p / y ⟨p.1, c p.1⟩) g := by
    have hu : ∀ u : m.primeCompl, IsUnit ((curveRing y).subtype u) := by
      intro u
      refine isUnit_iff_ne_zero.mpr fun h => u.2 ?_
      have : (u : curveRing y) = 0 := Subtype.ext h
      rw [this]
      exact zero_mem _
    refine ⟨IsLocalization.lift hu, (IsLocalization.lift_injective_iff (hg := hu)).mpr fun x z =>
      ⟨fun h => by rw [IsLocalization.injective Bm (Ideal.primeCompl_le_nonZeroDivisors m) h],
        fun h => by rw [Subtype.ext h]⟩, fun β => IsLocalization.lift_eq hu β,
      fun α β => by
        have := (IsLocalization.lift_mk'_spec (S := Bm) hu α
          (IsLocalization.lift hu (IsLocalization.mk' Bm α β)) β).mp rfl
        exact this, fun g => ?_⟩
    rw [aeval_eq_eval₂, aeval_eq_eval₂, MvPolynomial.eval₂_comp_left,
      show (IsLocalization.lift hu).comp (Int.castRingHom Bm) = Int.castRingHom Ω from RingHom.ext_int _ _]
    congr 1
    funext p
    show IsLocalization.lift hu (IsLocalization.mk' Bm (a p) (⟨b p, hb p⟩ : m.primeCompl)) = _
    rw [IsLocalization.lift_mk'_spec]
    exact (hab p).symm
  have hφev : ∀ (g : MRing ι) (e : K → ℕ), IsMultiHomog g e →
      φ (aeval r g) = aeval y g / ∏ k, y ⟨k, c k⟩ ^ e k := fun g e hg => by
    have h1 := aeval_mul_of_isMultiHomog y (fun k => (y ⟨k, c k⟩)⁻¹) hg
    simp only [inv_pow, Finset.prod_inv_distrib, ← div_eq_mul_inv] at h1
    rw [hφaeval, h1]

  have hcrit : ∀ (g : MRing ι) (e : K → ℕ), IsMultiHomog g e →
      (g ∈ W ↔ aeval r g ∈ IsLocalRing.maximalIdeal Bm) := by
    intro g e hg
    have h3 := (hCh K ι Ω y s d hP hs hsP W hW c hc).2.2 e g hg
    constructor
    · intro hgW
      obtain ⟨α, β, hα, hβ, he⟩ := h3.mp hgW
      have : aeval r g = IsLocalization.mk' Bm α (⟨β, hβ⟩ : m.primeCompl) := by
        apply hφ
        have h1 := hφmk α ⟨β, hβ⟩
        have hβ0 : (β : Ω) ≠ 0 := fun h => hβ (by rw [show β = 0 from Subtype.ext h]; exact zero_mem _)
        rw [hφev g e hg]
        apply mul_left_cancel₀ hβ0
        rw [← h1, mul_div_assoc', he, mul_div_cancel_right₀ _ (hycp e)]
      rw [this]
      exact (IsLocalization.AtPrime.mk'_mem_maximal_iff Bm m α _).mpr hα
    · intro hg'
      obtain ⟨⟨α, β⟩, hαβ⟩ := IsLocalization.mk'_surjective m.primeCompl (aeval r g)
      have hα : α ∈ m := by
        rw [← hαβ] at hg'
        exact (IsLocalization.AtPrime.mk'_mem_maximal_iff Bm m α β).mp hg'
      refine h3.mpr ⟨α, β, hα, β.2, ?_⟩
      have h1 := hφmk α β
      change IsLocalization.mk' Bm α β = aeval r g at hαβ
      rw [hαβ, hφev g e hg] at h1
      rw [h1, mul_div_assoc', div_mul_cancel₀ _ (hycp e)]

  let ψ : MRing ι →ₐ[ℤ] MvPolynomial K Bm :=
    aeval (fun p : (Σ k, ι k) => MvPolynomial.C (r p) * MvPolynomial.X p.1)
  let M := (IsLocalRing.maximalIdeal Bm).map (MvPolynomial.C : Bm →+* MvPolynomial K Bm)
  let N := mNagataRing K Bm
  have hψcoeff : ∀ f (n : K →₀ ℕ), (ψ f).coeff n = aeval r (comp (⇑n) f) := fun f n =>
    coeff_aeval_C_mul_X r f n
  have hψform : ∀ (G : MRing ι) (e : K → ℕ), IsMultiHomog G e →
      ψ G = MvPolynomial.C (aeval r G) * ∏ k, (MvPolynomial.X k : MvPolynomial K Bm) ^ e k :=
    fun G e hG => aeval_C_mul_X_of_isMultiHomog r hG
  have hrc : ∀ k, r ⟨k, c k⟩ = 1 := by
    intro k
    apply hφ
    have h1 := hφaeval (X ⟨k, c k⟩)
    rw [aeval_X, aeval_X] at h1
    rw [h1, map_one]
    exact div_self (hyc k)
  have hψX : ∀ k, ψ (X ⟨k, c k⟩) = MvPolynomial.X k := by
    intro k
    rw [show ψ (X ⟨k, c k⟩) = MvPolynomial.C (r ⟨k, c k⟩) * MvPolynomial.X k from aeval_X _ _, hrc, map_one,
      one_mul]
  have hψW : ∀ h ∈ W, ψ h ∈ M := by
    intro h hh
    rw [MvPolynomial.mem_map_C_iff]
    intro n
    rw [hψcoeff]
    exact (hcrit _ _ (isMultiHomog_comp _ h)).mp (Inter.LocRingPow.component_mem hWh hh _)
  have hψnot : ∀ g ∉ W, ψ g ∉ M := by
    intro g hg hM
    obtain ⟨D, hD⟩ := Inter.LocRingPow.exists_component_not_mem hg
    rw [MvPolynomial.mem_map_C_iff] at hM
    have := hM (Finsupp.equivFunOnFinite.symm D)
    rw [hψcoeff, Finsupp.coe_equivFunOnFinite_symm] at this
    exact hD ((hcrit _ _ (isMultiHomog_comp D g)).mpr this)
  have hψP : ∀ f, ψ f = 0 ↔ f ∈ mCoordIdeal y := by
    intro f
    constructor
    · intro h0
      by_contra hf
      obtain ⟨D, hD⟩ := Inter.LocRingPow.exists_component_not_mem hf
      have h1 := congrArg (fun q => MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm D) q) h0
      simp only [MvPolynomial.coeff_zero] at h1
      rw [hψcoeff, Finsupp.coe_equivFunOnFinite_symm] at h1
      have h2 := congrArg φ h1
      rw [hφev _ _ (isMultiHomog_comp D f), map_zero, div_eq_zero_iff] at h2
      exact hD (LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y (isMultiHomog_comp D f)
        (h2.resolve_right (hycp D)))
    · intro hf
      ext n
      rw [hψcoeff, MvPolynomial.coeff_zero]
      apply hφ
      rw [hφev _ _ (isMultiHomog_comp _ f),
        hformP _ _ (isMultiHomog_comp _ f) (Inter.LocRingPow.component_mem hPh hf _), zero_div, map_zero]

  have hunit : ∀ g : W.primeCompl,
      IsUnit ((algebraMap (MvPolynomial K Bm) N).comp ψ.toRingHom g) := fun g =>
    IsLocalization.map_units N (⟨ψ g, hψnot g g.2⟩ : M.primeCompl)
  let Φ : Localization.AtPrime W →+* N := IsLocalization.lift hunit
  have hΦ : ∀ f, Φ (algebraMap _ _ f) = algebraMap (MvPolynomial K Bm) N (ψ f) := fun f =>
    IsLocalization.lift_eq hunit f
  have hΦmk : ∀ (f : MRing ι) (g : W.primeCompl) (v : N),
      Φ (IsLocalization.mk' _ f g) = v ↔ algebraMap (MvPolynomial K Bm) N (ψ f) =
        algebraMap (MvPolynomial K Bm) N (ψ g) * v := fun f g v =>
    IsLocalization.lift_mk'_spec hunit f v g
  have hinjN : Function.Injective (algebraMap (MvPolynomial K Bm) N) :=
    IsLocalization.injective (R := MvPolynomial K Bm) (M := M.primeCompl) N
      (Ideal.primeCompl_le_nonZeroDivisors M)
  refine ⟨Φ, ?_, ?_, hΦ⟩
  ·
    have hΦmax : ∀ x ∈ IsLocalRing.maximalIdeal (Localization.AtPrime W),
        Φ x ∈ M.map (algebraMap (MvPolynomial K Bm) N) := by
      intro x hx
      rw [← Localization.AtPrime.map_eq_maximalIdeal] at hx
      have hle : (W.map (algebraMap _ (Localization.AtPrime W))).map Φ ≤
          M.map (algebraMap (MvPolynomial K Bm) N) := by
        rw [Ideal.map_map, Ideal.map_le_iff_le_comap]
        intro h hh
        rw [Ideal.mem_comap, RingHom.comp_apply, hΦ]
        exact Ideal.mem_map_of_mem _ (hψW h hh)
      exact hle (Ideal.mem_map_of_mem Φ hx)
    have hloc : ∀ x, IsUnit (Φ x) → IsUnit x := by
      intro x hx
      by_contra hu
      have hmem := hΦmax x ((IsLocalRing.mem_maximalIdeal _).mpr hu)
      rw [Localization.AtPrime.map_eq_maximalIdeal] at hmem
      exact (IsLocalRing.mem_maximalIdeal _).mp hmem hx

    have hpoly : ∀ f : MRing ι, ∃ x, Φ x = algebraMap (MvPolynomial K Bm) N (MvPolynomial.C (aeval r f)) := by
      intro f
      induction f using MvPolynomial.induction_on' with
      | monomial u a0 =>
        have hu : IsMultiHomog (monomial u a0 : MRing ι) (fun k => ∑ i, u ⟨k, i⟩) := by
          intro n hn k
          have := Finset.mem_singleton.mp (support_monomial_subset hn)
          subst this
          rfl
        have hXc : (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (∑ i, u ⟨k, i⟩)) ∈ W.primeCompl :=
          Submonoid.prod_mem _ fun k _ => Submonoid.pow_mem _ (show X ⟨k, c k⟩ ∈ W.primeCompl from hc k) _
        have hψXc : ψ (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (∑ i, u ⟨k, i⟩)) =
            ∏ k, (MvPolynomial.X k : MvPolynomial K Bm) ^ (∑ i, u ⟨k, i⟩) := by
          simp only [map_prod, map_pow, hψX]
        refine ⟨IsLocalization.mk' (Localization.AtPrime W) (monomial u a0) (⟨_, hXc⟩ : W.primeCompl),
          (hΦmk _ _ _).mpr ?_⟩
        rw [← map_mul]
        congr 1
        show ψ (monomial u a0) = ψ (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ (∑ i, u ⟨k, i⟩)) * _
        rw [hψform _ _ hu, hψXc, mul_comm]
      | add p q hp hq =>
        obtain ⟨x, hx⟩ := hp
        obtain ⟨x', hx'⟩ := hq
        exact ⟨x + x', by rw [map_add, hx, hx', map_add, map_add, map_add]⟩

    have hC : ∀ q : Bm, ∃ x, Φ x = algebraMap (MvPolynomial K Bm) N (MvPolynomial.C q) := by
      intro q
      obtain ⟨⟨β, γ⟩, hq⟩ := IsLocalization.mk'_surjective m.primeCompl q
      change IsLocalization.mk' Bm β γ = q at hq
      subst hq
      have hB : ∀ β : curveRing y, ∃ f : MRing ι, aeval r f = algebraMap _ Bm β := by
        intro β
        have hβ := mem_curveRing.mp β.2 c hyc
        rw [chartRingZ, Algebra.adjoin_range_eq_range_aeval] at hβ
        obtain ⟨f, hf⟩ := hβ
        exact ⟨f, hφ (by rw [hφaeval, hφalg]; exact hf)⟩
      obtain ⟨f1, e1⟩ := hB β
      obtain ⟨f2, e2⟩ := hB γ
      obtain ⟨x1, h1⟩ := hpoly f1
      obtain ⟨x2, h2⟩ := hpoly f2
      obtain ⟨u, rfl⟩ := hloc x2 (by
        rw [h2, e2]
        exact ((IsLocalization.map_units Bm γ).map MvPolynomial.C).map (algebraMap _ N))
      have hβγ : algebraMap (MvPolynomial K Bm) N (MvPolynomial.C (algebraMap _ Bm β)) =
          algebraMap (MvPolynomial K Bm) N (MvPolynomial.C (IsLocalization.mk' Bm β γ)) * Φ ↑u := by
        rw [h2, e2, ← map_mul, ← map_mul, IsLocalization.mk'_spec]
      refine ⟨x1 * ↑u⁻¹, ?_⟩
      rw [map_mul, h1, e1, hβγ, mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
    have hIm : ∀ q : MvPolynomial K Bm, ∃ x, Φ x = algebraMap (MvPolynomial K Bm) N q := by
      intro q
      refine MvPolynomial.induction_on (motive := fun q => ∃ x, Φ x = algebraMap (MvPolynomial K Bm) N q) q hC
        (fun p q hp hq => ?_) (fun p k hp => ?_)
      · obtain ⟨x, hx⟩ := hp
        obtain ⟨x', hx'⟩ := hq
        exact ⟨x + x', by rw [map_add, hx, hx', map_add]⟩
      · obtain ⟨x, hx⟩ := hp
        refine ⟨x * algebraMap (MRing ι) (Localization.AtPrime W) (X ⟨k, c k⟩ : MRing ι), ?_⟩
        rw [map_mul, hx, hΦ, hψX, map_mul]
    intro z
    obtain ⟨⟨q, q'⟩, hz⟩ := IsLocalization.mk'_surjective M.primeCompl z
    change IsLocalization.mk' N q q' = z at hz
    subst hz
    obtain ⟨x1, h1⟩ := hIm q
    obtain ⟨x2, h2⟩ := hIm q'
    obtain ⟨u, rfl⟩ := hloc x2 (by rw [h2]; exact IsLocalization.map_units N q')
    refine ⟨x1 * ↑u⁻¹, ?_⟩
    rw [IsLocalization.eq_mk'_iff_mul_eq, ← h1, ← h2, ← map_mul, mul_assoc, Units.inv_mul, mul_one]
  ·
    ext x
    rw [RingHom.mem_ker]
    constructor
    · intro hx
      obtain ⟨⟨f, g⟩, rfl⟩ := IsLocalization.mk'_surjective W.primeCompl x
      have h1 := (hΦmk f g 0).mp hx
      rw [mul_zero, ← map_zero (algebraMap (MvPolynomial K Bm) N)] at h1
      have hf : f ∈ mCoordIdeal y := (hψP f).mp (hinjN h1)
      change IsLocalization.mk' (Localization.AtPrime W) f g ∈ _
      rw [IsLocalization.mk'_eq_mul_mk'_one]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ hf)
    · intro hx
      have hle : (mCoordIdeal y).map (algebraMap _ (Localization.AtPrime W)) ≤ RingHom.ker Φ := by
        rw [Ideal.map_le_iff_le_comap]
        intro f hf
        rw [Ideal.mem_comap, RingHom.mem_ker, hΦ, (hψP f).mpr hf, map_zero]
      exact hle hx
end CurveVertPointNagata
end GroundTheory.Heights₂.Heights.Targets
