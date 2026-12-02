-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Targets_CurveVertPointResidue_proof_320c059c113b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T18:07:21.782201+00:00
-- url     : https://prove2.me/submissions/9ad95ada-f572-42ab-92be-9744641ead04

import Mathlib
import Definitions.hex_6e.hex_2d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveVertIndexSteps
import Definitions.hex_7b.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsCurveClosedPointChart
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsUnitOfNumMem
import Definitions.hex_f6.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AvoidRing
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_a2.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PCurveVertPointResidue
import Theorems.hex_22.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointResidue_isMultiHomog_sub__403ccbc3b64c
import Theorems.hex_c9.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointResidue_exists_homog_b690ef546a3c
import Theorems.hex_ec.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointResidue_exists_homog_mem_360ac4de18c0
import Theorems.hex_6d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_Targets_CurveVerticalPointResidue_aeval_div_9aece51c76e3
import Theorems.hex_5e.hex_38.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_full_34f05d497a92
import Theorems.hex_f9.hex_76.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_coordProd_not_mem_ea4019939c96
import Theorems.hex_32.hex_64.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_coordProd_8cb4f1e2e87b
import Theorems.hex_f4.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_Inter_AvoidRing_isMultiHomog_mul_92fa4aba8533
import Theorems.hex_b3.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_chart_field_card_fafe5c5a2f24
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_b3.hex_00.Thm_P2M_GroundTheory_Heights__Heights_Targets_ne_zero_of_X_notMem_641fc42e6473
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f
import Theorems.hex_dd.hex_60.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_coordProd_not_mem
import Theorems.hex_b4.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_coordProd
import Theorems.hex_fc.hex_d4.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_isMultiHomog_mul
import Theorems.hex_7b.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_isMultiHomog_mul
import Theorems.hex_63.hex_90.Thm_ReciprocityTheory_ChartRestriction_G_Geo_charOf_prime
import Theorems.hex_98.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_Geo_dim_quot_minimal_add_one
import Theorems.hex_d1.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_isMultiHomogIdeal_of_mem_minimalPrimes
import Theorems.hex_69.hex_06.Thm_P2M_RH_ReciprocityTheory_ChartRestriction_G_Geo_withBot_eq_of_add_one_58e311162724b416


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Inter.AvoidRing
noncomputable section
open CurveVerticalPointResidue
namespace GroundTheory.Heights₂.Heights.Targets
namespace CurveVertPointResidue
theorem _root_.solution (hC : CurveClosedPointChart.Statement) :
    CurveVertPointResidue.Statement := by
  intro K _ ι _ Ω _ y s d hP hs hsP W hW
  classical
  obtain ⟨-, ⟨hPp, hPh, -⟩, -, hPdim⟩ := id hP
  obtain ⟨hWmin, hWrel⟩ := hW
  have hWp : W.IsPrime := hWmin.1.1
  have := hWp
  have := hPp
  have hPW : mCoordIdeal y ≤ W := le_sup_left.trans hWmin.1.2
  have hWmh : IsMultiHomogIdeal W := isMultiHomogIdeal_of_mem_minimalPrimes hPh hs hWmin
  have hdim : ringKrullDim (MRing ι ⧸ W) = ((0 + Fintype.card K : ℕ) : WithBot ℕ∞) := by
    have h1 := dim_quot_minimal_add_one (mCoordIdeal y) W s hsP hWmin
    rw [hPdim] at h1
    exact withBot_eq_of_add_one
      (by rw [h1, show 1 + Fintype.card K = 0 + Fintype.card K + 1 by omega])
  have hvert : ¬ IsHorizontal W :=
    IndefiniteRowSideFullHecke.HeightsSet.CurveDivVertical.full K ι _ s d hP hs hsP W ⟨hWmin, hWrel⟩
  have : Fact (charOf W).Prime := ⟨charOf_prime hWp hvert⟩
  have hp : (C ((charOf W : ℕ) : ℤ) : MRing ι) ∈ W := by
    have hgen := Submodule.IsPrincipal.generator_mem (W.comap (C : ℤ →+* MRing ι))
    have : ((charOf W : ℕ) : ℤ) ∈ W.comap (C : ℤ →+* MRing ι) := by
      unfold charOf
      rw [Int.natCast_natAbs]
      rcases abs_choice (Submodule.IsPrincipal.generator (W.comap (C : ℤ →+* MRing ι))) with h | h <;> rw [h]
      · exact hgen
      · exact neg_mem hgen
    exact Ideal.mem_comap.mp this
  set c : ∀ k, ι k := fun k => (hWrel k).choose with hc
  have hcW : ∀ k, (X ⟨k, c k⟩ : MRing ι) ∉ W := fun k => (hWrel k).choose_spec
  set I0 := Ideal.span (Set.range fun k => (X ⟨k, c k⟩ : MRing ι) - 1) with hI0
  set J := W ⊔ I0 with hJ
  have hgeo : ∀ b, geoNum 0 W b = ((Module.length ℤ (MRing ι ⧸ J)).toNat : ℤ) := by
    intro b
    rw [geoNum, dif_pos hWrel]
  obtain ⟨hF, hFin, hcard⟩ := Inter.regularityLocalResidue_holds.chart_field_card hWmh hcW hdim (charOf W) hp
  letI : Field (MRing ι ⧸ J) := hF.toField
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := fun k => ne_zero_of_X_notMem fun h => hcW k (hPW h)
  have hD : ∀ n : K → ℕ, (∏ k, y ⟨k, c k⟩ ^ n k) ≠ 0 := fun n =>
    Finset.prod_ne_zero_iff.mpr fun k _ => pow_ne_zero _ (hyc k)
  have haevalD : ∀ n : K → ℕ, aeval y (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ n k) = ∏ k, y ⟨k, c k⟩ ^ n k := by
    intro n
    simp [map_prod]

  let φ : MRing ι →+* Ω := (aeval fun p => y p / y ⟨p.1, c p.1⟩).toRingHom
  have hφX : ∀ p, φ (X p) = y p / y ⟨p.1, c p.1⟩ := fun p => aeval_X _ _
  have hφc : ∀ k, φ (X ⟨k, c k⟩) = 1 := fun k => by rw [hφX, div_self (hyc k)]
  have hφform : ∀ G n, IsMultiHomog G n → φ G = aeval y G * (∏ k, y ⟨k, c k⟩ ^ n k)⁻¹ :=
    fun G n hG => aeval_div y c G n hG
  have hspan : I0 ≤ RingHom.ker φ := by
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_sub, map_one, hφc, sub_self]
  have hker : RingHom.ker φ ≤ J := by
    intro f hf
    rw [RingHom.mem_ker] at hf
    have hχ : ∀ k, Ideal.Quotient.mk I0 (X ⟨k, c k⟩) = 1 := fun k => by
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      exact Ideal.subset_span ⟨k, rfl⟩
    obtain ⟨n, G, hG, hGf⟩ := exists_homog _ c hχ f
    have hd : G - f ∈ I0 := Ideal.Quotient.eq.mp hGf
    have hG0 : aeval y G = 0 := by
      have h := hspan hd
      rw [RingHom.mem_ker, map_sub, hf, sub_zero, hφform G n hG] at h
      exact (mul_eq_zero.mp h).resolve_right (inv_ne_zero (hD n))
    have hGJ : G ∈ J := Ideal.mem_sup_left (hPW (LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y hG hG0))
    simpa using sub_mem hGJ (Ideal.mem_sup_right hd : G - f ∈ J)

  have hB : ∀ b : curveRing y, ∃ f, φ f = b := by
    intro b
    have hb := mem_curveRing.mp b.2 c hyc
    rw [chartRingZ, Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨f, hf⟩ := (AlgHom.mem_range _).mp hb
    exact ⟨f, hf⟩
  have hBr : ∀ b : curveRing y, (curveRing y).subtype b ∈ φ.range := fun b => hB b
  let e := RingHom.quotientKerEquivRange φ
  let ψ : φ.range →+* (MRing ι ⧸ J) := (Ideal.Quotient.factor hker).comp e.symm.toRingHom
  have hψ : ∀ f (h : φ f ∈ φ.range), ψ ⟨φ f, h⟩ = Ideal.Quotient.mk J f := by
    intro f h
    have h' : e.symm ⟨φ f, h⟩ = Ideal.Quotient.mk (RingHom.ker φ) f := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    show Ideal.Quotient.factor hker (e.symm ⟨φ f, h⟩) = _
    rw [h', Ideal.Quotient.factor_mk]
  let incl : curveRing y →+* φ.range := (curveRing y).subtype.codRestrict φ.range hBr
  let Θ : curveRing y →+* (MRing ι ⧸ J) := ψ.comp incl
  have hΘ : ∀ (b : curveRing y) f, φ f = b → Θ b = Ideal.Quotient.mk J f := by
    intro b f hf
    have h' : incl b = ⟨φ f, RingHom.mem_range_self φ f⟩ := Subtype.ext hf.symm
    show ψ (incl b) = _
    rw [h']
    exact hψ f _
  have hΘmul : ∀ (b₁ b₂ : curveRing y) g, (b₁ : Ω) * φ g = b₂ →
      Θ b₁ * Ideal.Quotient.mk J g = Θ b₂ := by
    intro b₁ b₂ g h
    obtain ⟨f, hf⟩ := hB b₁
    rw [hΘ b₁ f hf, hΘ b₂ (f * g) (by rw [map_mul, hf, h]), map_mul]

  have : Finite (MRing ι ⧸ J) := hFin
  have hFF : IsField Θ.range := Finite.isDomain_to_isField _
  have hmax : (RingHom.ker Θ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (MulEquiv.isField hFF (RingHom.quotientKerEquivRange Θ).toMulEquiv)

  obtain ⟨t, hyt, hrat⟩ := hC K ι Ω y hP (RingHom.ker Θ) hmax
  have hgen : ∀ u : Σ k, ι k, Ideal.Quotient.mk J (X u) ∈ Θ.range := by
    rintro ⟨k, u⟩
    obtain ⟨ac, bc, hbc, hc'⟩ := hrat ⟨k, c k⟩
    obtain ⟨au, bu, hbu, hu'⟩ := hrat ⟨k, u⟩
    dsimp only at hc' hu'
    have hyk := hyc k
    have hytk := hyt k
    have hac : Θ ac ≠ 0 := by
      intro h0
      apply hbc
      rw [RingHom.mem_ker, ← hΘmul ac bc (X ⟨k, t k⟩) ?_, h0, zero_mul]
      rw [hφX, ← hc']
      field_simp
    have hbu' : Θ bu ≠ 0 := fun h0 => hbu (RingHom.mem_ker.mpr h0)
    have key : Θ (bu * ac) * Ideal.Quotient.mk J (X ⟨k, u⟩) = Θ (au * bc) := by
      refine hΘmul _ _ _ ?_
      push_cast
      rw [hφX, ← hu', ← hc']
      field_simp
    have hx : Θ (bu * ac) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hbu' hac
    obtain ⟨w, hw⟩ := hFF.mul_inv_cancel (a := ⟨Θ (bu * ac), bu * ac, rfl⟩)
      (fun h => hx (congrArg Subtype.val h))
    have hw' : Θ (bu * ac) * (w : MRing ι ⧸ J) = 1 := congrArg Subtype.val hw
    have h2 : Ideal.Quotient.mk J (X ⟨k, u⟩) = Θ (au * bc) * w := by
      rw [← key, mul_comm (Θ (bu * ac)), mul_assoc, hw', mul_one]
    rw [h2]
    exact mul_mem ⟨au * bc, rfl⟩ w.2
  have hsurj : Function.Surjective Θ := by
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    suffices h : Ideal.Quotient.mk J f ∈ Θ.range from h
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [show Ideal.Quotient.mk J (C a) = (a : MRing ι ⧸ J) from
        eq_intCast ((Ideal.Quotient.mk J).comp C) a]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul]
      exact mul_mem hp (hgen i)

  have hkerΘ : RingHom.ker Θ = curvePtIdeal y W := by
    apply le_antisymm
    · intro b hb
      rw [RingHom.mem_ker] at hb
      obtain ⟨f, hf⟩ := hB b
      rw [hΘ b f hf, Ideal.Quotient.eq_zero_iff_mem] at hb
      obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hb
      obtain ⟨n, G, hGW, hG, hφG⟩ := exists_homog_mem φ c hφc hWmh hw
      have h1 : (b : Ω) = aeval y G * (∏ k, y ⟨k, c k⟩ ^ n k)⁻¹ := by
        rw [← hφform G n hG, hφG, ← hf, map_add, hspan hz, add_zero]
      refine Ideal.subset_span ⟨n, G, ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ n k, hG, isMultiHomog_coordProd c n, hGW,
        coordProd_not_mem hWp c hcW n, ?_⟩
      rw [h1, haevalD, mul_assoc, inv_mul_cancel₀ (hD n), mul_one]
    · refine Ideal.span_le.mpr ?_
      rintro b ⟨n, g, h, hg, hh, hgW, hhW, hbgh⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      obtain ⟨f, hf⟩ := hB b
      have hid : (b : Ω) * φ h = φ g := by
        rw [hφform h _ hh, hφform g _ hg, ← mul_assoc, hbgh]
      rw [hΘ b f hf]
      have h1 : Ideal.Quotient.mk J f * Ideal.Quotient.mk J h = 0 := by
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
        have h3 : f * h - g ∈ J := hker (by rw [RingHom.mem_ker, map_sub, map_mul, hf, hid, sub_self])
        simpa using add_mem h3 (Ideal.mem_sup_left hgW : g ∈ J)
      have h2 : Ideal.Quotient.mk J h ≠ 0 := by
        rw [Ne, Ideal.Quotient.eq_zero_iff_mem]
        intro hJh
        obtain ⟨w, hw, z, hz, hwz⟩ := Submodule.mem_sup.mp hJh
        obtain ⟨n', G, hGW, hG, hφG⟩ := exists_homog_mem φ c hφc hWmh hw
        have e1 : φ G = φ h := by rw [hφG, ← hwz, map_add, hspan hz, add_zero]
        have hmem : G * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ n k - h * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ n' k ∈
            mCoordIdeal y := by
          refine LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y (d := n' + n)
            (isMultiHomog_sub' (isMultiHomog_mul hG (isMultiHomog_coordProd c n)) ?_) ?_
          · rw [add_comm n']
            exact isMultiHomog_mul hh (isMultiHomog_coordProd c n')
          · rw [hφform G n' hG, hφform h _ hh] at e1
            rw [map_sub, map_mul, map_mul, haevalD, haevalD, sub_eq_zero]
            have hn := hD n
            have hn' := hD n'
            field_simp at e1
            linear_combination e1
        have h4 : h * ∏ k, (X ⟨k, c k⟩ : MRing ι) ^ n' k ∈ W := by
          have h5 := sub_mem (Ideal.mul_mem_right (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ n k) W hGW) (hPW hmem)
          simpa using h5
        rcases hWp.mem_or_mem h4 with h3 | h3
        · exact hhW h3
        · exact coordProd_not_mem hWp c hcW n' h3
      exact (mul_eq_zero.mp h1).resolve_right h2

  let eq : (curveRing y ⧸ curvePtIdeal y W) ≃+* (MRing ι ⧸ J) :=
    (Ideal.quotEquivOfEq hkerΘ.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Nat.card_congr eq.toEquiv, hcard, hgeo]
  push_cast
  rw [Real.log_pow]
end CurveVertPointResidue
end GroundTheory.Heights₂.Heights.Targets
