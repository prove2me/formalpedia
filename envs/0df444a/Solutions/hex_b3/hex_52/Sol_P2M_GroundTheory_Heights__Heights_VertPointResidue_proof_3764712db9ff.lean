-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_VertPointResidue_proof_3764712db9ff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:07:00.761011+00:00
-- url     : https://prove2.me/submissions/a4119dfd-8226-4b22-bbea-55703a27df9d

import Mathlib
import Definitions.hex_9d.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsVertRIndexSteps
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsUnitOfNumMem
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Definitions.hex_4f.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PVertPointResidue
import Theorems.hex_62.hex_c7.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointResidue_isMultiHomog_iff_fb8717c574c6
import Theorems.hex_36.hex_23.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointResidue_isWH_X_442892dc4b86
import Theorems.hex_36.hex_da.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointResidue_isWH_X_pow_6ddc2bcf94e6
import Theorems.hex_c8.hex_97.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointResidue_isWH_sub_2606edba133c
import Theorems.hex_ea.hex_11.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointResidue_exists_homog_2fc2a6e46147
import Theorems.hex_cf.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointResidue_exists_homog_mem_bf74a76e620e
import Theorems.hex_61.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_VerticalPointResidue_aeval_div_1ef3501bc392
import Theorems.hex_5e.hex_38.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_full_34f05d497a92
import Theorems.hex_b3.hex_82.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_chart_field_card_fafe5c5a2f24
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_4e.hex_f0.Thm_P2M_GroundTheory_Heights__Heights_mem_curveRing_46da28e9018f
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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
noncomputable section
open VerticalPointResidue
namespace GroundTheory.Heights₂.Heights
namespace VertPointResidue
theorem _root_.solution (hC : CurveCharts.Statement) : VertPointResidue.Statement := by
  intro T _ K' _ _ y s hP hs hsP W hW
  classical
  have hP' := hP
  obtain ⟨-, ⟨hPp, hPh, -⟩, -, hPdim⟩ := hP'
  obtain ⟨hWmin, hWrel⟩ := hW
  have hWp : W.IsPrime := hWmin.1.1
  have := hWp
  have := hPp
  have hPW : mCoordIdeal y ≤ W := le_sup_left.trans hWmin.1.2
  have hWmh : IsMultiHomogIdeal W := isMultiHomogIdeal_of_mem_minimalPrimes hPh hs hWmin
  have hdim : ringKrullDim (MRing (fun _ : Unit => T) ⧸ W) =
      ((0 + Fintype.card Unit : ℕ) : WithBot ℕ∞) := by
    have h1 := dim_quot_minimal_add_one (mCoordIdeal y) W s hsP hWmin
    rw [hPdim] at h1
    exact withBot_eq_of_add_one
      (by rw [h1, show 1 + Fintype.card Unit = 0 + Fintype.card Unit + 1 by omega])
  have hvert : ¬ IsHorizontal W :=
    IndefiniteRowSideFullHecke.HeightsSet.CurveDivVertical.full Unit (fun _ => T) _ s _ hP hs hsP W ⟨hWmin, hWrel⟩
  have : Fact (charOf W).Prime := ⟨charOf_prime hWp hvert⟩
  have hp : (C ((charOf W : ℕ) : ℤ) : MRing (fun _ : Unit => T)) ∈ W := by
    have hgen := Submodule.IsPrincipal.generator_mem (W.comap (C : ℤ →+* MRing (fun _ : Unit => T)))
    have : ((charOf W : ℕ) : ℤ) ∈ W.comap (C : ℤ →+* MRing (fun _ : Unit => T)) := by
      unfold charOf
      rw [Int.natCast_natAbs]
      rcases abs_choice (Submodule.IsPrincipal.generator
        (W.comap (C : ℤ →+* MRing (fun _ : Unit => T)))) with h | h <;> rw [h]
      · exact hgen
      · exact neg_mem hgen
    exact Ideal.mem_comap.mp this
  have hcW : ∀ k, (X ⟨k, (hWrel k).choose⟩ : MRing (fun _ : Unit => T)) ∉ W :=
    fun k => (hWrel k).choose_spec
  set J := W ⊔ Ideal.span (Set.range fun k => (X ⟨k, (hWrel k).choose⟩ : MRing (fun _ : Unit => T)) - 1)
    with hJ
  have hgeo : ∀ b, geoNum 0 W b = ((Module.length ℤ (MRing (fun _ : Unit => T) ⧸ J)).toNat : ℤ) := by
    intro b
    rw [geoNum, dif_pos hWrel]
  obtain ⟨hF, hFin, hcard⟩ := Inter.regularityLocalResidue_holds.chart_field_card hWmh hcW hdim (charOf W) hp
  letI : Field (MRing (fun _ : Unit => T) ⧸ J) := hF.toField
  set c : T := (hWrel ()).choose with hc
  have hXc : (X ⟨(), c⟩ : MRing (fun _ : Unit => T)) ∉ W := hcW ()
  have hXc1 : (X ⟨(), c⟩ : MRing (fun _ : Unit => T)) - 1 ∈ J :=
    Ideal.mem_sup_right (Ideal.subset_span ⟨(), rfl⟩)
  have hyc : y ⟨(), c⟩ ≠ 0 := by
    intro h0
    refine hXc (hPW (LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y (isMultiHomog_iff.mpr (isWH_X c)) ?_))
    rw [aeval_X, h0]

  let φ : MRing (fun _ : Unit => T) →+* K' := (aeval fun p => y p / y ⟨(), c⟩).toRingHom
  have hφX : ∀ p, φ (X p) = y p / y ⟨(), c⟩ := fun p => aeval_X _ _
  have hφc : φ (X ⟨(), c⟩) = 1 := by rw [hφX, div_self hyc]
  have hφform : ∀ G n, IsMultiHomog G (fun _ => n) → φ G = aeval y G * (y ⟨(), c⟩ ^ n)⁻¹ :=
    fun G n hG => aeval_div y c G n hG
  have hspan : ∀ z ∈ Ideal.span (Set.range fun k =>
      (X ⟨k, (hWrel k).choose⟩ : MRing (fun _ : Unit => T)) - 1), φ z = 0 := by
    intro z hz
    refine (Ideal.span_le (I := RingHom.ker φ)).mpr ?_ hz
    rintro _ ⟨⟨⟩, rfl⟩
    show (X ⟨(), c⟩ : MRing (fun _ : Unit => T)) - 1 ∈ RingHom.ker φ
    rw [RingHom.mem_ker, map_sub, map_one, hφc, sub_self]
  have hker : RingHom.ker φ ≤ J := by
    intro f hf
    rw [RingHom.mem_ker] at hf
    have hχ : Ideal.Quotient.mk (Ideal.span {(X ⟨(), c⟩ : MRing (fun _ : Unit => T)) - 1})
        (X ⟨(), c⟩) = 1 := by
      rw [← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      exact Ideal.mem_span_singleton_self _
    obtain ⟨n, G, hG, hGf⟩ := exists_homog _ c hχ f
    have hd : G - f ∈ Ideal.span {(X ⟨(), c⟩ : MRing (fun _ : Unit => T)) - 1} :=
      Ideal.Quotient.eq.mp hGf
    have hd' : G - f ∈ J := (Ideal.span_singleton_le_iff_mem _).mpr hXc1 hd
    have hφd : G - f ∈ RingHom.ker φ := (Ideal.span_singleton_le_iff_mem _).mpr
      (by rw [RingHom.mem_ker, map_sub, map_one, hφc, sub_self]) hd
    have hG0 : aeval y G = 0 := by
      rw [RingHom.mem_ker, map_sub, hf, sub_zero, hφform G n hG] at hφd
      exact (mul_eq_zero.mp hφd).resolve_right (inv_ne_zero (pow_ne_zero _ hyc))
    have hGJ : G ∈ J := Ideal.mem_sup_left (hPW (LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y hG hG0))
    simpa using sub_mem hGJ hd'

  have hB : ∀ b : curveRing y, ∃ f, φ f = b := by
    intro b
    have hb := mem_curveRing.mp b.2 (fun _ => c) (fun _ => hyc)
    rw [chartRingZ, Algebra.adjoin_range_eq_range_aeval] at hb
    obtain ⟨f, hf⟩ := (AlgHom.mem_range _).mp hb
    exact ⟨f, hf⟩
  have hBr : ∀ b : curveRing y, (curveRing y).subtype b ∈ φ.range := fun b => hB b
  let e := RingHom.quotientKerEquivRange φ
  let ψ : φ.range →+* (MRing (fun _ : Unit => T) ⧸ J) :=
    (Ideal.Quotient.factor hker).comp e.symm.toRingHom
  have hψ : ∀ f (h : φ f ∈ φ.range), ψ ⟨φ f, h⟩ = Ideal.Quotient.mk J f := by
    intro f h
    have h' : e.symm ⟨φ f, h⟩ = Ideal.Quotient.mk (RingHom.ker φ) f := by
      rw [RingEquiv.symm_apply_eq]
      rfl
    show Ideal.Quotient.factor hker (e.symm ⟨φ f, h⟩) = _
    rw [h', Ideal.Quotient.factor_mk]
  let incl : curveRing y →+* φ.range := (curveRing y).subtype.codRestrict φ.range hBr
  let Θ : curveRing y →+* (MRing (fun _ : Unit => T) ⧸ J) := ψ.comp incl
  have hΘ : ∀ (b : curveRing y) f, φ f = b → Θ b = Ideal.Quotient.mk J f := by
    intro b f hf
    have h' : incl b = ⟨φ f, RingHom.mem_range_self φ f⟩ := Subtype.ext hf.symm
    show ψ (incl b) = _
    rw [h']
    exact hψ f _
  have hΘmul : ∀ (b₁ b₂ : curveRing y) g, (b₁ : K') * φ g = b₂ →
      Θ b₁ * Ideal.Quotient.mk J g = Θ b₂ := by
    intro b₁ b₂ g h
    obtain ⟨f, hf⟩ := hB b₁
    rw [hΘ b₁ f hf, hΘ b₂ (f * g) (by rw [map_mul, hf, h]), map_mul]

  have : Finite (MRing (fun _ : Unit => T) ⧸ J) := hFin
  have hFF : IsField Θ.range := Finite.isDomain_to_isField _
  have hmax : (RingHom.ker Θ).IsMaximal :=
    Ideal.Quotient.maximal_of_isField _ (MulEquiv.isField hFF (RingHom.quotientKerEquivRange Θ).toMulEquiv)

  obtain ⟨-, -, hchart⟩ := hC T K' y hP
  obtain ⟨t, hyt, hrat⟩ := hchart (RingHom.ker Θ) hmax
  have hgen : ∀ u : T, Ideal.Quotient.mk J (X ⟨(), u⟩) ∈ Θ.range := by
    intro u
    obtain ⟨ac, bc, hbc, hc'⟩ := hrat c
    obtain ⟨au, bu, hbu, hu'⟩ := hrat u
    have hac : Θ ac ≠ 0 := by
      intro h0
      apply hbc
      rw [RingHom.mem_ker, ← hΘmul ac bc (X ⟨(), t⟩) ?_, h0, zero_mul]
      rw [hφX, ← hc']
      field_simp
    have hbu' : Θ bu ≠ 0 := fun h0 => hbu (RingHom.mem_ker.mpr h0)
    have key : Θ (bu * ac) * Ideal.Quotient.mk J (X ⟨(), u⟩) = Θ (au * bc) := by
      refine hΘmul _ _ _ ?_
      push_cast
      rw [hφX, ← hu', ← hc']
      field_simp
    have hx : Θ (bu * ac) ≠ 0 := by
      rw [map_mul]
      exact mul_ne_zero hbu' hac
    obtain ⟨w, hw⟩ := hFF.mul_inv_cancel (a := ⟨Θ (bu * ac), bu * ac, rfl⟩)
      (fun h => hx (congrArg Subtype.val h))
    have hw' : Θ (bu * ac) * (w : MRing (fun _ : Unit => T) ⧸ J) = 1 := congrArg Subtype.val hw
    have h2 : Ideal.Quotient.mk J (X ⟨(), u⟩) = Θ (au * bc) * w := by
      rw [← key, mul_comm (Θ (bu * ac)), mul_assoc, hw', mul_one]
    rw [h2]
    exact mul_mem ⟨au * bc, rfl⟩ w.2
  have hsurj : Function.Surjective Θ := by
    intro z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective z
    suffices h : Ideal.Quotient.mk J f ∈ Θ.range from h
    induction f using MvPolynomial.induction_on with
    | C a =>
      rw [show Ideal.Quotient.mk J (C a) = (a : MRing (fun _ : Unit => T) ⧸ J) from
        eq_intCast ((Ideal.Quotient.mk J).comp C) a]
      exact intCast_mem _ a
    | add p q hp hq =>
      rw [map_add]
      exact add_mem hp hq
    | mul_X p i hp =>
      obtain ⟨⟨⟩, u⟩ := i
      rw [map_mul]
      exact mul_mem hp (hgen u)

  have hkerΘ : RingHom.ker Θ = curvePtIdeal y W := by
    apply le_antisymm
    · intro b hb
      rw [RingHom.mem_ker] at hb
      obtain ⟨f, hf⟩ := hB b
      rw [hΘ b f hf, Ideal.Quotient.eq_zero_iff_mem] at hb
      obtain ⟨w, hw, z, hz, rfl⟩ := Submodule.mem_sup.mp hb
      obtain ⟨n, G, hGW, hG, hφG⟩ := exists_homog_mem φ c hφc hWmh hw
      have h1 : (b : K') = aeval y G * (y ⟨(), c⟩ ^ n)⁻¹ := by
        rw [← hφform G n hG, hφG, ← hf, map_add, hspan z hz, add_zero]
      have hXn : IsMultiHomog (X ⟨(), c⟩ ^ n : MRing (fun _ : Unit => T)) (fun _ => n) :=
        isMultiHomog_iff.mpr (isWH_X_pow c n)
      have hXnW : (X ⟨(), c⟩ ^ n : MRing (fun _ : Unit => T)) ∉ W :=
        fun h => hXc (hWp.mem_of_pow_mem n h)
      have hval : (b : K') * aeval y (X ⟨(), c⟩ ^ n : MRing (fun _ : Unit => T)) = aeval y G := by
        rw [h1, map_pow, aeval_X, mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hyc), mul_one]
      have hmemS : ∃ (d : Unit → ℕ) (g h : MRing (fun _ : Unit => T)), IsMultiHomog g d ∧
          IsMultiHomog h d ∧ g ∈ W ∧ h ∉ W ∧ (b : K') * aeval y h = aeval y g :=
by
        refine ⟨fun _ => n, G, X ⟨(), c⟩ ^ n, ?_, ?_, ?_, ?_, ?_⟩
        · exact hG
        · exact hXn
        · exact hGW
        · exact hXnW
        · exact hval
      exact Ideal.subset_span hmemS
    · refine Ideal.span_le.mpr ?_
      rintro b ⟨d, g, h, hg, hh, hgW, hhW, hbgh⟩
      rw [SetLike.mem_coe, RingHom.mem_ker]
      have hd : d = fun _ => d () := funext fun k => by cases k; rfl
      rw [hd] at hg hh
      obtain ⟨f, hf⟩ := hB b
      have hid : (b : K') * φ h = φ g := by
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
        have e1 : φ G = φ h := by rw [hφG, ← hwz, map_add, hspan z hz, add_zero]
        have hmem : G * X ⟨(), c⟩ ^ d () - h * X ⟨(), c⟩ ^ n' ∈ mCoordIdeal y := by
          refine LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y (d := fun _ => n' + d ()) ?_ ?_
          · refine isMultiHomog_iff.mpr (isWH_sub ((isMultiHomog_iff.mp hG).mul (isWH_X_pow c _)) ?_)
            rw [add_comm n']
            exact (isMultiHomog_iff.mp hh).mul (isWH_X_pow c _)
          · rw [hφform G n' hG, hφform h _ hh] at e1
            rw [map_sub, map_mul, map_mul, map_pow, map_pow, aeval_X, sub_eq_zero]
            field_simp at e1
            linear_combination e1
        have h4 : h * X ⟨(), c⟩ ^ n' ∈ W := by
          have h5 := sub_mem (Ideal.mul_mem_right (X ⟨(), c⟩ ^ d ()) W hGW) (hPW hmem)
          simpa using h5
        rcases hWp.mem_or_mem h4 with h3 | h3
        · exact hhW h3
        · exact hXc (hWp.mem_of_pow_mem _ h3)
      exact (mul_eq_zero.mp h1).resolve_right h2

  let eq : (curveRing y ⧸ curvePtIdeal y W) ≃+* (MRing (fun _ : Unit => T) ⧸ J) :=
    (Ideal.quotEquivOfEq hkerΘ.symm).trans (RingHom.quotientKerEquivOfSurjective hsurj)
  rw [Nat.card_congr eq.toEquiv, hcard, hgeo]
  push_cast
  rw [Real.log_pow]
end VertPointResidue
end GroundTheory.Heights₂.Heights
