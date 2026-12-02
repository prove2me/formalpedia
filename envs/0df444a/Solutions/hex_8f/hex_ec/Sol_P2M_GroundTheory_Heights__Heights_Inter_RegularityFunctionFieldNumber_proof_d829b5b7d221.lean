-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_RegularityFunctionFieldNumber_proof_d829b5b7d221
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T16:57:31.309322+00:00
-- url     : https://prove2.me/submissions/e6732694-6188-4d6f-8f59-5877c57f03da

import Mathlib
import Definitions.hex_58.hex_4c.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ImportsTerFurther
import Definitions.hex_34.hex_7d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PLocRingFrac
import Definitions.hex_d2.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotMemOfNonZeroDivisor
import Definitions.hex_c1.hex_d7.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PHorizNotMem
import Definitions.hex_a2.hex_b5.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_NotIsUnitOfNumMem
import Definitions.hex_06.hex_e6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_FunFieldLeLocRing
import Theorems.hex_fc.hex_89.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityFunctionFieldNumber_card_add_two_le_eead7a7c8154
import Theorems.hex_06.hex_dd.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityFunctionFieldNumber_funField_le_locRing_05b42bbb4ae4
import Theorems.hex_24.hex_3c.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_IsFamily_equiv_ab88e3b42d04
import Theorems.hex_ff.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_rhsR_equiv_ab54d4a8ce7e
import Theorems.hex_f2.hex_0f.Thm_P2M_GroundTheory_Heights__Heights_Inter_HorizNotMem_proof_150eb7ad4a84
import Theorems.hex_b4.hex_a9.Thm_P2M_GroundTheory_Heights__Heights_Inter_LocRingFrac_proof_cba16ef3484e
import Theorems.hex_77.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_Inter_R1_proof_5e729333b915
import Theorems.hex_bc.hex_7c.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityAdditive_proof_017e746c1ac6
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_Heights__Heights_Inter_RegularityIndependence_proof_efef31d39b61
import Theorems.hex_e0.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Inter_SpecIntHeightFormula_proof_48f03df5f831
import Theorems.hex_22.hex_6c.Thm_P2M_GroundTheory_Heights__Heights_Inter_exists_funField_mul_eq_b362b07af96f
import Theorems.hex_75.hex_40.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_chartHom_coe_900b030d0f63
import Theorems.hex_e1.hex_aa.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_chartHom_mul_d94a61c7c2a6
import Theorems.hex_cc.hex_a3.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_isMultiHomog_X_single_a0b16b086578
import Theorems.hex_db.hex_cb.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_proof_a99c5ef0113c
import Theorems.hex_d8.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_toFrac_eq_zero_5eaebcef54dc
import Theorems.hex_55.hex_38.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityEmbedding_holds_toFrac_prod_ne_zero_82f3e7b02aa9
import Theorems.hex_d9.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_Inter_regularityLocalResidue_holds_proof_05d5e0e5668e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open regularityEmbedding_holds
namespace GroundTheory.Heights₂.Heights.Inter
namespace RegularityFunctionFieldNumber
theorem _root_.solution : RegularityFunctionFieldNumber.Statement := by
  intro K _ ι _ P hP
  classical
  obtain ⟨-, ⟨hPp, hPh, hPr⟩, hhor, hdim⟩ := hP
  have := hPp
  have hfrac : ∀ x ∈ funField P, ∃ (u v : MRing ι) (a : K → ℕ), IsMultiHomog u a ∧ IsMultiHomog v a ∧ v ∉ P ∧
      x * toFrac P v = toFrac P u := fun x hx =>
    LocRingFrac.proof K ι P P hPp hPp le_rfl x (RegularityFunctionFieldNumber.funField_le_locRing P hx)
  have hv0 : ∀ v : MRing ι, v ∉ P → toFrac P v ≠ 0 := fun v hv h => hv (toFrac_eq_zero.mp h)

  have hF : IsField (funField P) := by
    refine ⟨⟨0, 1, fun h => zero_ne_one (congrArg Subtype.val h)⟩, mul_comm, fun {x} hx => ?_⟩
    obtain ⟨u, v, a, hu, hv, hvP, hx'⟩ := hfrac x x.2
    have huP : u ∉ P := fun h => by
      rw [toFrac_eq_zero.mpr h] at hx'
      exact hx (Subtype.ext ((mul_eq_zero.mp hx').resolve_right (hv0 v hvP)))
    obtain ⟨y, hy⟩ := exists_funField_mul_eq hv hu huP
    have hy' : (y : FractionRing (MRing ι ⧸ P)) * toFrac P u = toFrac P v := hy
    refine ⟨y, Subtype.ext ?_⟩
    have e : ((x : FractionRing (MRing ι ⧸ P)) * y) * toFrac P u = 1 * toFrac P u := by
      rw [mul_assoc, hy', one_mul]
      exact hx'
    exact mul_right_cancel₀ (hv0 u huP) e
  refine ⟨hF, ?_⟩

  have hY : ∀ n : ℕ, (n : FractionRing (MRing ι ⧸ P)) = 0 → n = 0 := by
    intro n hn
    have h1 : toFrac P (n : MRing ι) = 0 := by rw [map_natCast]; exact hn
    have h3 : ((n : ℤ)) ∈ P.comap (MvPolynomial.C : ℤ →+* MRing ι) := by
      rw [Ideal.mem_comap, map_natCast]
      exact toFrac_eq_zero.mp h1
    rw [show P.comap (MvPolynomial.C : ℤ →+* MRing ι) = ⊥ from hhor, Ideal.mem_bot] at h3
    exact_mod_cast h3
  have : CharZero (FractionRing (MRing ι ⧸ P)) := charZero_of_inj_zero hY

  choose j hj using hPr
  have hr : ∀ p : Σ k, ι k, ∃ x : funField P,
      (x : FractionRing (MRing ι ⧸ P)) * toFrac P (X ⟨p.1, j p.1⟩) = toFrac P (X p) := fun p =>
    exists_funField_mul_eq (isMultiHomog_X_single p.1 p.2) (isMultiHomog_X_single p.1 (j p.1)) (hj p.1)
  choose r hr using hr
  let ρ : (Σ k, ι k) → FractionRing (MRing ι ⧸ P) := fun p => r p
  let φ : MRing ι →+* FractionRing (MRing ι ⧸ P) := eval₂Hom (Int.castRingHom _) ρ
  have hφ : ∀ (g : MRing ι) (a : K → ℕ), IsMultiHomog g a →
      φ g * toFrac P (∏ k, (X ⟨k, j k⟩ : MRing ι) ^ a k) = toFrac P g := fun g a hg => by
    rw [← chartHom_mul j r hr hg, chartHom_coe]
  have hφr : ∀ (g v : MRing ι) (a : K → ℕ), IsMultiHomog g a → IsMultiHomog v a →
      ∀ x : FractionRing (MRing ι ⧸ P), x * toFrac P v = toFrac P g → φ g = x * φ v := by
    intro g v a hg hv x hx
    apply mul_right_cancel₀ (toFrac_prod_ne_zero j hj a)
    rw [hφ g a hg, mul_assoc, hφ v a hv, hx]

  let D : Subalgebra ℚ (FractionRing (MRing ι ⧸ P)) := Algebra.adjoin ℚ (Set.range ρ)
  have hφD : ∀ g, φ g ∈ D := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C n =>
      rw [eval₂Hom_C, eq_intCast]
      exact intCast_mem D n
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | mul_X f p hf =>
      rw [map_mul]
      refine mul_mem hf ?_
      rw [eval₂Hom_X']
      exact Algebra.subset_adjoin ⟨p, rfl⟩
  have hDF : ∀ x ∈ D, x ∈ funField P := by
    intro x hx
    have hx' : x ∈ D.toSubring := hx
    rw [Algebra.adjoin_eq_ring_closure] at hx'
    refine (Subring.closure_le.mpr (Set.union_subset ?_ ?_)) hx'
    · rintro _ ⟨q, rfl⟩
      have hden : ((q.den : funField P)) ≠ 0 := fun h => by
        have := congrArg Subtype.val h
        simp only [Subring.coe_natCast, ZeroMemClass.coe_zero, Nat.cast_eq_zero] at this
        exact q.den_ne_zero this
      obtain ⟨w, hw⟩ := hF.mul_inv_cancel hden
      have hw' : ((q.den : FractionRing (MRing ι ⧸ P))) * w = 1 := by
        have := congrArg Subtype.val hw
        simpa using this
      rw [eq_ratCast, Rat.cast_def, div_eq_mul_inv, ← eq_inv_of_mul_eq_one_right hw']
      exact mul_mem (intCast_mem _ _) w.2
    · rintro _ ⟨p, rfl⟩
      exact (r p).2

  have hunit : ∀ d ∈ D, d ≠ 0 → d⁻¹ ∈ D := by
    intro d hdD hd0
    by_contra hinv
    let d' : D := ⟨d, hdD⟩
    have hnu : ¬ IsUnit d' := by
      intro hu
      obtain ⟨w, hw⟩ := isUnit_iff_exists_inv.mp hu
      apply hinv
      have e : d * (w : FractionRing (MRing ι ⧸ P)) = 1 := congrArg Subtype.val hw
      rw [← eq_inv_of_mul_eq_one_right e]
      exact w.2
    obtain ⟨m, hm, hdm⟩ := Ideal.exists_le_maximal (Ideal.span {d'})
      (by rwa [Ne, Ideal.span_singleton_eq_top])
    let _ : Field (D ⧸ m) := Ideal.Quotient.field m
    have hcz : CharZero (D ⧸ m) := charZero_of_inj_zero fun n hn => by
      by_contra hn0
      have hu : IsUnit (n : D) := isUnit_iff_exists_inv.mpr ⟨algebraMap ℚ D (n : ℚ)⁻¹, by
        rw [← map_natCast (algebraMap ℚ D) n, ← map_mul, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn0), map_one]⟩
      have hmem : (n : D) ∈ m := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast]
        exact hn
      exact hm.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hu)
    let ψ : MRing ι →+* D ⧸ m := (Ideal.Quotient.mk m).comp (φ.codRestrict D hφD)
    have hψ : ∀ g, ψ g = Ideal.Quotient.mk m ⟨φ g, hφD g⟩ := fun g => rfl
    obtain ⟨u, v, a, hu, hv, hvP, hdu⟩ := hfrac d (hDF d hdD)
    have huP : u ∉ P := fun h => by
      rw [toFrac_eq_zero.mpr h] at hdu
      exact hd0 ((mul_eq_zero.mp hdu).resolve_right (hv0 v hvP))
    have key := RegularityFunctionFieldNumber.card_add_two_le (E := D ⧸ m) ψ j (fun k => ?_) hPh (fun g b hg hgP => ?_)
      hu huP ?_
    · rw [hdim] at key
      have h' : Fintype.card K + 2 ≤ 1 + Fintype.card K := by exact_mod_cast key
      omega
    · have e1 : φ (X ⟨k, j k⟩) = 1 := by
        rw [eval₂Hom_X']
        exact mul_right_cancel₀ (hv0 _ (hj k)) ((hr ⟨k, j k⟩).trans (one_mul _).symm)
      rw [hψ]
      have e2 : (⟨φ (X ⟨k, j k⟩), hφD _⟩ : D) = 1 := Subtype.ext e1
      rw [e2, map_one]
    · have e1 : φ g = 0 := by
        have := hφ g b hg
        rw [toFrac_eq_zero.mpr hgP] at this
        exact (mul_eq_zero.mp this).resolve_right (toFrac_prod_ne_zero j hj b)
      rw [hψ]
      have e2 : (⟨φ g, hφD _⟩ : D) = 0 := Subtype.ext e1
      rw [e2, map_zero]
    · rw [hψ, Ideal.Quotient.eq_zero_iff_mem]
      have e : (⟨φ u, hφD u⟩ : D) = d' * ⟨φ v, hφD v⟩ := Subtype.ext (hφr u v a hu hv d hdu)
      rw [e]
      exact Ideal.mul_mem_right _ _ (hdm (Ideal.subset_span rfl))

  have hFD : ∀ x ∈ funField P, x ∈ D := by
    intro x hx
    obtain ⟨u, v, a, hu, hv, hvP, hx'⟩ := hfrac x hx
    have hφv : φ v ≠ 0 := fun h => hv0 v hvP (by
      have := hφ v a hv
      rw [h, zero_mul] at this
      exact this.symm)
    have e : x = φ u * (φ v)⁻¹ := by
      rw [hφr u v a hu hv x hx', mul_assoc, mul_inv_cancel₀ hφv, mul_one]
    rw [e]
    exact mul_mem (hφD u) (hunit _ (hφD v) hφv)

  have hDft : Algebra.FiniteType ℚ D := (Subalgebra.fg_iff_finiteType D).mp
    ⟨Finset.univ.image ρ, by rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]⟩

  let _ : Field (funField P) := hF.toField
  have : CharZero (funField P) := charZero_of_inj_zero fun n hn => hY n (by
    have := congrArg Subtype.val hn
    simpa using this)
  let e : funField P ≃+* D :=
    { toFun := fun x => ⟨x, hFD x x.2⟩
      invFun := fun y => ⟨y, hDF y y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }

  have : Algebra.FiniteType ℚ (funField P) := hDft.equiv e.symm.toRatAlgEquiv
  have : Module.Finite ℚ (funField P) := finite_of_finite_type_of_isJacobsonRing ℚ (funField P)
  exact ⟨⟩
end RegularityFunctionFieldNumber
end GroundTheory.Heights₂.Heights.Inter
