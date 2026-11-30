-- Prove2me | solution 1 for GlobalTheory.KZ.GaussDom.exists_dom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T12:20:18.099852+00:00
-- url     : https://prove2.me/submissions/c35d507a-ae15-4440-861d-2752004c33ba

import Mathlib
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_e6.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_NormOrderPfA
import Definitions.hex_30.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsValuationSubringGaussModularFunction
import Theorems.hex_0f.hex_ef.Thm_GlobalTheory_KZ_GaussDom_redA_coeff
import Theorems.hex_59.hex_0f.Thm_GlobalTheory_KZ_GaussDom_redA_eq_zero
import Theorems.hex_59.hex_58.Thm_GlobalTheory_KZ_GaussDom_orderTop_aeval
import Theorems.hex_2b.hex_42.Thm_GlobalTheory_KZ_GaussDom_zero_mem_nonunits
import Theorems.hex_c4.hex_6b.Thm_GlobalTheory_KZ_GaussDom_redA_const
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
import Theorems.hex_30.hex_e3.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_NOrd_exists_val_of_prime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
noncomputable section
open scoped MatrixGroups TensorProduct
open Matrix GlobalTheory.KZ
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.GaussDom
variable {Ω : Type} [Field Ω] (V : ValuationSubring Ω) {K : Type} [Field K] [Algebra Ω K]
  (e : K →ₐ[Ω] HahnSeries ℚ Ω)
namespace GlobalTheory.KZ.GaussDom
theorem _root_.solution (j : K) (hj1 : (e j).coeff (-1) = 1) (hj2 : ∀ r : ℚ, r < -1 → (e j).coeff r = 0)
    (hj3 : ∀ r, (e j).coeff r ∈ V) :
    ∃ W : ValuationSubring K, (∀ a : Ω, algebraMap Ω K a ∈ W ↔ a ∈ V) ∧
      (∀ P : Polynomial Ω, (∀ i, P.coeff i ∈ V) → (∃ i, P.coeff i ≠ 0 ∧ P.coeff i ∈ V ∧ (P.coeff i)⁻¹ ∈ V) →
        W.valuation (Polynomial.aeval j P) = 1) ∧
      ∀ f : K, (∀ r, (e f).coeff r ∈ V) → (∀ r, r ≠ 0 → (e f).coeff r ∈ V.nonunits) →
        W.valuation (f - algebraMap Ω K ((e f).coeff 0)) < 1 := by
  classical
  haveI : (RingHom.ker (redA V e)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨W, hA, hinv, hlt⟩ :=
    ReciprocityTheory.ChartRestriction.G.AR.Up.NOrd.exists_val_of_prime (intA V e) (RingHom.ker (redA V e))
  have hker : ∀ x : intA V e, x ∈ RingHom.ker (redA V e) ↔ ∀ r, (e x).coeff r ∈ V.nonunits :=
    fun x => (RingHom.mem_ker).trans (redA_eq_zero V e x)
  have hone : ∀ x : intA V e, x ∉ RingHom.ker (redA V e) → W.valuation (x : K) = 1 := by
    intro x hx
    have hx0 : (x : K) ≠ 0 := by
      intro h0
      apply hx
      have : x = 0 := Subtype.ext h0
      rw [this]
      exact Ideal.zero_mem _
    have h1 := (W.valuation_le_one_iff _).2 (hA x)
    have h2 := (W.valuation_le_one_iff _).2 (hinv x hx)
    rw [map_inv₀] at h2
    have hv0 : W.valuation (x : K) ≠ 0 := by simpa using hx0
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 hv0)).1 h2)
  refine ⟨W, ?_, ?_, ?_⟩
  · intro a
    constructor
    · intro ha
      by_contra hnot
      have ha0 : a ≠ 0 := fun h => hnot (h ▸ V.zero_mem)
      have hinvV : a⁻¹ ∈ V := (V.mem_or_inv_mem a).resolve_left hnot
      have hnu : a⁻¹ ∈ V.nonunits := by
        rw [ValuationSubring.mem_nonunits_iff]
        refine lt_of_le_of_ne ((V.valuation_le_one_iff _).2 hinvV) ?_
        intro h1
        apply hnot
        rw [map_inv₀, inv_eq_one] at h1
        exact (V.valuation_le_one_iff a).1 (le_of_eq h1)
      have hm : algebraMap Ω K a⁻¹ ∈ intA V e := const_mem V e _ hinvV
      have hk : (⟨_, hm⟩ : intA V e) ∈ RingHom.ker (redA V e) := by
        rw [hker]
        intro r
        show (e (algebraMap Ω K a⁻¹)).coeff r ∈ V.nonunits
        rw [coeff_const]
        split_ifs
        · exact hnu
        · exact zero_mem_nonunits V
      have h3 : W.valuation (algebraMap Ω K a⁻¹) < 1 := hlt _ hk
      have h4 := (W.valuation_le_one_iff _).2 ha
      have h5 : W.valuation (algebraMap Ω K a) * W.valuation (algebraMap Ω K a⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha0, map_one, map_one]
      have h6 : W.valuation (algebraMap Ω K a) * W.valuation (algebraMap Ω K a⁻¹) ≤
          1 * W.valuation (algebraMap Ω K a⁻¹) := by gcongr
      rw [h5, one_mul] at h6
      exact absurd (lt_of_le_of_lt h6 h3) (lt_irrefl 1)
    · intro ha
      exact hA ⟨_, const_mem V e a ha⟩
  · rintro P hP ⟨i0, hne, hi0, hi0'⟩
    have hjA : j ∈ intA V e := (mem_intA V e j).2 hj3
    obtain ⟨P', hP'⟩ : ∃ P' : Polynomial V, P'.map V.subtype = P :=
      (Polynomial.lifts_iff_coeff_lifts P).2 (fun n => ⟨⟨_, hP n⟩, rfl⟩)
    let ι : V →+* intA V e :=
      ((algebraMap Ω K).comp V.subtype).codRestrict (intA V e) (fun v => const_mem V e v v.2)
    have hx : Polynomial.aeval j P = (intA V e).subtype (P'.eval₂ ι ⟨j, hjA⟩) := by
      rw [Polynomial.hom_eval₂, ← hP', Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    rw [hx]
    apply hone
    intro hk
    rw [RingHom.mem_ker, Polynomial.hom_eval₂] at hk
    have hc : (redA V e).comp ι =
        (algebraMap (IsLocalRing.ResidueField V) (HahnSeries ℚ (IsLocalRing.ResidueField V))).comp
          (IsLocalRing.residue V) := by
      apply RingHom.ext
      intro v
      exact redA_const V e v
    rw [hc, ← Polynomial.eval₂_map, ← Polynomial.aeval_def] at hk
    set J := redA V e ⟨j, hjA⟩ with hJdef
    have hJ : J.orderTop = ((-1 : ℚ) : WithTop ℚ) := by
      apply HahnSeries.orderTop_eq_of_le
      · rw [HahnSeries.mem_support, hJdef, redA_coeff]
        have h1 : (⟨(e j).coeff (-1), (mem_intA V e j).1 hjA (-1)⟩ : V) = 1 := Subtype.ext hj1
        rw [h1, map_one]
        exact one_ne_zero
      · intro g hg
        rw [HahnSeries.mem_support, hJdef, redA_coeff] at hg
        by_contra hlt'
        apply hg
        have h0 : (⟨(e j).coeff g, (mem_intA V e j).1 hjA g⟩ : V) = 0 :=
          Subtype.ext (hj2 g (lt_of_not_ge hlt'))
        rw [h0, map_zero]
    have hQ : P'.map (IsLocalRing.residue V) ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun Q => Q.coeff i0) h0
      simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hc0
      have hPi : ((P'.coeff i0 : V) : Ω) = P.coeff i0 := by
        rw [← hP', Polynomial.coeff_map]
        rfl
      have hu : IsUnit (P'.coeff i0) := by
        refine isUnit_iff_exists_inv.2 ⟨⟨(P.coeff i0)⁻¹, hi0'⟩, Subtype.ext ?_⟩
        show ((P'.coeff i0 : V) : Ω) * (P.coeff i0)⁻¹ = 1
        rw [hPi, mul_inv_cancel₀ hne]
      rw [IsLocalRing.residue_eq_zero_iff, IsLocalRing.mem_maximalIdeal] at hc0
      exact hc0 hu
    have hot := orderTop_aeval J hJ _ _ hQ rfl
    rw [hk, HahnSeries.orderTop_zero] at hot
    exact WithTop.top_ne_coe hot
  · intro f hf hf0
    have hm : f - algebraMap Ω K ((e f).coeff 0) ∈ intA V e :=
      sub_mem ((mem_intA V e f).2 hf) (const_mem V e _ (hf 0))
    apply hlt ⟨_, hm⟩
    rw [hker]
    intro r
    show (e (f - algebraMap Ω K ((e f).coeff 0))).coeff r ∈ V.nonunits
    rw [map_sub, HahnSeries.coeff_sub, coeff_const]
    split_ifs with h
    · subst h
      rw [sub_self]
      exact zero_mem_nonunits V
    · rw [sub_zero]
      exact hf0 r h
end GlobalTheory.KZ.GaussDom
