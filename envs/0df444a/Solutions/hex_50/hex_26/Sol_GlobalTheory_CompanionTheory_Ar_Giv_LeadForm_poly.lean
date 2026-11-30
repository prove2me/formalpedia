-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.LeadForm.poly
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:49:17.621165+00:00
-- url     : https://prove2.me/submissions/0553dc5a-5c32-4fca-aa70-2ae09dd738c1

import Mathlib
import Definitions.hex_73.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcLead
import Definitions.hex_69.hex_f1.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DenominatorOfSpan
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsExtraLast
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalLeadingForm
import Theorems.hex_48.hex_b5.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_ev_map
import Theorems.hex_94.hex_38.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_ev_scale
import Theorems.hex_f7.hex_72.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_stackedFormEval_eq_ev
import Theorems.hex_78.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_linPointMap_eq_ev
import Theorems.hex_92.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_Giv_LeadForm_subst_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial NumberField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (i : ℕ) (F F' : HermLattice K i) (T : Type) [Fintype T]
    [DecidableEq T] (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    (k : Type) [Field k] (α : T → k) (M : T → Fin i → k) (ρ : 𝓞 K →+* k)
    (ι : Type) [Fintype ι] [DecidableEq ι] (e : ι → Fin i → K) (j₀ : ι) (π S : 𝓞 K)
    (C D : T → ι → 𝓞 K) (lam : k) (N : ι → Fin i → k),
    LinearIndependent K e → π ≠ 0 → ρ π = 0 → ρ S ≠ 0 →
    (∀ t, algebraMap (𝓞 K) K S • (b' t : Fin i → K) = ∑ j, algebraMap (𝓞 K) K (C t j) • e j) →
    (∀ t, algebraMap (𝓞 K) K S • (b t : Fin i → K) =
      ∑ j, algebraMap (𝓞 K) K (D t j) • (if j = j₀ then algebraMap (𝓞 K) K π • e j else e j)) →
    (∀ t, ρ S * α t = ρ (C t j₀) * lam) →
    (∀ t, ρ S • M t = ∑ j, ρ (D t j) • N j) →
    ∀ (d n : ℕ) (f : MRing (stackedBlocks T)), IsMultiHomog f (bidegree d n) →
      stackedFormEval b b' f = 0 → linPointMap α M f = 0 := by
  intro K _ _ i F F' T _ _ b b' k _ α M ρ ι _ _ e j₀ π S Cc D lam N he hπ hρπ hS hC hD hα hM d n f hf h0
  classical
  set am := algebraMap (𝓞 K) K with ham
  have hinj : LinearMap.ker (Fintype.linearCombination K e) = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun y hy => ?_
    have := Fintype.linearIndependent_iff.1 he y (by simpa [Fintype.linearCombination_apply] using hy)
    exact funext this
  obtain ⟨c, hc⟩ := (Fintype.linearCombination K e).exists_leftInverse_of_injective hinj
  have hcy : ∀ y : ι → K, c (∑ l, y l • e l) = y := by
    intro y
    have := LinearMap.congr_fun hc y
    simpa [Fintype.linearCombination_apply] using this
  let W : ι → MvPolynomial ι K := fun j => if j = j₀ then X j else C (am π) * X j
  let h1 : MvPolynomial (Fin i) K →+* MvPolynomial ι K :=
    (aeval (fun l : Fin i => ∑ j, C (c (Pi.single l 1) j) * W j) :
      MvPolynomial (Fin i) K →ₐ[K] MvPolynomial ι K).toRingHom
  let h2 : MvPolynomial ι (𝓞 K) →+* MvPolynomial ι K := map am
  let h3 : MvPolynomial ι (𝓞 K) →+* MvPolynomial ι k := map ρ
  let P : T → MvPolynomial ι (𝓞 K) := fun t => ∑ j, C (Cc t j) * (if j = j₀ then X j else C π * X j)
  let Q : T → MvPolynomial ι (𝓞 K) := fun t => ∑ j, C (D t j) * X j
  have hform : ∀ v : Fin i → K, h1 (∑ l, C (v l) * X l) = ∑ j, C (c v j) * W j := fun v => subst_form c W v
  have hscale : ∀ (s : K) (v : Fin i → K), (C s * ∑ l, C (v l) * X l : MvPolynomial (Fin i) K) =
      ∑ l, C ((s • v) l) * X l := by
    intro s v
    simp [Finset.mul_sum, mul_assoc]
  have hx : ∀ t, h1 (C (am S) * ∑ l, C ((b' t : Fin i → K) l) * X l) = 1 * h2 (P t) := by
    intro t
    rw [hscale, hform, hC t, hcy (fun l => am (Cc t l)), one_mul]
    simp only [h2, P, map_sum, map_mul, map_C]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = j₀ <;> simp [W, hj]
  have hy : ∀ t, h1 (C (am S) * ∑ l, C ((b t : Fin i → K) l) * X l) = C (am π) * h2 (Q t) := by
    intro t
    have hv : ∑ l, am (D t l) • (if l = j₀ then am π • e l else e l) =
        ∑ l, (am (D t l) * (if l = j₀ then am π else 1)) • e l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases h : l = j₀ <;> simp [h, smul_smul]
    rw [hscale, hform, hD t, hv, hcy (fun l => am (D t l) * (if l = j₀ then am π else 1))]
    simp only [h2, Q, map_sum, map_mul, map_C, Finset.mul_sum, map_X]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hj : j = j₀
    · simp only [W, hj, if_true, map_mul]; ring
    · simp only [W, hj, if_false, map_mul, map_one]; ring
  have hamπ : (C (am π) : MvPolynomial ι K) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact fun h => hπ ((map_eq_zero_iff am RingOfIntegers.coe_injective).1 h)
  have h2inj : Function.Injective h2 := map_injective _ RingOfIntegers.coe_injective
  rw [stackedFormEval_eq_ev] at h0
  have e1 := ev_scale (C (am S)) (C (am S)) (fun t => ∑ l, C ((b' t : Fin i → K) l) * X l)
    (fun t => ∑ l, C ((b t : Fin i → K) l) * X l) d n f hf
  rw [h0, mul_zero] at e1
  have e2 := congrArg h1 e1
  rw [ev_map, map_zero] at e2
  simp only [hx, hy] at e2
  rw [ev_scale 1 (C (am π)) (fun t => h2 (P t)) (fun t => h2 (Q t)) d n f hf, one_pow, one_mul] at e2
  have e3 : ev (fun t => h2 (P t)) (fun t => h2 (Q t)) f = 0 :=
    (mul_eq_zero.1 e2).resolve_left (pow_ne_zero _ hamπ)
  rw [← ev_map] at e3
  have e4 : ev P Q f = 0 := h2inj (by rw [e3, map_zero])
  have e5 := congrArg h3 e4
  rw [ev_map, map_zero] at e5
  have hP3 : ∀ t, h3 (P t) = X j₀ * C (ρ (Cc t j₀)) := by
    intro t
    simp only [h3, P, map_sum, map_mul, map_C]
    rw [Finset.sum_eq_single j₀]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj, hρπ]
    · simp
  simp only [hP3] at e5
  have e5' : ev (fun t => X j₀ * (C (ρ (Cc t j₀)) : MvPolynomial ι k)) (fun t => 1 * h3 (Q t)) f = 0 := by
    simpa only [one_mul] using e5
  replace e5 := e5'
  rw [ev_scale (X j₀) 1 (fun t => C (ρ (Cc t j₀))) (fun t => h3 (Q t)) d n f hf, one_pow, mul_one] at e5
  have e6 : ev (fun t => (C (ρ (Cc t j₀)) : MvPolynomial ι k)) (fun t => h3 (Q t)) f = 0 :=
    (mul_eq_zero.1 e5).resolve_left (pow_ne_zero _ (X_ne_zero _))
  let h4 : MvPolynomial ι k →+* MvPolynomial (Option (Fin i)) k :=
    eval₂Hom C (fun j => ∑ l, C (N j l) * X (some l))
  have e7 := congrArg h4 e6
  rw [ev_map, map_zero] at e7
  have hC4 : ∀ t, h4 (C (ρ (Cc t j₀))) = C (ρ (Cc t j₀)) := fun t => by simp [h4]
  have hyq : ∀ t, h4 (h3 (Q t)) = C (ρ S) * ∑ l, C (M t l) * X (some l) := by
    intro t
    have hMl : ∀ l, ρ S * M t l = ∑ j, ρ (D t j) * N j l := by
      intro l
      have := congrFun (hM t) l
      simpa [Finset.sum_apply] using this
    simp only [h3, h4, Q, map_sum, map_mul, map_C, map_X, coe_eval₂Hom, eval₂_mul, eval₂_C, eval₂_X, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← mul_assoc, ← C_mul, hMl, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [C_mul, mul_assoc]
  simp only [hC4, hyq] at e7
  have e8 := ev_scale (C lam * X none) 1 (fun t => (C (ρ (Cc t j₀)) : MvPolynomial (Option (Fin i)) k))
    (fun t => C (ρ S) * ∑ l, C (M t l) * X (some l)) d n f hf
  rw [e7, mul_zero] at e8
  have hxq : ∀ t, (C lam * X none : MvPolynomial (Option (Fin i)) k) * C (ρ (Cc t j₀)) =
      C (ρ S) * (C (α t) * X none) := by
    intro t
    rw [← mul_assoc, ← C_mul, hα t, C_mul]
    ring
  simp only [hxq, one_mul] at e8
  rw [ev_scale (C (ρ S)) (C (ρ S)) (fun t => C (α t) * X none) (fun t => ∑ l, C (M t l) * X (some l)) d n f hf] at e8
  rw [linPointMap_eq_ev]
  have hS' : (C (ρ S) : MvPolynomial (Option (Fin i)) k) ≠ 0 := by rwa [Ne, C_eq_zero]
  exact (mul_eq_zero.1 e8).resolve_left (mul_ne_zero (pow_ne_zero _ hS') (pow_ne_zero _ hS'))
end GlobalTheory.CompanionTheory.Ar.Giv.LeadForm
