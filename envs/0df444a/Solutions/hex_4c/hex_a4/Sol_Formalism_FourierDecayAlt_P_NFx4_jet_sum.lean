-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx4.jet_sum
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T05:44:58.589042+00:00
-- url     : https://prove2.me/submissions/b181589d-bfe5-4768-9de3-8afa490fcff3

import Definitions.hex_ad.hex_14.Def_Formalism_HermitianCurvature_ActualZetaSmooth
import Definitions.hex_5d.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAdjointnessFromHermitian
import Definitions.hex_49.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelLevelMultiplier
import Definitions.hex_d8.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormalFormOrderZeroOfParts
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.FourierDecayAlt.NF
open scoped ContDiff ComplexConjugate

namespace Aux
theorem cdZ {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (dZ f) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  show ContDiffOn ℝ ∞ (fun z => (1 / 2 : ℂ) * (fderiv ℝ f z 1 - Complex.I * fderiv ℝ f z Complex.I)) U
  exact contDiffOn_const.mul ((h1.clm_apply contDiffOn_const).sub (contDiffOn_const.mul (h1.clm_apply contDiffOn_const)))

theorem cdZb {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) : ContDiffOn ℝ ∞ (dZb f) U := by
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ f) U := hf.fderiv_of_isOpen hU (by simp)
  show ContDiffOn ℝ ∞ (fun z => (1 / 2 : ℂ) * (fderiv ℝ f z 1 + Complex.I * fderiv ℝ f z Complex.I)) U
  exact contDiffOn_const.mul ((h1.clm_apply contDiffOn_const).add (contDiffOn_const.mul (h1.clm_apply contDiffOn_const)))

theorem itZ {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) : ContDiffOn ℝ ∞ (dZ^[j] f) U := by
  induction j with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact cdZ hU ih

theorem itZb {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j : ℕ) : ContDiffOn ℝ ∞ (dZb^[j] f) U := by
  induction j with
  | zero => simpa using hf
  | succ n ih => rw [Function.iterate_succ_apply']; exact cdZb hU ih

theorem cwn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j l : ℕ) : ContDiffOn ℝ ∞ (wn j l f) U :=
  itZ hU (itZb hU hf l) j

theorem congrZ {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} (h : Set.EqOn f g U) : Set.EqOn (dZ f) (dZ g) U := by
  intro z hz
  have e : fderiv ℝ f z = fderiv ℝ g z := (h.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq
  unfold NF.dZ; rw [e]

theorem congrZb {U : Set ℂ} (hU : IsOpen U) {f g : ℂ → ℂ} (h : Set.EqOn f g U) : Set.EqOn (dZb f) (dZb g) U := by
  intro z hz
  have e : fderiv ℝ f z = fderiv ℝ g z := (h.eventuallyEq_of_mem (hU.mem_nhds hz)).fderiv_eq
  unfold NF.dZb; rw [e]

theorem comm {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ} (hg : ContDiffOn ℝ ∞ g U) : Set.EqOn (dZb (dZ g)) (dZ (dZb g)) U := by
  intro z hz
  have hat : ContDiffAt ℝ ∞ g z := hg.contDiffAt (hU.mem_nhds hz)
  have h1 : ContDiffOn ℝ ∞ (fderiv ℝ g) U := hg.fderiv_of_isOpen hU (by simp)
  have d1 : DifferentiableAt ℝ (fderiv ℝ g) z := (h1.contDiffAt (hU.mem_nhds hz)).differentiableAt (by simp)
  have dv : ∀ v : ℂ, DifferentiableAt ℝ (fun y => fderiv ℝ g y v) z := fun v => d1.clm_apply (differentiableAt_const _)
  have ap : ∀ v u : ℂ, fderiv ℝ (fun y => fderiv ℝ g y v) z u = fderiv ℝ (fderiv ℝ g) z u v := by
    intro v u
    rw [fderiv_clm_apply d1 (differentiableAt_const _)]
    simp
  have sym : fderiv ℝ (fderiv ℝ g) z Complex.I 1 = fderiv ℝ (fderiv ℝ g) z 1 Complex.I := by
    have h2 : IsSymmSndFDerivAt ℝ g z := hat.isSymmSndFDerivAt (by simp only [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
    exact h2 _ _
  have eZ : dZ g = fun y => (1 / 2 : ℂ) * (fderiv ℝ g y 1 - Complex.I * fderiv ℝ g y Complex.I) := rfl
  have eZb : dZb g = fun y => (1 / 2 : ℂ) * (fderiv ℝ g y 1 + Complex.I * fderiv ℝ g y Complex.I) := rfl
  have f1 : HasFDerivAt (dZ g) ((1 / 2 : ℂ) • (fderiv ℝ (fun y => fderiv ℝ g y 1) z
      - Complex.I • fderiv ℝ (fun y => fderiv ℝ g y Complex.I) z)) z := by
    rw [eZ]
    exact (((dv 1).hasFDerivAt).sub (((dv Complex.I).hasFDerivAt).const_mul Complex.I)).const_mul (1/2 : ℂ)
  have f2 : HasFDerivAt (dZb g) ((1 / 2 : ℂ) • (fderiv ℝ (fun y => fderiv ℝ g y 1) z
      + Complex.I • fderiv ℝ (fun y => fderiv ℝ g y Complex.I) z)) z := by
    rw [eZb]
    exact (((dv 1).hasFDerivAt).add (((dv Complex.I).hasFDerivAt).const_mul Complex.I)).const_mul (1/2 : ℂ)
  show (1 / 2 : ℂ) * (fderiv ℝ (dZ g) z 1 + Complex.I * fderiv ℝ (dZ g) z Complex.I)
      = (1 / 2 : ℂ) * (fderiv ℝ (dZb g) z 1 - Complex.I * fderiv ℝ (dZb g) z Complex.I)
  rw [f1.fderiv, f2.fderiv]
  simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply, smul_eq_mul, ap]
  rw [sym]
  ring

theorem zb_wn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (j l : ℕ) :
    Set.EqOn (dZb (wn j l f)) (wn j (l + 1) f) U := by
  induction j with
  | zero =>
    intro z _
    show dZb (dZb^[l] f) z = (dZb^[l+1] f) z
    rw [Function.iterate_succ_apply']
  | succ n ih =>
    have e1 : wn (n+1) l f = dZ (wn n l f) := by unfold NFx4.wn; rw [Function.iterate_succ_apply']
    have e2 : wn (n+1) (l+1) f = dZ (wn n (l+1) f) := by unfold NFx4.wn; rw [Function.iterate_succ_apply']
    rw [e1, e2]
    exact (comm hU (cwn hU hf n l)).trans (congrZ hU ih)

theorem wd_wn {U : Set ℂ} (hU : IsOpen U) {f : ℂ → ℂ} (hf : ContDiffOn ℝ ∞ f U) (w : List Bool) :
    Set.EqOn (wd w f) (wn (w.count false) (w.count true) f) U := by
  induction w with
  | nil => exact fun z _ => rfl
  | cons b w ih =>
    cases b
    · have e : wn (w.count false + 1) (w.count true) f = dZ (wn (w.count false) (w.count true) f) := by
        unfold NFx4.wn; rw [Function.iterate_succ_apply']
      rw [List.count_cons_self, List.count_cons_of_ne (by decide), e]
      exact congrZ hU ih
    · rw [List.count_cons_self, List.count_cons_of_ne (by decide)]
      exact (congrZb hU ih).trans (zb_wn hU hf _ _)

theorem hmono (ζ0 : ℂ) (j l : ℕ) (z v : ℂ) : fderiv ℝ (mono ζ0 j l) z v
    = (j : ℂ) * (z - ζ0) ^ (j - 1) * v * (star z - star ζ0) ^ l
      + (z - ζ0) ^ j * ((l : ℂ) * (star z - star ζ0) ^ (l - 1) * star v) := by
  have a : HasFDerivAt (fun w : ℂ => w - ζ0) (ContinuousLinearMap.id ℝ ℂ) z := (hasFDerivAt_id z).sub_const ζ0
  have b : HasFDerivAt (fun w : ℂ => star w - star ζ0) (Complex.conjCLE : ℂ →L[ℝ] ℂ) z :=
    (Complex.conjCLE.hasFDerivAt).sub_const _
  have h := (a.pow j).mul (b.pow l)
  have e : mono ζ0 j l = fun w => (w - ζ0) ^ j * (star w - star ζ0) ^ l := rfl
  rw [e]
  have h' : HasFDerivAt (fun w : ℂ => (w - ζ0) ^ j * (star w - star ζ0) ^ l) _ z := h
  rw [h'.fderiv]
  simp [nsmul_eq_mul]
  ring

theorem diffmono (ζ0 : ℂ) (j l : ℕ) (z : ℂ) : DifferentiableAt ℝ (mono ζ0 j l) z := by
  have a : DifferentiableAt ℝ (fun w : ℂ => w - ζ0) z := differentiableAt_id.sub_const ζ0
  have b : DifferentiableAt ℝ (fun w : ℂ => star w - star ζ0) z :=
    (Complex.conjCLE.differentiableAt).sub_const _
  exact (a.pow j).mul (b.pow l)

theorem dZ_cm (ζ0 c : ℂ) (j l : ℕ) : dZ (fun x => c * mono ζ0 j l x) = fun w => (c * (j : ℂ)) * mono ζ0 (j - 1) l w := by
  funext z
  unfold NF.dZ
  rw [show (fun x => c * mono ζ0 j l x) = fun x => c • mono ζ0 j l x from rfl,
    fderiv_fun_const_smul (diffmono ζ0 j l z)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hmono]
  unfold NFx4.mono
  simp only [star_one, Complex.star_def, Complex.conj_I]
  linear_combination (c / 2 * (-(j : ℂ) * (z - ζ0) ^ (j - 1) * (conj z - conj ζ0) ^ l
    + (l : ℂ) * (z - ζ0) ^ j * (conj z - conj ζ0) ^ (l - 1))) * Complex.I_sq

theorem dZb_cm (ζ0 c : ℂ) (j l : ℕ) : dZb (fun x => c * mono ζ0 j l x) = fun w => (c * (l : ℂ)) * mono ζ0 j (l - 1) w := by
  funext z
  unfold NF.dZb
  rw [show (fun x => c * mono ζ0 j l x) = fun x => c • mono ζ0 j l x from rfl,
    fderiv_fun_const_smul (diffmono ζ0 j l z)]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, hmono]
  unfold NFx4.mono
  simp only [star_one, Complex.star_def, Complex.conj_I]
  linear_combination (c / 2 * ((j : ℂ) * (z - ζ0) ^ (j - 1) * (conj z - conj ζ0) ^ l
    - (l : ℂ) * (z - ζ0) ^ j * (conj z - conj ζ0) ^ (l - 1))) * Complex.I_sq

theorem itZ_cm (ζ0 c : ℂ) (j l a : ℕ) : dZ^[a] (fun x => c * mono ζ0 j l x)
    = fun w => (c * (j.descFactorial a : ℂ)) * mono ζ0 (j - a) l w := by
  induction a with
  | zero => funext w; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, dZ_cm]
    funext w
    rw [Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

theorem itZb_cm (ζ0 c : ℂ) (j l b : ℕ) : dZb^[b] (fun x => c * mono ζ0 j l x)
    = fun w => (c * (l.descFactorial b : ℂ)) * mono ζ0 j (l - b) w := by
  induction b with
  | zero => funext w; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, dZb_cm]
    funext w
    rw [Nat.descFactorial_succ, Nat.sub_sub]
    push_cast
    ring

theorem wnm (ζ0 : ℂ) (j l a b : ℕ) :
    wn a b (mono ζ0 j l) ζ0 = if (a, b) = (j, l) then ((j.factorial * l.factorial : ℕ) : ℂ) else 0 := by
  have e : mono ζ0 j l = fun x => (1 : ℂ) * mono ζ0 j l x := by funext x; rw [one_mul]
  unfold NFx4.wn
  rw [e, itZb_cm, itZ_cm]
  simp only [one_mul, NFx4.mono, sub_self]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    simp [Nat.descFactorial_self, mul_comm]
  · rcases lt_trichotomy a j with h1 | h1 | h1
    · rw [zero_pow (by omega : j - a ≠ 0)]; ring
    · rcases lt_trichotomy b l with h2 | h2 | h2
      · rw [zero_pow (by omega : l - b ≠ 0)]; ring
      · exact absurd (by rw [h1, h2]) h
      · rw [Nat.descFactorial_of_lt h2]; simp
    · rw [Nat.descFactorial_of_lt h1]; simp
end Aux
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx4
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.NF
variable {U : Set ℂ}
variable {E : Type*} [AddCommGroup E] [Module ℂ E] {ζ0 : ℂ}
theorem _root_.solution {κ : Type*} (s : Finset κ) {Λ : κ → (ℂ → ℂ) → E} (h : ∀ j ∈ s, JetT U ζ0 (Λ j)) :
    JetT U ζ0 (fun f => ∑ j ∈ s, Λ j f)  := by
  have h' : ∀ j : s, JetT U ζ0 (Λ j.1) := fun j => h j.1 j.2
  choose ι hι w e he using h'
  letI : ∀ j, Fintype (ι j) := hι
  let σ := (Σ j : s, ι j)
  let q := (Fintype.equivFin σ).symm
  refine ⟨Fin (Fintype.card σ), inferInstance, fun i => w (q i).1 (q i).2,
    fun i => e (q i).1 (q i).2, fun f hf => ?_⟩
  rw [Equiv.sum_comp q (fun p : σ => NFx4.wd (w p.1 p.2) f ζ0 • e p.1 p.2)]
  show ∑ j ∈ s, Λ j f = _
  rw [← Finset.sum_coe_sort s (fun j => Λ j f)]
  try rw [Fintype.sum_sigma]
  exact Finset.sum_congr rfl (fun j _ => he j f hf)

