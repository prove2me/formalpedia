-- Prove2me | solution 1 for FasterRandDD.theorem_S1
-- status  : ACCEPTED   (prove)
-- author  : @M3
-- created : 2026-12-14T04:25:08.532523+00:00
-- url     : https://prove2.me/submissions/2f840642-1128-47ae-927c-6a37abdfc4fa

import Mathlib
import Definitions.hex_a8.hex_de.Def_FasterRandDD_Evolution

open MeasureTheory
open FasterRandDD
open Set NormedSpace
open scoped NNReal
namespace RIAProof
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
local notation "A" => H →L[ℂ] H
variable {T : ℝ}
def Lip (T : ℝ) (f : ℝ → A) := ∃ k, LipschitzOnWith k f (Icc 0 T)

lemma Lip.prod {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x * g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  obtain ⟨b,hb⟩ := isCompact_Icc.exists_bound_of_continuousOn h.continuousOn
  obtain ⟨c,hc⟩ := isCompact_Icc.exists_bound_of_continuousOn j.continuousOn
  refine ⟨(b * l + k * c).toNNReal, lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [show f x * g x - f y * g y = f x * (g x - g y) + (f x - f y) * g y by noncomm_ring]
  refine (norm_add_le _ _).trans ?_
  refine le_trans (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hb x hx)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy) (norm_nonneg _) ((norm_nonneg _).trans (hb x hx))))
    ((norm_mul_le _ _).trans (mul_le_mul (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
      (hc y hy) (norm_nonneg _) (by positivity)))) ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))
  exact le_of_eq (by ring)

omit [CompleteSpace H] in
lemma prim {f : ℝ → A} (ht : 0 ≤ T) (hi : IntervalIntegrable f volume 0 T)
    (b : ℝ) (hb : ∀ x ∈ Icc 0 T, ‖f x‖ ≤ b) : Lip T (ria f) := by
  refine ⟨b.toNNReal,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [← uIcc_of_le ht] at hx hy hb
  have e := intervalIntegral.integral_add_adjacent_intervals
    (hi.mono_set (uIcc_subset_uIcc left_mem_uIcc hy))
    (hi.mono_set (uIcc_subset_uIcc hy hx))
  unfold ria
  rw [← e,add_sub_cancel_left,Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_of_norm_le_const
    (fun z hz => (hb z (uIcc_subset_uIcc hy hx (uIoc_subset_uIcc hz))).trans (Real.le_coe_toNNReal _))

omit [CompleteSpace H] in
lemma endpoint {f : ℝ → A} {C : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C) (hf : Lip T f)
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → ∃ d, HasDerivAt f d x ∧ ‖d‖ ≤ C) :
    ‖f T - f 0‖ ≤ C * T := by
  by_cases hz : ‖f T - f 0‖ = 0
  · rw [hz]; positivity
  obtain ⟨L,hL,e⟩ := exists_dual_vector ℝ _ hz
  obtain ⟨k,hk⟩ := hf
  rw [← uIcc_of_le ht] at hk hd
  have ac := (L.lipschitz.comp_lipschitzOnWith hk).absolutelyContinuousOnInterval
  have eq := ac.integral_deriv_eq_sub
  simp only [Function.comp_apply, ← map_sub,e, RCLike.ofReal_real_eq_id, id_eq] at eq
  have bound : ‖∫ x in (0:ℝ)..T, deriv (L ∘ f) x‖ ≤ C * |T-0| := by
    apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
    filter_upwards [hd] with x hx
    intro m
    obtain ⟨d,h,b⟩ := hx (uIoc_subset_uIcc m)
    rw [(L.hasFDerivAt.comp_hasDerivAt x h).deriv]
    simpa [hL] using (L.le_of_opNorm_le (le_of_eq hL) d).trans (by simpa using b : 1 * ‖d‖ ≤ C)
  simpa [eq,abs_of_nonneg ht] using bound

lemma isom {U : ℝ → A} {B : ℝ → A} (hU : Lip T U) (hu : U 0 = 1)
    (hs : ∀ x ∈ Icc 0 T, IsSelfAdjoint (B x))
    (hd : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • (B x * U x))) x) :
    ∀ t ∈ Icc 0 T, ‖U t‖ ≤ 1 := by
  intro t h
  have hstar : Lip T (fun x => star (U x)) := by
    obtain ⟨k,hk⟩ := hU
    refine ⟨k,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    rw [← star_sub,norm_star]
    exact lipschitzOnWith_iff_norm_sub_le.mp hk hx hy
  obtain ⟨k,hk⟩ := hstar.prod hU
  have ac := (hk.mono (show uIcc 0 t ⊆ Icc 0 T by
    rw [uIcc_of_le h.1]; exact Icc_subset_Icc le_rfl h.2)).absolutelyContinuousOnInterval
  have hz : ∀ᵐ x : ℝ, x ∈ uIcc 0 t → HasDerivAt (fun u => star (U u) * U u) 0 x := by
    filter_upwards [hd] with x hx
    rw [uIcc_of_le h.1]
    intro m
    have m' : x ∈ Icc 0 T := ⟨m.1,m.2.trans h.2⟩
    have d := hx m'
    have a := d.star.mul d
    simpa only [Pi.mul_def, star_neg, star_smul,star_mul,(hs x m').star_eq,
      Complex.star_def,Complex.conj_I,neg_smul,neg_neg,smul_mul_assoc,mul_neg,
      mul_smul_comm,mul_assoc,add_neg_cancel] using a
  obtain ⟨c,hc⟩ := ac.const_of_ae_hasDerivAt_zero hz
  have e := (hc t right_mem_uIcc).trans (hc 0 left_mem_uIcc).symm
  simp only [hu,star_one,one_mul] at e
  have b : ‖star (U t) * U t‖ ≤ 1 := e ▸ ContinuousLinearMap.norm_id_le
  rw [CStarRing.norm_star_mul_self] at b
  nlinarith

lemma backwards (P : A) (hp : IsSelfAdjoint P) (T : ℝ) :
    let W := fun x => freeEvol P (T-x)
    (∀ x : ℝ, ‖W x‖ ≤ 1) ∧ Lip T W ∧
    ∀ x : ℝ, HasDerivAt W (Complex.I • (W x * P)) x := by
  intro W
  have b (x : ℝ) : ‖W x‖ ≤ 1 := by
    have m : (-(Complex.I * ((T-x : ℝ) : ℂ))) ∈ skewAdjoint ℂ := by
      change star _ = -_
      simp [mul_comm]
    let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
    have e : star (W x) * W x = 1 := (exp_mem_unitary_of_mem_skewAdjoint
      (hp.smul_mem_skewAdjoint m)).1
    have h : ‖star (W x) * W x‖ ≤ 1 := by rw [e]; exact ContinuousLinearMap.norm_id_le
    rw [CStarRing.norm_star_mul_self] at h
    nlinarith
  have d (x : ℝ) : HasDerivAt W (Complex.I • (W x * P)) x := by
    have e : W = fun u => exp ((T-u) • ((-Complex.I) • P)) := by
      funext u
      simp only [W,freeEvol,← Complex.coe_smul,smul_smul,mul_neg,mul_comm]
    rw [e]
    simpa [Function.comp_def,neg_smul,mul_smul_comm] using
      (hasDerivAt_exp_smul_const ((-Complex.I) • P) (T-x)).scomp x
        ((hasDerivAt_id' x).const_sub T)
  refine ⟨b,⟨‖P‖₊,(convex_Icc (0:ℝ) T).lipschitzOnWith_of_nnnorm_hasDerivWithin_le
    (fun x _ => (d x).hasDerivWithinAt) ?_⟩,d⟩
  intro x _
  change ‖Complex.I • (W x * P)‖ ≤ ‖P‖
  simpa [norm_smul] using (norm_mul_le (W x) P).trans
    (mul_le_mul_of_nonneg_right (b x) (norm_nonneg P))

lemma combine {f g : ℝ → A} (hf : Lip T f) (hg : Lip T g) :
    Lip T (fun x => f x + Complex.I • g x) := by
  obtain ⟨k,h⟩ := hf
  obtain ⟨l,j⟩ := hg
  refine ⟨k+l,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
  intro x hx y hy
  rw [add_sub_add_comm,← smul_sub,NNReal.coe_add,add_mul]
  apply (norm_add_le _ _).trans
  rw [norm_smul,Complex.norm_I,one_mul]
  exact add_le_add (lipschitzOnWith_iff_norm_sub_le.mp h hx hy)
    (lipschitzOnWith_iff_norm_sub_le.mp j hx hy)

omit [CompleteSpace H] in
lemma cancel (w p v s u : A) :
    (Complex.I • (w * p)) * (u + Complex.I • (s * u)) +
    w * (-(Complex.I • ((p + v) * u)) +
      Complex.I • (v * u + s * (-(Complex.I • ((p + v) * u))))) =
    w * (s * ((p + v) * u) - p * (s * u)) := by
  simp only [mul_add,add_mul,mul_sub,neg_add_rev,mul_neg,smul_add,smul_neg,
    mul_smul_comm,smul_mul_assoc,smul_smul,Complex.I_mul_I,neg_smul,one_smul,mul_assoc]
  abel
end RIAProof
open RIAProof
theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (H0 : H →L[ℂ] H) (hH0 : IsSelfAdjoint H0)
    (V : ℝ → H →L[ℂ] H) (T J σ : ℝ) (hT : 0 ≤ T)
    (hVint : IntervalIntegrable V volume 0 T)
    (hVsa : ∀ t ∈ Set.Icc (0 : ℝ) T, IsSelfAdjoint (V t))
    (hJ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖V t‖ ≤ J)
    (hσ : ∀ t ∈ Set.Icc (0 : ℝ) T, ‖ria V t‖ ≤ σ)
    (hST : ria V T = 0)
    (U : ℝ → H →L[ℂ] H) (hU : IsEvolution H0 V T U) :
    ‖freeEvol H0 T - U T‖ ≤ T * (2 * ‖H0‖ + J) * σ := by
  let B := fun t => H0 + V t
  let G := fun t => B t * U t
  have u0 : U 0 = 1 := by simpa using hU.2 0 ⟨le_rfl,hT⟩
  have jc := (norm_nonneg _).trans (hJ 0 ⟨le_rfl,hT⟩)
  have sc := (norm_nonneg _).trans (hσ 0 ⟨le_rfl,hT⟩)
  have hb (t) (ht : t ∈ Icc 0 T) : ‖B t‖ ≤ ‖H0‖ + J :=
    (norm_add_le _ _).trans (add_le_add le_rfl (hJ t ht))
  have gi : IntervalIntegrable G volume 0 T := by
    have bi : IntervalIntegrable B volume 0 T := intervalIntegrable_const.add hVint
    exact bi.mul_continuousOn (by rw [uIcc_of_le hT]; exact hU.1)
  obtain ⟨M,hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.1
  have gl := prim hT gi ((‖H0‖+J)*M) (fun t ht =>
    (norm_mul_le _ _).trans (mul_le_mul (hb t ht) (hm t ht) (norm_nonneg _) (by positivity)))
  have ul : Lip T U := by
    obtain ⟨k,hk⟩ := gl
    refine ⟨k,lipschitzOnWith_iff_norm_sub_le.mpr ?_⟩
    intro x hx y hy
    rw [hU.2 x hx,hU.2 y hy,sub_sub_sub_cancel_left,← smul_sub,norm_smul,
      Complex.norm_I,one_mul,norm_sub_rev]
    exact lipschitzOnWith_iff_norm_sub_le.mp hk hx hy
  have ud : ∀ᵐ x : ℝ, x ∈ Icc 0 T → HasDerivAt U (-(Complex.I • G x)) x := by
    filter_upwards [gi.ae_hasDerivAt_integral,volume.ae_ne 0,volume.ae_ne T] with x hx a b
    intro m
    have h := hx (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
    apply ((h.const_smul Complex.I).const_sub 1).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds (lt_of_le_of_ne m.1 (Ne.symm a)) (lt_of_le_of_ne m.2 b)] with y hy
    exact hU.2 y hy
  have ub := isom (B := B) ul u0 (fun t ht => hH0.add (hVsa t ht)) ud
  obtain ⟨wb,wl,wd⟩ := backwards H0 hH0 T
  let W := fun x => freeEvol H0 (T-x)
  let S := ria V
  let F := fun x => W x * (U x + Complex.I • (S x * U x))
  have fl : Lip T F := wl.prod (combine ul ((prim hT hVint J hJ).prod ul))
  have bound : ‖F T - F 0‖ ≤ (2 * ‖H0‖ + J) * σ * T := by
    apply endpoint hT (by positivity) fl
    filter_upwards [ud,hVint.ae_hasDerivAt_integral] with x dx ds
    intro m
    have du := dx m
    have dv : HasDerivAt S (V x) x := ds (by rwa [uIcc_of_le hT]) 0 left_mem_uIcc
    refine ⟨W x * (S x * G x - H0 * (S x * U x)), ?_, ?_⟩
    · have d := (wd x).mul (du.add ((dv.mul du).const_smul Complex.I))
      change HasDerivAt F _ x
      rw [show W x * (S x * G x - H0 * (S x * U x)) = _ from
        (cancel (W x) H0 (V x) (S x) (U x)).symm]
      exact d
    · have bg : ‖G x‖ ≤ ‖H0‖ + J := by
        exact (norm_mul_le _ _).trans ((mul_le_mul (hb x m) (ub x m)
          (norm_nonneg _) (by positivity)).trans (le_of_eq (mul_one _)))
      have bs : ‖S x * U x‖ ≤ σ :=
        (norm_mul_le _ _).trans ((mul_le_mul (hσ x m) (ub x m)
          (norm_nonneg _) sc).trans (le_of_eq (mul_one _)))
      apply (norm_mul_le _ _).trans
      apply (mul_le_mul_of_nonneg_right (wb x) (norm_nonneg _)).trans
      rw [one_mul]
      apply (norm_sub_le _ _).trans
      apply (add_le_add ((norm_mul_le _ _).trans (mul_le_mul (hσ x m) bg (norm_nonneg _) sc))
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left bs (norm_nonneg _)))).trans
      exact le_of_eq (by ring)
  have z : S 0 = 0 := intervalIntegral.integral_same
  have e : freeEvol H0 0 = 1 := by simp [freeEvol]
  have f0 : F 0 = freeEvol H0 T := by simp [F,W,u0,z]
  have ft : F T = U T := by simp [F,W,e,show S T = 0 from hST]
  rw [ft,f0,norm_sub_rev] at bound
  exact bound.trans (le_of_eq (by ring))
