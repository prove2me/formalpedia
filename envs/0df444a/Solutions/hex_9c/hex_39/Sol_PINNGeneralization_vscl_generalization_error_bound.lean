-- Prove2me | solution 1 for PINNGeneralization.vscl_generalization_error_bound
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:43:07.895514+00:00
-- url     : https://prove2.me/submissions/ab2285c3-ed4c-443e-a503-3cb34278c21e

import Mathlib
import Definitions.hex_ea.hex_fb.Def_PINNGeneralization_Basic

open MeasureTheory

namespace PINNGeneralization

theorem _root_.solution {k : ℕ} (hk : 2 ≤ k) (T ν : ℝ) (hT : 0 < T) (hν : 0 < ν)
    (f : ℝ → ℝ) (hf : ContDiff ℝ k f) (ubar : ℝ → ℝ) (hubar : ContDiff ℝ k ubar)
    (u : ℝ → ℝ → ℝ) (hu : ContDiff ℝ k (fun q : ℝ × ℝ => u q.1 q.2))
    (hsol : IsVSCLSolution T ν f ubar u)
    (σ : ℝ → ℝ) (hσ : ContDiff ℝ (⊤ : ℕ∞) σ) (ustar : ℝ → ℝ → ℝ) (hustar : IsPINN1D σ ustar)
    (Qtb : QuadRule ℝ) (hQtb : Qtb.IsOn (Set.Ioo 0 1)) (hNtb : 0 < Qtb.N)
    (Qsb : QuadRule ℝ) (hQsb : Qsb.IsOn (Set.Icc 0 T)) (hNsb : 0 < Qsb.N)
    (Qint : QuadRule (ℝ × ℝ)) (hQint : Qint.IsOn (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T))
    (hNint : 0 < Qint.N)
    (Ctb Csb Cint : ℝ → ℝ) (atb asb aint : ℝ) (hatb : 0 < atb) (hasb : 0 < asb)
    (haint : 0 < aint)
    (hqtb : QuadErrorBound volume (Set.Ioo 0 1) {g : ℝ → ℝ | ContDiff ℝ k g}
      (ckNorm k (Set.Ioo 0 1)) Ctb atb Qtb)
    (hqsb : QuadErrorBound volume (Set.Ioo 0 T) {g : ℝ → ℝ | ContDiff ℝ k g}
      (ckNorm k (Set.Icc 0 T)) Csb asb Qsb)
    (hqint : QuadErrorBound volume (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T)
      {g : ℝ × ℝ → ℝ | ContDiff ℝ (k - 2) g} (ckNorm (k - 2) (rect T)) Cint aint Qint) :
    genErrorL2 (Set.Ioo 0 1) T u ustar ^ 2 ≤
      (T + (1 + 2 * vsclCf T f u ustar) * T ^ 2 * Real.exp ((1 + 2 * vsclCf T f u ustar) * T)) *
        (quadL2 Qtb (vsclResTb ubar ustar) ^ 2 +
          quadL2 Qint (fun q => vsclResInt ν f ustar q.1 q.2) ^ 2 +
          2 * vsclCbarb T f ustar *
            (quadL2 Qsb (fun t => ustar 0 t) ^ 2 + quadL2 Qsb (fun t => ustar 1 t) ^ 2) +
          2 * ν * vsclCb T u ustar * Real.sqrt T *
            (quadL2 Qsb (fun t => ustar 0 t) + quadL2 Qsb (fun t => ustar 1 t))) +
      (T + (1 + 2 * vsclCf T f u ustar) * T ^ 2 * Real.exp ((1 + 2 * vsclCf T f u ustar) * T)) *
        (Ctb (ckNorm k (Set.Ioo 0 1) (fun x => vsclResTb ubar ustar x ^ 2)) *
            (Qtb.N : ℝ) ^ (-atb) +
          Cint (ckNorm (k - 2) (rect T) (fun q => vsclResInt ν f ustar q.1 q.2 ^ 2)) *
            (Qint.N : ℝ) ^ (-aint) +
          2 * vsclCbarb T f ustar *
            ((Csb (ckNorm k (Set.Icc 0 T) (fun t => ustar 0 t ^ 2)) +
              Csb (ckNorm k (Set.Icc 0 T) (fun t => ustar 1 t ^ 2))) * (Qsb.N : ℝ) ^ (-asb)) +
          2 * ν * vsclCb T u ustar * Real.sqrt T *
            ((Real.sqrt (Csb (ckNorm k (Set.Icc 0 T) (fun t => ustar 0 t ^ 2))) +
              Real.sqrt (Csb (ckNorm k (Set.Icc 0 T) (fun t => ustar 1 t ^ 2)))) *
                (Qsb.N : ℝ) ^ (-asb / 2))) := by
  classical
  obtain ⟨g, ⟨K, w, W, b, h0, hK, z, hdepth, hz0, hhidden, hfinal, hout⟩, hrep⟩ := hustar
  have hz (l : ℕ) : l ≤ K → ∀ i, ContDiff ℝ (⊤ : ℕ∞) (fun y => z l y i) := by
    induction l with
    | zero =>
      intro _ i
      simpa only [hz0] using (contDiff_apply ℝ ℝ (Fin.cast h0 i) : ContDiff ℝ (⊤ : ℕ∞) _)
    | succ l ih =>
      intro hl i
      have ha : ContDiff ℝ (⊤ : ℕ∞) (fun y => (W l).mulVec (z l y) i + b l i) := by
        unfold Matrix.mulVec dotProduct
        apply ContDiff.add _ contDiff_const
        apply ContDiff.sum
        intro j _
        exact contDiff_const.mul (ih (by omega) j)
      by_cases hh : l + 1 < K
      · simpa only [hhidden l hh, Function.comp_def] using hσ.comp ha
      · simpa only [hfinal l (by omega : l + 1 = K), Pi.add_apply] using ha
  have hg : ContDiff ℝ (⊤ : ℕ∞) (fun y => g y 0) := by
    simpa only [hout] using hz K le_rfl (Fin.cast hK.symm 0)
  have hinput : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => ![q.1, q.2]) := by
    apply contDiff_pi.mpr
    intro i
    fin_cases i <;> simp <;> fun_prop
  have hv : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => ustar q.1 q.2) := by
    simpa only [hrep, Function.comp_def] using hg.comp hinput
  have energy : genErrorL2 (Set.Ioo 0 1) T u ustar ^ 2 ≤
      (T + (1 + 2 * vsclCf T f u ustar) * T ^ 2 * Real.exp ((1 + 2 * vsclCf T f u ustar) * T)) *
        ((∫ x in Set.Ioo 0 1, vsclResTb ubar ustar x ^ 2) +
          (∫ t in Set.Ioo 0 T, ∫ x in Set.Ioo 0 1, vsclResInt ν f ustar x t ^ 2) +
          2 * vsclCbarb T f ustar *
            ((∫ t in Set.Ioo 0 T, ustar 0 t ^ 2) + (∫ t in Set.Ioo 0 T, ustar 1 t ^ 2)) +
          2 * ν * vsclCb T u ustar * Real.sqrt T *
            (Real.sqrt (∫ t in Set.Ioo 0 T, ustar 0 t ^ 2) +
              Real.sqrt (∫ t in Set.Ioo 0 T, ustar 1 t ^ 2))) := by
    have herr (x) (hx : x ∈ Set.Ioo (0 : ℝ) 1) (t) (ht : t ∈ Set.Ioo 0 T) :
        deriv (ustar x) t - deriv (u x) t +
          (deriv (fun y => f (ustar y t)) x - deriv (fun y => f (u y t)) x) =
          ν * (deriv (fun y => dx ustar y t) x - deriv (fun y => dx u y t) x) +
            vsclResInt ν f ustar x t := by
      unfold vsclResInt
      linarith [hsol.1 x hx t ht]
    let e (t x : ℝ) := ustar x t - u x t
    have he (t) : ContDiff ℝ 2 (e t) :=
      (((contDiff_infty.mp hv k).sub hu).of_le (by exact_mod_cast hk)).comp (contDiff_id.prodMk contDiff_const)
    have hdiff (t : ℝ) :
        (∫ x in (0 : ℝ)..1, e t x * deriv (deriv (e t)) x) ≤
          e t 1 * deriv (e t) 1 - e t 0 * deriv (e t) 0 := by
      have h1 : ContDiff ℝ 1 (deriv (e t)) := (he t).deriv'
      have h2 : Continuous (deriv (deriv (e t))) := h1.continuous_deriv_one
      rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun x _ => ((he t).differentiable (by decide) x).hasDerivAt)
        (fun x _ => (h1.differentiable (by decide) x).hasDerivAt)
        (h1.continuous.intervalIntegrable _ _) (h2.intervalIntegrable _ _)]
      apply sub_le_self
      exact intervalIntegral.integral_nonneg (by norm_num) (fun x _ => mul_self_nonneg _)
    have hf2 : ContDiff ℝ 2 f := hf.of_le (by exact_mod_cast hk)
    have hf1 : ContDiff ℝ 1 (deriv f) := hf2.deriv'
    have df (x : ℝ) := (hf2.differentiable (by decide) x).hasDerivAt
    let F (x : ℝ) := ∫ s in (0:ℝ)..x, f s
    have dF (x : ℝ) : HasDerivAt F (f x) x :=
      (hf.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
    let H (a b : ℝ) := (b-a)*f b - F b + F a
    have dH (a b : ℝ → ℝ) (x da db : ℝ) (ha : HasDerivAt a da x) (hb : HasDerivAt b db x) :
        HasDerivAt (fun y => H (a y) (b y))
          ((b x-a x)*deriv f (b x)*db - (f (b x)-f (a x))*da) x := by
      convert ((((hb.sub ha).mul ((df _).comp x hb)).sub ((dF _).comp x hb)).add
        ((dF _).comp x ha)) using 1 <;> try rfl
      all_goals simp only [Pi.sub_apply,Function.comp_apply] <;> ring
    have segmentBound (g g' : ℝ → ℝ) (a b L : ℝ) (dg : ∀ x, HasDerivAt g (g' x) x)
        (hL : ∀ x ∈ Set.uIcc a b, |g' x| ≤ L) : |g b - g a| ≤ L * |b-a| := by
      simpa only [Real.norm_eq_abs] using
        (convex_Icc (a ⊓ b) (a ⊔ b)).norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun x _ => (dg x).hasDerivWithinAt) (fun x hx => by rw [Real.norm_eq_abs]; exact hL x hx)
          (Set.left_mem_uIcc : a ∈ Set.uIcc a b) Set.right_mem_uIcc
    have segmentDist (a b x : ℝ) (hx : x ∈ Set.uIcc a b) : |x-a| ≤ |b-a| := by
      rcases le_total a b with h|h
      · rw [Set.uIcc_of_le h] at hx
        rw [abs_of_nonneg (sub_nonneg.mpr hx.1), abs_of_nonneg (sub_nonneg.mpr h)]
        linarith [hx.2]
      · rw [Set.uIcc_of_ge h] at hx
        rw [abs_of_nonpos (sub_nonpos.mpr hx.2), abs_of_nonpos (sub_nonpos.mpr h)]
        linarith [hx.1]
    have taylor (a b L : ℝ) (hL0 : 0 ≤ L)
        (hL : ∀ x ∈ Set.uIcc a b, |deriv (deriv f) x| ≤ L) :
        |f b - f a - deriv f a * (b-a)| ≤ L * (b-a)^2 := by
      let g (x : ℝ) := f x - f a - deriv f a * (x-a)
      have dg (x : ℝ) : HasDerivAt g (deriv f x - deriv f a) x := by
        simpa [g,Pi.sub_def] using ((df x).sub_const (f a)).sub
          (((hasDerivAt_id x).sub_const a).const_mul (deriv f a))
      have h := segmentBound g _ a b (L * |b-a|) dg (by
        intro x hx
        exact (segmentBound (deriv f) _ a x L
          (fun z => (hf1.differentiable (by decide) z).hasDerivAt)
          (fun z hz => hL z ((Set.uIcc_subset_uIcc_left hx) hz))).trans
          (mul_le_mul_of_nonneg_left (segmentDist _ _ _ hx) hL0))
      simpa [g,mul_assoc,← sq,sq_abs] using h
    have hsup {α : Type} [TopologicalSpace α] {S : Set α} (hS : IsCompact S)
        (g : α → ℝ) (hc : Continuous g) {x : α} (hx : x ∈ S) : g x ≤ supOn S g :=
      le_csSup (hS.image hc).bddAbove ⟨x,hx,rfl⟩
    let U := supOn (rect T) (fun q => |u q.1 q.2|)
    let V := supOn (rect T) (fun q => |ustar q.1 q.2|)
    let M := max U V
    have hrect : IsCompact (rect T) := isCompact_Icc.prod isCompact_Icc
    have hU {q : ℝ × ℝ} (hq : q ∈ rect T) : |u q.1 q.2| ≤ U :=
      hsup (α := ℝ × ℝ) hrect (fun q : ℝ × ℝ => |u q.1 q.2|) hu.continuous.abs hq
    have hV {q : ℝ × ℝ} (hq : q ∈ rect T) : |ustar q.1 q.2| ≤ V :=
      hsup (α := ℝ × ℝ) hrect (fun q : ℝ × ℝ => |ustar q.1 q.2|) hv.continuous.abs hq
    have h00 : ((0,0) : ℝ × ℝ) ∈ rect T := ⟨⟨le_rfl,zero_le_one⟩,le_rfl,hT.le⟩
    have hV0 := (abs_nonneg _).trans (hV h00)
    have hM0 : 0 ≤ M := hV0.trans (le_max_right _ _)
    let L := supOn (Set.Icc (-M) M) (fun s => |deriv (deriv f) s|)
    have hL {s : ℝ} (hs : s ∈ Set.Icc (-M) M) : |deriv (deriv f) s| ≤ L :=
      hsup (α := ℝ) isCompact_Icc (fun s => |deriv (deriv f) s|) hf1.continuous_deriv_one.abs hs
    have hL0 := (abs_nonneg _).trans (hL (s := 0) ⟨by linarith, hM0⟩)
    have hrem {x t : ℝ} (hq : (x,t) ∈ rect T) :
        |f (ustar x t) - f (u x t) - deriv f (u x t) * e t x| ≤ L * e t x ^ 2 :=
      taylor _ _ L hL0 fun _ hs => hL (Set.uIcc_subset_Icc
        (abs_le.mp ((hU hq).trans (le_max_left _ _)))
        (abs_le.mp ((hV hq).trans (le_max_right _ _))) hs)
    have hbar {b : ℝ} (hb : |b| ≤ V) : |H 0 b| ≤ vsclCbarb T f ustar * b^2 := by
      have hC {s : ℝ} (hs : s ∈ Set.Icc (-V) V) : |deriv f s| ≤ vsclCbarb T f ustar :=
        hsup (α := ℝ) isCompact_Icc (fun s => |deriv f s|) hf1.continuous.abs hs
      have hd (x : ℝ) : HasDerivAt (H 0) (x * deriv f x) x := by
        simpa using dH (fun _ => 0) id x 0 1 (hasDerivAt_const _ _) (hasDerivAt_id x)
      have hh := segmentBound _ _ 0 b (vsclCbarb T f ustar * |b|) hd (by
        intro x hx
        rw [abs_mul,mul_comm]
        exact mul_le_mul (hC (Set.uIcc_subset_Icc ⟨by linarith, hV0⟩ (abs_le.mp hb) hx))
          (by simpa using segmentDist 0 b x hx) (abs_nonneg _) ((abs_nonneg _).trans
            (hC (s := 0) ⟨by linarith,hV0⟩)))
      simpa [H,mul_assoc,← sq,sq_abs] using hh
    have hu2 : ContDiff ℝ 2 (fun q : ℝ × ℝ => u q.1 q.2) := hu.of_le (by exact_mod_cast hk)
    have hv2 : ContDiff ℝ 2 (fun q : ℝ × ℝ => ustar q.1 q.2) := contDiff_infty.mp hv 2
    have dxcont (v : ℝ → ℝ → ℝ) (hc : ContDiff ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2)) :
        Continuous (fun q : ℝ × ℝ => dx v q.1 q.2) := by
      let G := fun (q : ℝ × ℝ) (y : ℝ) => v y q.2
      have hc1 : ContDiff ℝ 1 (fun q : ℝ × ℝ => v q.1 q.2) := hc.of_le (by norm_num)
      have cG : ContDiff ℝ 1 (Function.uncurry G) :=
        hc1.comp
          (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
      exact (cG.fderiv_apply (g := Prod.fst) (k := fun _ => 1)
        (n := 0) contDiff_fst contDiff_const (by norm_num)).continuous
    have dxbound (v : ℝ → ℝ → ℝ) (hc : ContDiff ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2))
        {x t : ℝ} (hq : (x,t) ∈ rect T) :
        |dx v x t| ≤ supOn (rect T) (fun q => |dx v q.1 q.2|) :=
      hsup (α := ℝ × ℝ) hrect (fun q => |dx v q.1 q.2|) (dxcont v hc).abs hq
    have dslice (v : ℝ → ℝ → ℝ) (hc : ContDiff ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2))
        (t x : ℝ) : HasDerivAt (fun y => v y t) (dx v x t) x :=
      ((hc.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const t)) x).hasDerivAt
    let J (t x : ℝ) := H (u x t) (ustar x t)
    let R (t x : ℝ) := (f (ustar x t)-f (u x t)-deriv f (u x t)*e t x)*dx u x t
    have fluxId (t x : ℝ) :
        e t x * (deriv (fun y => f (ustar y t)) x - deriv (fun y => f (u y t)) x) =
          deriv (J t) x + R t x := by
      have ha := dslice u hu2 t x
      have hb := dslice ustar hv2 t x
      have hj : deriv (J t) x = _ := (dH _ _ x _ _ ha hb).deriv
      rw [hj,show deriv (fun y => f (ustar y t)) x = _ from ((df _).comp x hb).deriv,
        show deriv (fun y => f (u y t)) x = _ from ((df _).comp x ha).deriv]
      dsimp [R,e]
      ring
    have remBound {x t : ℝ} (hq : (x,t) ∈ rect T) :
        |R t x| ≤ vsclCf T f u ustar * e t x ^ 2 := by
      rw [show |R t x| = _ from abs_mul _ _]
      calc
        _ ≤ (L * e t x ^ 2) * supOn (rect T) (fun q => |dx u q.1 q.2|) :=
          mul_le_mul (hrem hq) (dxbound u hu2 hq) (abs_nonneg _) (mul_nonneg hL0 (sq_nonneg _))
        _ = _ := by change (L * _)*_ = (L*_)*_; ring
    let D := Set.Ioo (0:ℝ) 1
    let E := fun (q : ℝ × ℝ) => (ustar q.1 q.2 - u q.1 q.2)^2
    have hE : ContDiff ℝ k E := ((contDiff_infty.mp hv k).sub hu).pow 2
    let Et := fun (q : ℝ × ℝ) => deriv (fun r => E (q.1,r)) q.2
    have hEt : Continuous Et := by
      let F := fun (q : ℝ × ℝ) (r : ℝ) => E (q.1,r)
      have hF : ContDiff ℝ 1 (Function.uncurry F) :=
        (hE.of_le (by exact_mod_cast (show 1 ≤ k by omega))).comp
          ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
      exact (hF.fderiv_apply (g := Prod.snd) (k := fun _ => 1)
        (n := 0) contDiff_snd contDiff_const (by norm_num)).continuous
    have hcompact := isCompact_Icc (a := (0:ℝ)) (b := 1)
    have hintD (v : ℝ → ℝ) (hc : Continuous v) : IntegrableOn v D :=
      (hc.continuousOn.integrableOn_compact hcompact).mono_set Set.Ioo_subset_Icc_self
    have henergy (t : ℝ) : HasDerivAt (fun r => ∫ x in D, E (x,r))
        (∫ x in D, Et (x,t)) t := by
      obtain ⟨C,hC⟩ := (hcompact.prod (isCompact_Icc (a := t-1) (b := t+1))).exists_bound_of_continuousOn hEt.continuousOn
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F := fun r x => E (x,r)) (F' := fun r x => Et (x,r))
        (bound := fun _ => C) (Icc_mem_nhds (by linarith : t-1<t) (by linarith : t<t+1))
        (Filter.Eventually.of_forall fun r => (hE.continuous.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable)
        (hintD _ (hE.continuous.comp (continuous_id.prodMk continuous_const)))
        (hEt.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable ?_
        (hintD _ continuous_const) ?_).2
      · filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx r hr
        exact hC (x,r) ⟨Set.Ioo_subset_Icc_self hx,hr⟩
      · apply Filter.Eventually.of_forall
        intro x r _
        exact ((hE.differentiable (by exact_mod_cast (show k ≠ 0 by omega))).comp
          ((differentiable_const x).prodMk differentiable_id) r).hasDerivAt
    let Y := fun t : ℝ => ∫ x in D, E (x,t)
    let P := fun t : ℝ => ∫ r in (0:ℝ)..t, Y r
    let Cf := vsclCf T f u ustar
    let a := 1 + 2*Cf
    have hCf : 0 ≤ Cf := mul_nonneg hL0 ((abs_nonneg _).trans (dxbound u hu2 h00))
    have ha : 0 < a := by dsimp [a]; linarith
    have hY (t) : 0 ≤ Y t := integral_nonneg fun _ => sq_nonneg _
    have hcY : Continuous Y := continuous_iff_continuousAt.mpr fun t => (henergy t).continuousAt
    have hdP (t) : HasDerivAt P (Y t) t :=
      intervalIntegral.integral_hasDerivAt_right (hcY.intervalIntegrable _ _)
        hcY.stronglyMeasurable.stronglyMeasurableAtFilter hcY.continuousAt
    have hscalar (B : ℝ) (h : ∀ t ∈ Set.Icc 0 T, Y t ≤ B + a * P t) :
        P T ≤ (T + a*T^2*Real.exp (a*T))*B := by
      have hp0 : P 0 = 0 := by simp [P]
      have hB := h 0 ⟨le_rfl,hT.le⟩
      rw [hp0, mul_zero, add_zero] at hB
      have hB0 := (hY 0).trans hB
      have hp (t) (ht : 0 ≤ t) : 0 ≤ P t :=
        intervalIntegral.integral_nonneg ht fun r _ => hY r
      have hgr := norm_le_gronwallBound_of_norm_deriv_right_le
        (f := P) (f' := Y) (a := 0) (b := T) (K := a) (ε := B) (δ := 0)
        (continuous_iff_continuousAt.mpr (fun t => (hdP t).continuousAt)).continuousOn
        (fun t _ => (hdP t).hasDerivWithinAt) (by simp [hp0])
        (fun t ht => by simpa [Real.norm_eq_abs,abs_of_nonneg (hY t),abs_of_nonneg (hp t ht.1),add_comm]
                         using h t ⟨ht.1,ht.2.le⟩) T ⟨hT.le,le_rfl⟩
      rw [Real.norm_eq_abs,abs_of_nonneg (hp T hT.le), gronwallBound_of_K_ne_0 ha.ne'] at hgr
      simp only [sub_zero,zero_mul,zero_add] at hgr
      have he : Real.exp (a*T) - 1 ≤ a*T*Real.exp (a*T) := by
        have h1 := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-(a*T))) (Real.exp_pos (a*T)).le
        rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h1
        linarith
      calc
        P T ≤ B/a * (Real.exp (a*T)-1) := hgr
        _ ≤ B/a * (a*T*Real.exp (a*T)) := mul_le_mul_of_nonneg_left he (div_nonneg hB0 ha.le)
        _ = T * Real.exp (a*T) * B := by field_simp
        _ ≤ (T + a*T^2*Real.exp (a*T))*B := by
          apply mul_le_mul_of_nonneg_right _ hB0
          nlinarith only [mul_le_mul_of_nonneg_left he hT.le]
    have hgen : genErrorL2 D T u ustar ^ 2 = P T := by
      unfold genErrorL2 P Y E
      rw [Real.sq_sqrt (integral_nonneg fun t => integral_nonneg fun x => sq_nonneg _),
        intervalIntegral.integral_of_le hT.le, integral_Ioc_eq_integral_Ioo]
      simp_rw [sub_sq_comm (u _ _) (ustar _ _)]
    rw [hgen]
    apply hscalar
    let B := vsclCbarb T f ustar
    let N := vsclCb T u ustar
    let W (t : ℝ) := 2*B*((ustar 0 t)^2+(ustar 1 t)^2) +
      2*ν*N*(|ustar 0 t|+|ustar 1 t|)
    let Z (t : ℝ) := ∫ x in D, vsclResInt ν f ustar x t ^ 2
    have hcW : Continuous W := by
      have hb (x : ℝ) : Continuous (ustar x) := hv.continuous.comp (continuous_const.prodMk continuous_id)
      exact (continuous_const.mul ((hb 0).pow 2 |>.add ((hb 1).pow 2))).add
        (continuous_const.mul ((hb 0).abs.add (hb 1).abs))
    have difX (v : ℝ → ℝ → ℝ) (j : ℕ) (hc : ContDiff ℝ (j+1 : ℕ) (fun q : ℝ × ℝ => v q.1 q.2)) :
        ContDiff ℝ j (fun q : ℝ × ℝ => dx v q.1 q.2) := by
      let G := fun (q : ℝ × ℝ) (y : ℝ) => v y q.2
      have cG : ContDiff ℝ (j+1 : ℕ) (Function.uncurry G) :=
        hc.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
      exact cG.fderiv_apply (g := Prod.fst) (k := fun _ => 1) contDiff_fst contDiff_const (by simp)
    have hcRes : Continuous (fun q : ℝ × ℝ => vsclResInt ν f ustar q.1 q.2 ^ 2) := by
      let G := fun (q : ℝ × ℝ) (r : ℝ) => ustar q.1 r
      have hG : ContDiff ℝ 1 (Function.uncurry G) :=
        (contDiff_infty.mp hv 1).comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
      have ht : Continuous (fun q : ℝ × ℝ => deriv (ustar q.1) q.2) :=
        (hG.fderiv_apply (n := 0) contDiff_snd (k := fun _ => 1) contDiff_const (by norm_num)).continuous
      have hf01 : ContDiff ℝ 1 f := hf2.of_le (by norm_num)
      exact ((ht.add (difX (fun x t => f (ustar x t)) 0
        (hf01.comp (contDiff_infty.mp hv 1))).continuous).sub
        (continuous_const.mul (difX (dx ustar) 0 (difX ustar 1 hv2)).continuous)).pow 2
    have hcZ : Continuous Z := by
      have h := continuous_parametric_integral_of_continuous (μ := volume.restrict D)
        (f := fun t x => vsclResInt ν f ustar x t ^ 2)
        (hcRes.comp (continuous_snd.prodMk continuous_fst)) hcompact
      simpa only [Measure.restrict_restrict measurableSet_Icc,Set.inter_eq_right.mpr
        (show D ⊆ Set.Icc 0 1 from Set.Ioo_subset_Icc_self)] using h
    have dE (x t : ℝ) : Et (x,t) = 2*e t x*(deriv (ustar x) t - deriv (u x) t) := by
      have dt (v : ℝ → ℝ → ℝ) (hc : ContDiff ℝ 2 (fun q : ℝ × ℝ => v q.1 q.2)) :
          HasDerivAt (v x) (deriv (v x) t) t :=
        ((hc.differentiable (by decide)).comp ((differentiable_const x).prodMk differentiable_id) t).hasDerivAt
      have hd := (((dt _ hv2).sub (dt _ hu2)).pow 2).deriv
      simpa [Et,E,e,Pi.pow_apply, Pi.sub_apply,Pi.sub_def,Pi.pow_def] using hd
    have de (t x : ℝ) : deriv (e t) x = dx ustar x t - dx u x t :=
      ((dslice _ hv2 t x).sub (dslice _ hu2 t x)).deriv
    have dde (t x : ℝ) : deriv (deriv (e t)) x =
        dx (dx ustar) x t - dx (dx u) x t := by
      rw [show deriv (e t) = fun y => dx ustar y t - dx u y t from funext (de t)]
      have d (v : ℝ → ℝ → ℝ) (hc : ContDiff ℝ 1 (fun q : ℝ × ℝ => v q.1 q.2)) :
          HasDerivAt (fun y => v y t) (dx v x t) x :=
        ((hc.differentiable (by decide)).comp (differentiable_id.prodMk (differentiable_const t)) x).hasDerivAt
      exact ((d _ (difX _ 1 hv2)).sub (d _ (difX _ 1 hu2))).deriv
    let G (t x : ℝ) := 2*ν*(e t x * deriv (e t) x) - 2*J t x
    have dG (t x : ℝ) : HasDerivAt (G t)
        (2*ν*(deriv (e t) x * deriv (e t) x + e t x * deriv (deriv (e t)) x) -
          2 * deriv (J t) x) x := by
      have h1 : ContDiff ℝ 1 (deriv (e t)) := (he t).deriv'
      have hj := dH _ _ x _ _ (dslice _ hu2 t x) (dslice _ hv2 t x)
      have dj : HasDerivAt (J t) (deriv (J t) x) x := hj.differentiableAt.hasDerivAt
      exact ((((he t).differentiable (by decide) x).hasDerivAt.mul
        (h1.differentiable (by decide) x).hasDerivAt).const_mul _).sub (dj.const_mul _)
    have pt (x t : ℝ) (hx : x ∈ D) (ht : t ∈ Set.Ioo 0 T) :
        Et (x,t) ≤ deriv (G t) x + a * E (x,t) + vsclResInt ν f ustar x t ^ 2 := by
      rw [dE,(dG t x).deriv, dde]
      have eq := herr x hx t ht
      change _ = ν * (dx (dx ustar) x t - dx (dx u) x t) + _ at eq
      have hh := congrArg (fun z : ℝ => 2*e t x*z) eq
      have hf' := fluxId t x
      have hR := (neg_abs_le (R t x)).trans' (neg_le_neg (remBound ⟨Set.Ioo_subset_Icc_self hx,Set.Ioo_subset_Icc_self ht⟩))
      change _ ≤ _ + (1+2*vsclCf T f u ustar)*(e t x)^2 + _
      nlinarith only [hh,hf',hR,sq_nonneg (e t x - vsclResInt ν f ustar x t),
        mul_nonneg hν.le (sq_nonneg (deriv (e t) x))]
    have gb (t : ℝ) (ht : t ∈ Set.Icc 0 T) : G t 1 - G t 0 ≤ W t := by
      have hb (j : ℝ) (hj : j ∈ Set.Icc 0 1) (hj0 : u j t = 0) :
          |G t j| ≤ 2*ν*N* |ustar j t| + 2*B*(ustar j t)^2 := by
        have hq : (j,t) ∈ rect T := ⟨hj,ht⟩
        have hde : |deriv (e t) j| ≤ N := by
          rw [de]
          apply (abs_sub _ _).trans
          simpa [N,vsclCb,add_comm] using add_le_add (dxbound ustar hv2 hq) (dxbound u hu2 hq)
        have hJ : |J t j| ≤ B * (ustar j t)^2 := by simpa [J,hj0] using hbar (hV hq)
        have heq : e t j = ustar j t := by simp [e,hj0]
        calc
          _ ≤ |2*ν*(e t j * deriv (e t) j)| + |2*J t j| := abs_sub _ _
          _ = 2*ν*(|ustar j t| * |deriv (e t) j|) + 2* |J t j| := by
            simp [abs_mul,abs_of_pos hν,heq]
          _ ≤ 2*ν*(|ustar j t| *N) + 2*(B*(ustar j t)^2) := by gcongr
          _ = _ := by ring
      have h0 := hb 0 ⟨le_rfl,zero_le_one⟩ (hsol.2.2 t ht).1
      have h1 := hb 1 ⟨zero_le_one,le_rfl⟩ (hsol.2.2 t ht).2
      dsimp [W]
      linarith only [h0,h1,le_abs_self (G t 1),neg_abs_le (G t 0)]
    have derI (t : ℝ) (ht : t ∈ Set.Ioo 0 T) :
        (∫ x in D, Et (x,t)) ≤ a*Y t + Z t + W t := by
      let v (x : ℝ) := Et (x,t) - a*E (x,t) - vsclResInt ν f ustar x t ^ 2
      have cv : Continuous v := ((hEt.comp (continuous_id.prodMk continuous_const)).sub
        (continuous_const.mul (hE.continuous.comp (continuous_id.prodMk continuous_const)))).sub
        (hcRes.comp (continuous_id.prodMk continuous_const))
      have hh := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (g := G t)
        (g' := deriv (G t)) (φ := v) (a := 0) (b := 1) zero_le_one
        (continuous_iff_continuousAt.mpr (fun x => (dG t x).continuousAt)).continuousOn
        (fun x _ => (dG t x).differentiableAt.hasDerivAt.hasDerivWithinAt)
        (cv.continuousOn.integrableOn_compact isCompact_Icc)
        (fun x hx => by dsimp only [v]; linarith only [pt x t hx ht])
      rw [intervalIntegral.integral_of_le zero_le_one,integral_Ioc_eq_integral_Ioo] at hh
      have hi := hintD _ (hEt.comp (continuous_id.prodMk (continuous_const (y := t))))
      have hj := (hintD _ (hE.continuous.comp (continuous_id.prodMk (continuous_const (y := t))))).const_mul a
      have hk' := hintD _ (hcRes.comp (continuous_id.prodMk (continuous_const (y := t))))
      change (∫ x in D, Et (x,t) - a*E (x,t) - vsclResInt ν f ustar x t ^ 2) ≤ _ at hh
      rw [integral_sub, integral_sub, integral_const_mul] at hh
      rotate_left
      all_goals first | exact hi | exact hj | exact hi.sub hj | exact hk' | skip
      change _ - a*Y t - Z t ≤ _ at hh
      linarith only [hh,gb t (Set.Ioo_subset_Icc_self ht)]
    have cB : 0 ≤ B := (abs_nonneg (deriv f 0)).trans (hsup (α := ℝ)
      (isCompact_Icc (a := -V) (b := V)) (fun s => |deriv f s|) hf1.continuous.abs
      (x := 0) ⟨by linarith,hV0⟩)
    have cN : 0 ≤ N := add_nonneg ((abs_nonneg _).trans (dxbound u hu2 h00))
      ((abs_nonneg _).trans (dxbound ustar hv2 h00))
    have Wpos (t : ℝ) : 0 ≤ W t := by dsimp only [W]; positivity
    have Zpos (t : ℝ) : 0 ≤ Z t := integral_nonneg fun _ => sq_nonneg _
    have trace (v : ℝ → ℝ) (cv : Continuous v) :
        (∫ s in Set.Ioo 0 T, |v s|) ≤ Real.sqrt T * Real.sqrt (∫ s in Set.Ioo 0 T, v s ^ 2) := by
      let μ := volume.restrict (Set.Ioo 0 T)
      have lp (w : ℝ → ℝ) (cw : Continuous w) : MemLp w 2 μ :=
        (memLp_two_iff_integrable_sq cw.aestronglyMeasurable).2
          (((cw.pow 2).continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self)
      have hh := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ) Real.HolderConjugate.two_two
        (f := fun _ => (1:ℝ)) (g := fun s => |v s|)
        (Filter.Eventually.of_forall fun _ => zero_le_one)
        (Filter.Eventually.of_forall fun s => abs_nonneg _)
        (by simpa using lp _ continuous_const) (by simpa using lp _ cv.abs)
      simpa [μ,Real.rpow_two, Real.sqrt_eq_rpow,max_eq_left hT.le,Real.volume_Ioo,ENNReal.toReal_ofReal hT.le] using hh
    have wbound : (∫ s in (0:ℝ)..T, W s) ≤
        2*B*((∫ s in Set.Ioo 0 T, ustar 0 s ^ 2)+(∫ s in Set.Ioo 0 T, ustar 1 s ^ 2)) +
        2*ν*N*Real.sqrt T*(Real.sqrt (∫ s in Set.Ioo 0 T, ustar 0 s ^ 2) +
            Real.sqrt (∫ s in Set.Ioo 0 T, ustar 1 s ^ 2)) := by
      have cv (j : ℝ) : Continuous (ustar j) := hv.continuous.comp (continuous_const.prodMk continuous_id)
      have ii (v : ℝ → ℝ) (hc : Continuous v) : IntegrableOn v (Set.Ioo 0 T) :=
        (hc.continuousOn.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
      rw [intervalIntegral.integral_of_le hT.le,integral_Ioc_eq_integral_Ioo]
      dsimp only [W]
      rw [integral_add,integral_const_mul,integral_const_mul,integral_add,integral_add]
      · apply add_le_add le_rfl
        rw [mul_assoc (2*ν*N)]
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [mul_add]
        exact add_le_add (trace _ (cv 0)) (trace _ (cv 1))
      all_goals apply ii <;> fun_prop (disch := assumption)
    intro t ht
    have ht' := intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le (g := Y)
      (φ := fun s => a*Y s + Z s + W s) ht.1 hcY.continuousOn
      (fun s _ => (henergy s).hasDerivWithinAt)
      ((((continuous_const.mul hcY).add hcZ).add hcW).continuousOn.integrableOn_compact isCompact_Icc)
      (fun s hs => derI s ⟨hs.1,hs.2.trans_le ht.2⟩)
    rw [intervalIntegral.integral_add,intervalIntegral.integral_add,intervalIntegral.integral_const_mul] at ht'
    · have monoI (v : ℝ → ℝ) (cv : Continuous v) (vp : ∀ s, 0 ≤ v s) :=
        intervalIntegral.integral_mono_interval (μ := volume) le_rfl ht.1 ht.2
          (Filter.Eventually.of_forall vp) (cv.intervalIntegrable 0 T)
      have hz := monoI Z hcZ Zpos
      rw [intervalIntegral.integral_of_le hT.le,integral_Ioc_eq_integral_Ioo] at hz
      have hw := (monoI W hcW Wpos).trans wbound
      have hi : Y 0 = ∫ x in D, vsclResTb ubar ustar x ^ 2 := by
        apply setIntegral_congr_fun measurableSet_Ioo
        intro x hx
        simp only [E,vsclResTb,hsol.2.1 x hx]
      change Y t - Y 0 ≤ a*P t + _ + _ at ht'
      rw [hi] at ht'
      dsimp only [Z] at hz
      dsimp only [B,N,D] at *
      linarith only [ht',hw,hz]
    all_goals first | exact (continuous_const.mul hcY).intervalIntegrable _ _
                    | exact hcZ.intervalIntegrable _ _
                    | exact ((continuous_const.mul hcY).add hcZ).intervalIntegrable _ _
                    | exact hcW.intervalIntegrable _ _
  have htb : ContDiff ℝ k (fun x : ℝ => vsclResTb ubar ustar x ^ 2) := by
    unfold vsclResTb
    exact (((contDiff_infty.mp hv k).comp (contDiff_id.prodMk contDiff_const)).sub hubar).pow 2
  have hquad := (hqtb _ htb).2
  have hsum : 0 ≤ Qtb.sum (fun x => vsclResTb ubar ustar x ^ 2) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hQtb.2 i) (sq_nonneg _)
  have htemporal := (abs_le.mp hquad).2
  rw [sub_le_iff_le_add] at htemporal
  rw [← Real.sq_sqrt hsum] at htemporal

  have hdx (v : ℝ → ℝ → ℝ) (hv' : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => v q.1 q.2)) :
      ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => dx v q.1 q.2) := by
    let F := fun (q : ℝ × ℝ) (r : ℝ) => v r q.2
    have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
      hv'.comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    exact hF.fderiv_apply contDiff_fst (k := fun _ => 1) contDiff_const (by simp)
  have hflux : ContDiff ℝ (k-2 : ℕ) (fun q : ℝ × ℝ => deriv (fun y => f (ustar y q.2)) q.1) := by
    let F := fun (q : ℝ × ℝ) (r : ℝ) => f (ustar r q.2)
    have hF : ContDiff ℝ k (Function.uncurry F) :=
      (hf.comp (contDiff_infty.mp hv k)).comp (contDiff_snd.prodMk (contDiff_snd.comp contDiff_fst))
    apply hF.fderiv_apply contDiff_fst (k := fun _ => 1) contDiff_const
    exact_mod_cast (show k - 2 + 1 ≤ k by omega)
  have ht' : ContDiff ℝ (⊤ : ℕ∞) (fun q : ℝ × ℝ => deriv (ustar q.1) q.2) := by
    let F := fun (q : ℝ × ℝ) (r : ℝ) => ustar q.1 r
    have hF : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry F) :=
      hv.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    exact hF.fderiv_apply contDiff_snd (k := fun _ => 1) contDiff_const (by simp)
  have hint : ContDiff ℝ (k-2 : ℕ) (fun q : ℝ × ℝ => vsclResInt ν f ustar q.1 q.2 ^ 2) :=
    (((contDiff_infty.mp ht' _).add hflux).sub
      (contDiff_const.mul (contDiff_infty.mp (hdx (dx ustar) (hdx ustar hv)) _))).pow 2
  have hinterior := (hqint _ hint).2
  have hb (x : ℝ) : ContDiff ℝ k (fun t => ustar x t ^ 2) :=
    ((contDiff_infty.mp hv k).comp (contDiff_const.prodMk contDiff_id)).pow 2
  have hleft := (hqsb _ (hb 0)).2
  have hright := (hqsb _ (hb 1)).2
  have qsq {α : Type} (Q : QuadRule α) (hw : ∀ i, 0 ≤ Q.wts i) (r : α → ℝ) :
      Q.sum (fun y => r y ^ 2) = quadL2 Q r ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hw i) (sq_nonneg _))).symm
  let r := fun q : ℝ × ℝ => vsclResInt ν f ustar q.1 q.2
  have ir := (hqint _ hint).1
  change Integrable (fun q => r q ^ 2)
    ((volume.prod volume).restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T)) at ir
  rw [← Measure.prod_restrict] at ir
  have qi := (abs_le.mp hinterior).2
  rw [sub_le_iff_le_add] at qi
  change (∫ q, r q ^ 2 ∂(volume.prod volume).restrict (Set.Ioo 0 1 ×ˢ Set.Ioo 0 T)) ≤ _ at qi
  rw [← Measure.prod_restrict, integral_prod_symm _ ir, qsq Qint hQint.2 r] at qi
  let c := fun x : ℝ => Csb (ckNorm k (Set.Icc 0 T) (fun t => ustar x t ^ 2))
  let p := (Qsb.N : ℝ) ^ (-asb)
  have hp : 0 < p := Real.rpow_pos_of_pos (by exact_mod_cast hNsb : 0 < (Qsb.N : ℝ)) _
  have qb (x : ℝ) : (∫ t in Set.Ioo 0 T, ustar x t ^ 2) ≤ quadL2 Qsb (ustar x) ^ 2 + c x * p := by
    have hh := (abs_le.mp (hqsb _ (hb x)).2).2
    rw [sub_le_iff_le_add, qsq Qsb hQsb.2 (ustar x), add_comm] at hh
    exact hh
  have cbpos (x : ℝ) : 0 ≤ c x :=
    nonneg_of_mul_nonneg_left ((abs_nonneg _).trans (hqsb _ (hb x)).2) hp
  have root (x : ℝ) : Real.sqrt (∫ t in Set.Ioo 0 T, ustar x t ^ 2) ≤
      quadL2 Qsb (ustar x) + Real.sqrt (c x) * (Qsb.N : ℝ) ^ (-asb / 2) := by
    have hh : Real.sqrt p = (Qsb.N : ℝ) ^ (-asb / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity : 0 ≤ (Qsb.N : ℝ))]
      congr 1
      ring
    rw [← hh, ← Real.sqrt_mul (cbpos x)]
    apply Real.sqrt_le_iff.mpr
    have hq : 0 ≤ quadL2 Qsb (ustar x) := Real.sqrt_nonneg _
    constructor
    · positivity
    · nlinarith only [qb x, Real.sq_sqrt (mul_nonneg (cbpos x) hp.le),
        mul_nonneg hq (Real.sqrt_nonneg (c x * p))]
  have supabs {α : Type} (S : Set α) (v : α → ℝ) : 0 ≤ supOn S (fun x => |v x|) := by
    apply Real.sSup_nonneg
    rintro _ ⟨x, _, rfl⟩
    exact abs_nonneg _
  have cfpos : 0 ≤ vsclCf T f u ustar := mul_nonneg (supabs _ _) (supabs _ _)
  have bpos : 0 ≤ vsclCbarb T f ustar := supabs _ _
  have npos : 0 ≤ vsclCb T u ustar := add_nonneg (supabs _ _) (supabs _ _)
  refine energy.trans ?_
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have bs := mul_le_mul_of_nonneg_left (add_le_add (qb 0) (qb 1))
    (show 0 ≤ 2 * vsclCbarb T f ustar by positivity)
  have br := mul_le_mul_of_nonneg_left (add_le_add (root 0) (root 1))
    (show 0 ≤ 2 * ν * vsclCb T u ustar * Real.sqrt T by positivity)
  change _ ≤ _ + quadL2 Qtb (vsclResTb ubar ustar) ^ 2 at htemporal
  dsimp only [p,c,r] at *
  linarith only [htemporal,qi,bs,br]

end PINNGeneralization
