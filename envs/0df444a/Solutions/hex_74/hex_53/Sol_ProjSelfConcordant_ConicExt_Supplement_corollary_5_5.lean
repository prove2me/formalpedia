-- Prove2me | solution 1 for ProjSelfConcordant.ConicExt.Supplement.corollary_5_5
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:48:17.127276+00:00
-- url     : https://prove2.me/submissions/debecc83-9443-45d4-a752-3ec520f63fe9

import Mathlib
import Definitions.hex_ea.hex_c9.Def_ProjSelfConcordant_ConicExt_Setting
import Definitions.hex_0f.hex_7f.Def_ProjSelfConcordant_ConicExt_Supplement_Barrier
import Definitions.hex_0b.hex_45.Def_ProjSelfConcordant_ConicExt_Supplement_Duality

open ProjSelfConcordant
open ProjSelfConcordant.ConicExt
open ProjSelfConcordant.ConicExt.Supplement
set_option maxHeartbeats 0

/-- Corollary 5.5, p. 15: if `f` is a projectively self-concordant barrier with parameter `γ` on a
regular convex set `X`, then the dual function `f∗` is `C³` on its (open) domain of definition
and satisfies conditions (1) and (3) of Definition 1.4 there with the same parameter `γ`. -/
theorem solution {n : ℕ} (X : Set (EuclideanSpace ℝ (Fin n)))
    (hX : RegularConvexSet X) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (hf : ProjBarrier γ X f) :
    IsOpen (dualDomain X f) ∧ ContDiffOn ℝ 3 (fstar X f) (dualDomain X f) ∧
      ProjCond1 (dualDomain X f) (fstar X f) ∧
      ProjCond3 γ (dualDomain X f) (fstar X f) := by
        obtain ⟨⟨hγ, hC, hP1, hP3⟩, hbd⟩ := hf
        have _instCS : ContinuousSMul ℝ (EuclideanSpace ℝ (Fin n)) := inferInstance
        have hconv : Convex ℝ (interior X) := hX.2.1.interior
        have hopen : IsOpen (interior X) := isOpen_interior
        have hCA : ∀ z ∈ interior X, ContDiffAt ℝ 3 f z := fun z hz =>
          hC.contDiffAt (hopen.mem_nhds hz)
        have hD1 : ∀ z ∈ interior X, DifferentiableAt ℝ f z := fun z hz =>
          (hCA z hz).differentiableAt (by norm_num)
        have hD2 : ∀ z ∈ interior X, DifferentiableAt ℝ (fderiv ℝ f) z := fun z hz =>
          ((hCA z hz).fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
        -- concavity of exp(-f)
        have hA : ∀ x ∈ interior X, ∀ y ∈ interior X, y ≠ x →
            Real.exp (-f y) < Real.exp (-f x) * (1 - fderiv ℝ f x (y - x)) := by
          intro x hx y hy hxy
          set d := y - x with hd
          have hd0 : d ≠ 0 := sub_ne_zero.mpr hxy
          have hseg : ∀ t ∈ Set.Icc (0:ℝ) 1, x + t • d ∈ interior X := fun t ht =>
            hconv.add_smul_sub_mem hx hy ht
          have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ => x + s • d) d t := by
            intro t
            simpa using ((hasDerivAt_id t).smul_const d).const_add x
          -- derivative of φ
          have hφ' : ∀ t : ℝ, x + t • d ∈ interior X →
              HasDerivAt (fun s : ℝ => -Real.exp (-f (x + s • d)))
                (Real.exp (-f (x + t • d)) * fderiv ℝ f (x + t • d) d) t := by
            intro t ht
            have h1 : HasDerivAt (fun s : ℝ => f (x + s • d)) (fderiv ℝ f (x + t • d) d) t :=
              (hD1 _ ht).hasFDerivAt.comp_hasDerivAt t (hline t)
            have h2 := (h1.neg.exp).neg
            have e : (fun s : ℝ => -Real.exp (-f (x + s • d))) =
                (-fun x_1 => Real.exp ((-fun s => f (x + s • d)) x_1)) := by funext s; simp
            rw [e]; exact h2.congr_deriv (by simp)
          have hψ' : ∀ t : ℝ, x + t • d ∈ interior X →
              HasDerivAt (fun s : ℝ => Real.exp (-f (x + s • d)) * fderiv ℝ f (x + s • d) d)
                (Real.exp (-f (x + t • d)) * (fderiv ℝ (fderiv ℝ f) (x + t • d) d d
                  - (fderiv ℝ f (x + t • d) d) ^ 2)) t := by
            intro t ht
            have h1 : HasDerivAt (fun s : ℝ => f (x + s • d)) (fderiv ℝ f (x + t • d) d) t :=
              (hD1 _ ht).hasFDerivAt.comp_hasDerivAt t (hline t)
            have h3 : HasDerivAt (fun s : ℝ => fderiv ℝ f (x + s • d))
                (fderiv ℝ (fderiv ℝ f) (x + t • d) d) t :=
              (hD2 _ ht).hasFDerivAt.comp_hasDerivAt t (hline t)
            have h4 := h3.clm_apply (hasDerivAt_const t d)
            have h5 := (h1.neg.exp).mul h4
            have e : (fun s : ℝ => Real.exp (-f (x + s • d)) * fderiv ℝ f (x + s • d) d) =
                ((fun x_1 => Real.exp ((-fun s => f (x + s • d)) x_1)) * fun y => (fderiv ℝ f (x + y • d)) d) := by
              funext s; simp
            rw [e]; exact h5.congr_deriv (by simp; ring)
          have hconvφ : StrictConvexOn ℝ (Set.Icc (0:ℝ) 1)
              (fun s : ℝ => -Real.exp (-f (x + s • d))) := by
            apply strictConvexOn_of_deriv2_pos (convex_Icc 0 1)
            · intro t ht
              exact (hφ' t (hseg t ht)).continuousAt.continuousWithinAt
            · intro t ht
              rw [interior_Icc] at ht
              have htI : x + t • d ∈ interior X := hseg t (Set.Ioo_subset_Icc_self ht)
              have hev : deriv (fun s : ℝ => -Real.exp (-f (x + s • d))) =ᶠ[nhds t]
                  (fun s : ℝ => Real.exp (-f (x + s • d)) * fderiv ℝ f (x + s • d) d) := by
                have hmem : ∀ᶠ s in nhds t, x + s • d ∈ interior X :=
                  ((hline t).continuousAt.preimage_mem_nhds (hopen.mem_nhds htI))
                filter_upwards [hmem] with s hs
                exact (hφ' s hs).deriv
              rw [Function.iterate_succ_apply, Function.iterate_one, hev.deriv_eq,
                (hψ' t htI).deriv]
              apply mul_pos (Real.exp_pos _)
              have := hP1 _ htI d hd0
              simp only [dk, iteratedFDeriv_two_apply, iteratedFDeriv_one_apply] at this
              exact this
          have key := hconvφ.deriv_lt_slope (x := 0) (y := 1) (by simp) (by simp) one_pos
            (hφ' 0 (by simpa using hx)).differentiableAt
          rw [(hφ' 0 (by simpa using hx)).deriv, slope_def_field] at key
          simp only [zero_smul, add_zero, one_smul, sub_zero, div_one, hd, add_sub_cancel] at key
          nlinarith [Real.exp_pos (-f x)]
        have hgr : ∀ x u : EuclideanSpace ℝ (Fin n), inner ℝ (gradient f x) u = fderiv ℝ f x u := by
          intro x u
          simp [gradient, InnerProductSpace.toDual_symm_apply]
        have hgr' : ∀ x u : EuclideanSpace ℝ (Fin n), inner ℝ u (gradient f x) = fderiv ℝ f x u := by
          intro x u; rw [real_inner_comm]; exact hgr x u
        have hPinner : ∀ x y : EuclideanSpace ℝ (Fin n),
            inner ℝ y (projGrad f x) = -(1 + fderiv ℝ f x x)⁻¹ * fderiv ℝ f x y := by
          intro x y
          simp only [projGrad, inner_smul_right, hgr', hgr]
        have hq : ∀ (p x0 : EuclideanSpace ℝ (Fin n)), x0 ∈ interior X → 0 < 1 + inner ℝ x0 p →
            HasFDerivAt (qfun f p) (fderiv ℝ f x0 + (1 + inner ℝ x0 p)⁻¹ • innerSL ℝ p) x0 := by
          intro p x0 hx0 hm
          have hL : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => 1 + inner ℝ x p) (innerSL ℝ p) x0 := by
            have := ((innerSL ℝ p).hasFDerivAt (x := x0)).const_add 1
            refine this.congr_of_eventuallyEq ?_
            filter_upwards with x
            simp [real_inner_comm]
          exact (hD1 x0 hx0).hasFDerivAt.add (hL.log hm.ne')
        have part1 : Set.BijOn (projGrad f) (admissibleSet X f) (dualDomain X f) := by
          refine ⟨?_, ?_, ?_⟩
          · intro x ⟨hx, hl⟩
            rw [hgr] at hl
            have hpos : ∀ y ∈ interior X, 0 < 1 + inner ℝ y (projGrad f x) := by
              intro y hy
              rw [hPinner]
              by_cases hyx : y = x
              · subst hyx
                have : 1 + -(1 + fderiv ℝ f y y)⁻¹ * fderiv ℝ f y y = (1 + fderiv ℝ f y y)⁻¹ := by
                  field_simp; ring
                rw [this]; positivity
              · have h := hA x hx y hy hyx
                rw [map_sub] at h
                have h2 : 0 < 1 - (fderiv ℝ f x y - fderiv ℝ f x x) := by
                  by_contra hc
                  push_neg at hc
                  nlinarith [Real.exp_pos (-f y), Real.exp_pos (-f x)]
                have : 1 + -(1 + fderiv ℝ f x x)⁻¹ * fderiv ℝ f x y =
                    (1 + fderiv ℝ f x x)⁻¹ * (1 - (fderiv ℝ f x y - fderiv ℝ f x x)) := by
                  field_simp; ring
                rw [this]; positivity
            refine ⟨hpos, x, hx, ?_⟩
            rw [(hq _ x hx (hpos x hx)).fderiv]
            ext u
            simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
              ContinuousLinearMap.zero_apply, smul_eq_mul]
            rw [real_inner_comm u (projGrad f x), hPinner, hPinner]
            have hℓ : (1 + fderiv ℝ f x x) ≠ 0 := hl.ne'
            have : 1 + -(1 + fderiv ℝ f x x)⁻¹ * fderiv ℝ f x x = (1 + fderiv ℝ f x x)⁻¹ := by
              field_simp; ring
            rw [this, inv_inv]
            field_simp
            ring
          · intro x1 ⟨hx1, hl1⟩ x2 ⟨hx2, hl2⟩ heq
            by_contra hne
            rw [hgr] at hl1 hl2
            set p := projGrad f x1 with hp
            have e1 := hPinner x1
            have e2 := hPinner x2
            rw [← heq] at e2
            have hA1 := hA x1 hx1 x2 hx2 (Ne.symm hne)
            have hA2 := hA x2 hx2 x1 hx1 hne
            rw [map_sub] at hA1 hA2
            set ℓ1 := 1 + fderiv ℝ f x1 x1
            set ℓ2 := 1 + fderiv ℝ f x2 x2
            have m11 := e1 x1
            have m12 := e1 x2
            have m21 := e2 x1
            have m22 := e2 x2
            -- m-values
            have k1 : 1 - (fderiv ℝ f x1 x2 - fderiv ℝ f x1 x1) = ℓ1 * (1 + inner ℝ x2 p) := by
              rw [m12]; field_simp; ring
            have k2 : 1 - (fderiv ℝ f x2 x1 - fderiv ℝ f x2 x2) = ℓ2 * (1 + inner ℝ x1 p) := by
              rw [m21]; field_simp; ring
            have k3 : ℓ1 * (1 + inner ℝ x1 p) = 1 := by rw [m11]; field_simp; ring
            have k4 : ℓ2 * (1 + inner ℝ x2 p) = 1 := by rw [m22]; field_simp; ring
            rw [k1] at hA1
            rw [k2] at hA2
            have ea := Real.exp_pos (-f x1)
            have eb := Real.exp_pos (-f x2)
            have hm1 : 0 < 1 + inner ℝ x1 p := by
              have : 0 < ℓ1 * (1 + inner ℝ x1 p) := by rw [k3]; norm_num
              exact pos_of_mul_pos_right this hl1.le
            have hm2 : 0 < 1 + inner ℝ x2 p := by
              have : 0 < ℓ2 * (1 + inner ℝ x2 p) := by rw [k4]; norm_num
              exact pos_of_mul_pos_right this hl2.le
            have := mul_lt_mul_of_pos_right hA1 (mul_pos hl2 hm1)
            have : Real.exp (-f x1) * (ℓ1 * (1 + inner ℝ x2 p)) * (ℓ2 * (1 + inner ℝ x1 p))
                = Real.exp (-f x1) := by
              calc _ = Real.exp (-f x1) * (ℓ1 * (1 + inner ℝ x1 p)) * (ℓ2 * (1 + inner ℝ x2 p)) := by ring
                _ = _ := by rw [k3, k4]; ring
            linarith
          · intro p ⟨hp1, x0, hx0, hcrit⟩
            have hm := hp1 x0 hx0
            rw [(hq p x0 hx0 hm).fderiv] at hcrit
            have hD : ∀ u, fderiv ℝ f x0 u = -(1 + inner ℝ x0 p)⁻¹ * inner ℝ p u := by
              intro u
              have := congrArg (fun L => L u) hcrit
              simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, innerSL_apply_apply,
                ContinuousLinearMap.zero_apply, smul_eq_mul] at this
              linarith
            have hg : gradient f x0 = -(1 + inner ℝ x0 p)⁻¹ • p := by
              apply ext_inner_right ℝ
              intro u
              rw [hgr, hD, inner_smul_left]
              simp
            have hl : 1 + inner ℝ (gradient f x0) x0 = (1 + inner ℝ x0 p)⁻¹ := by
              rw [hg, inner_smul_left, real_inner_comm]
              have hm' : 1 + inner ℝ p x0 ≠ 0 := by rw [real_inner_comm]; exact hm.ne'
              simp
              field_simp
              ring
            refine ⟨x0, ⟨hx0, ?_⟩, ?_⟩
            · rw [hl]; positivity
            · simp only [projGrad]
              rw [hl, hg, inv_inv, smul_smul]
              field_simp
              simp
        have hfstarP : ∀ x ∈ admissibleSet X f,
            fstar X f (projGrad f x) = -f x + Real.log (1 + fderiv ℝ f x x) := by
          intro x ⟨hx, hl⟩
          rw [hgr] at hl
          have hℓ : (1 + fderiv ℝ f x x) ≠ 0 := hl.ne'
          have hmy : ∀ y : EuclideanSpace ℝ (Fin n),
              1 + inner ℝ y (projGrad f x) =
                (1 + fderiv ℝ f x x)⁻¹ * (1 - (fderiv ℝ f x y - fderiv ℝ f x x)) := by
            intro y; rw [hPinner]; field_simp; ring
          have hge : ∀ y ∈ interior X, f x - Real.log (1 + fderiv ℝ f x x) ≤
              qfun f (projGrad f x) y := by
            intro y hy
            have hE : Real.exp (-f y) ≤ Real.exp (-f x) * (1 - (fderiv ℝ f x y - fderiv ℝ f x x)) := by
              by_cases hyx : y = x
              · subst hyx; simp
              · have h := hA x hx y hy hyx
                rw [map_sub] at h; exact h.le
            have hm : 0 < 1 - (fderiv ℝ f x y - fderiv ℝ f x x) := by
              by_contra hc; push_neg at hc
              nlinarith [Real.exp_pos (-f y), Real.exp_pos (-f x)]
            have hlog := Real.log_le_log (Real.exp_pos _) hE
            rw [Real.log_mul (Real.exp_pos _).ne' hm.ne', Real.log_exp, Real.log_exp] at hlog
            simp only [qfun]
            rw [hmy y, Real.log_mul (inv_ne_zero hℓ) hm.ne', Real.log_inv]
            linarith
          have hval : qfun f (projGrad f x) x = f x - Real.log (1 + fderiv ℝ f x x) := by
            simp only [qfun]
            rw [hmy x, sub_self, sub_zero, mul_one, Real.log_inv]; ring
          haveI : Nonempty (interior X) := ⟨⟨x, hx⟩⟩
          have hbdd : BddBelow (Set.range fun y : interior X => qfun f (projGrad f x) y) :=
            ⟨_, by rintro _ ⟨y, rfl⟩; exact hge y y.2⟩
          have : (⨅ y : interior X, qfun f (projGrad f x) y) = f x - Real.log (1 + fderiv ℝ f x x) :=
            le_antisymm (hval ▸ ciInf_le hbdd ⟨x, hx⟩) (le_ciInf fun y => hge y y.2)
          simp only [fstar, this]; ring
        set b := EuclideanSpace.basisFun (Fin n) ℝ with hb
        have hgsum : gradient f = fun x => ∑ i, fderiv ℝ f x (b i) • b i := by
          funext x
          conv_lhs => rw [← b.sum_repr' (gradient f x)]
          simp only [hgr']
        have hgradD : ∀ x ∈ interior X, HasFDerivAt (gradient f)
            (∑ i, ((fderiv ℝ (fderiv ℝ f) x).flip (b i)).smulRight (b i)) x := by
          intro x hx
          rw [hgsum]
          apply HasFDerivAt.fun_sum
          intro i _
          have h1 := (hD2 x hx).hasFDerivAt.clm_apply (hasFDerivAt_const (b i) x)
          have h2 := h1.smul_const (b i)
          convert h2 using 1
          ext u
          simp
        have hgradDi : ∀ x ∈ interior X, ∀ u y : EuclideanSpace ℝ (Fin n),
            inner ℝ y (fderiv ℝ (gradient f) x u) = fderiv ℝ (fderiv ℝ f) x u y := by
          intro x hx u y
          rw [(hgradD x hx).fderiv]
          simp only [ContinuousLinearMap.coe_sum', Finset.sum_apply, ContinuousLinearMap.smulRight_apply,
            ContinuousLinearMap.flip_apply, inner_sum, inner_smul_right]
          conv_rhs => rw [← b.sum_repr' y]
          simp only [map_sum, map_smul, smul_eq_mul, real_inner_comm]
          exact Finset.sum_congr rfl fun i _ => mul_comm _ _
        have hℓfun : (fun x => 1 + inner ℝ (gradient f x) x) = fun x => 1 + fderiv ℝ f x x := by
          funext x; rw [hgr]
        have hℓD : ∀ x ∈ interior X, HasFDerivAt (fun x => 1 + fderiv ℝ f x x)
            (fderiv ℝ f x + (fderiv ℝ (fderiv ℝ f) x).flip x) x := by
          intro x hx
          have h1 := (hD2 x hx).hasFDerivAt.clm_apply (hasFDerivAt_id x)
          have h2 := h1.const_add 1
          refine h2.congr_fderiv ?_
          ext u; simp
        have hPD : ∀ x ∈ admissibleSet X f, HasFDerivAt (projGrad f)
            ((-(1 + fderiv ℝ f x x)⁻¹) • fderiv ℝ (gradient f) x +
              (((1 + fderiv ℝ f x x) ^ 2)⁻¹ •
                (fderiv ℝ f x + (fderiv ℝ (fderiv ℝ f) x).flip x)).smulRight (gradient f x)) x := by
          intro x ⟨hx, hl⟩
          rw [hgr] at hl
          have hinv := (hasDerivAt_inv hl.ne').comp_hasFDerivAt x (hℓD x hx)
          have hneg := hinv.neg
          have hs := hneg.smul (hgradD x hx).differentiableAt.hasFDerivAt
          have e : projGrad f = fun y => (-(1 + fderiv ℝ f y y)⁻¹) • gradient f y := by
            funext y; simp only [projGrad, hgr]
          rw [e]
          refine hs.congr_fderiv ?_
          ext u
          simp [smul_eq_mul]
          left; ring
        have hPdi : ∀ x ∈ admissibleSet X f, ∀ u y : EuclideanSpace ℝ (Fin n),
            inner ℝ y (fderiv ℝ (projGrad f) x u) =
              ((1 + fderiv ℝ f x x) ^ 2)⁻¹ * (fderiv ℝ f x u + fderiv ℝ (fderiv ℝ f) x u x) *
                fderiv ℝ f x y - (1 + fderiv ℝ f x x)⁻¹ * fderiv ℝ (fderiv ℝ f) x u y := by
          intro x hx u y
          rw [(hPD x hx).fderiv]
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.smulRight_apply, inner_add_right, inner_smul_right, hgradDi x hx.1, hgr',
            ContinuousLinearMap.flip_apply, smul_eq_mul]
          ring
        have hG : ∀ x ∈ interior X, ∀ u : EuclideanSpace ℝ (Fin n), u ≠ 0 →
            0 < fderiv ℝ (fderiv ℝ f) x u u - (fderiv ℝ f x u) ^ 2 := by
          intro x hx u hu
          have := hP1 x hx u hu
          simp only [dk, iteratedFDeriv_two_apply, iteratedFDeriv_one_apply] at this
          exact this
        have hDPinj : ∀ x ∈ admissibleSet X f, ∀ u, fderiv ℝ (projGrad f) x u = 0 → u = 0 := by
          intro x hx u hu
          by_contra hu0
          have hl : 0 < 1 + fderiv ℝ f x x := by have := hx.2; rwa [hgr] at this
          have hℓ := hl.ne'
          have hz : ∀ y, ((1 + fderiv ℝ f x x) ^ 2)⁻¹ * (fderiv ℝ f x u + fderiv ℝ (fderiv ℝ f) x u x) *
                fderiv ℝ f x y - (1 + fderiv ℝ f x x)⁻¹ * fderiv ℝ (fderiv ℝ f) x u y = 0 := by
            intro y; rw [← hPdi x hx u y, hu, inner_zero_right]
          have hzx := hz x
          have hzu := hz u
          have e1 : fderiv ℝ (fderiv ℝ f) x u x = fderiv ℝ f x u * fderiv ℝ f x x := by
            generalize fderiv ℝ (fderiv ℝ f) x u x = b at hzx ⊢
            generalize fderiv ℝ f x u = a at hzx ⊢
            generalize hc : fderiv ℝ f x x = c at hzx hℓ ⊢
            have hi : (1 + c) * (1 + c)⁻¹ = 1 := mul_inv_cancel₀ hℓ
            have : (1 + c) ^ 2 * (((1 + c) ^ 2)⁻¹ * (a + b) * c - (1 + c)⁻¹ * b) = 0 := by
              rw [hzx, mul_zero]
            have e : (1 + c) ^ 2 * (((1 + c) ^ 2)⁻¹ * (a + b) * c - (1 + c)⁻¹ * b) = a * c - b := by
              field_simp; ring
            linarith
          rw [e1] at hzu
          have e2 : fderiv ℝ (fderiv ℝ f) x u u = fderiv ℝ f x u * fderiv ℝ f x u := by
            generalize fderiv ℝ (fderiv ℝ f) x u u = b at hzu ⊢
            generalize fderiv ℝ f x u = a at hzu ⊢
            generalize hc : fderiv ℝ f x x = c at hzu hℓ ⊢
            have : (1 + c) ^ 2 * (((1 + c) ^ 2)⁻¹ * (a + a * c) * a - (1 + c)⁻¹ * b) = 0 := by
              rw [hzu, mul_zero]
            have e : (1 + c) ^ 2 * (((1 + c) ^ 2)⁻¹ * (a + a * c) * a - (1 + c)⁻¹ * b) =
                (1 + c) * (a * a - b) := by
              field_simp
            rw [e] at this
            have := (mul_eq_zero.mp this).resolve_left hℓ
            linarith
          have := hG x hx.1 u hu0
          nlinarith
        have hd2 : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) x u v, d2 g x u v = fderiv ℝ (fderiv ℝ g) x u v := by
          intro g x u v
          simp [d2, iteratedFDeriv_two_apply]
        have hPC : ∀ y ∈ admissibleSet X f, ContDiffAt ℝ 2 (projGrad f) y := by
          intro y hy
          have hl' : 1 + fderiv ℝ f y y ≠ 0 := by have := hy.2; rw [hgr] at this; exact this.ne'
          have h1 : ContDiffAt ℝ 2 (fderiv ℝ f) y := (hCA y hy.1).fderiv_right (m := 2) (by norm_num)
          have h2 : ContDiffAt ℝ 2 (gradient f) y := by
            have : gradient f = fun z => (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n))).symm
                (fderiv ℝ f z) := rfl
            rw [this]
            exact (InnerProductSpace.toDual ℝ _).symm.contDiff.contDiffAt.comp y h1
          have h3 : ContDiffAt ℝ 2 (fun z => 1 + fderiv ℝ f z z) y :=
            contDiffAt_const.add (h1.clm_apply contDiffAt_id)
          have e : projGrad f = fun z => (-(1 + fderiv ℝ f z z)⁻¹) • gradient f z := by
            funext z; simp only [projGrad, hgr]
          rw [e]
          exact ((h3.inv hl').neg).smul h2
        have hCLE : ∀ y ∈ admissibleSet X f, ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
            (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ (projGrad f) y := by
          intro y hy
          have hinj : (fderiv ℝ (projGrad f) y).ker = ⊥ := by
            rw [LinearMap.ker_eq_bot']; exact hDPinj y hy
          have hsurj : (fderiv ℝ (projGrad f) y).range = ⊤ := by
            rw [LinearMap.range_eq_top]
            have hinj' : Function.Injective ((fderiv ℝ (projGrad f) y).toLinearMap) := by
              rw [← LinearMap.ker_eq_bot]; exact hinj
            exact LinearMap.injective_iff_surjective.mp hinj'
          exact ⟨ContinuousLinearEquiv.ofBijective _ hinj hsurj, ContinuousLinearEquiv.coe_ofBijective _ _ _⟩
        have hadmOpen : IsOpen (admissibleSet X f) := by
          have : admissibleSet X f = interior X ∩ (fun y => 1 + fderiv ℝ f y y) ⁻¹' Set.Ioi 0 := by
            ext y; simp only [admissibleSet, hgr, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ioi,
              Set.mem_setOf_eq]
          rw [this]
          exact ContinuousOn.isOpen_inter_preimage
            (fun y hy => (hℓD y hy).continuousAt.continuousWithinAt) hopen isOpen_Ioi
        obtain ⟨F1, hF1⟩ : ∃ F1 : EuclideanSpace ℝ (Fin n) → (EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ),
          F1 = fun y => (-(1 + fderiv ℝ f y y)) • innerSL ℝ y := ⟨_, rfl⟩
        have hF1D : ∀ y ∈ interior X, ∀ u k : EuclideanSpace ℝ (Fin n),
            fderiv ℝ F1 y u k = -(1 + fderiv ℝ f y y) * inner ℝ u k
              - (fderiv ℝ f y u + fderiv ℝ (fderiv ℝ f) y u y) * inner ℝ y k := by
          intro y hy u k
          have h : HasFDerivAt (fun z => (-(1 + fderiv ℝ f z z)) • innerSL ℝ z) _ y :=
            (hℓD y hy).neg.smul (innerSL ℝ).hasFDerivAt (x := y)
          rw [hF1, h.fderiv]
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
            ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.neg_apply, innerSL_apply_apply,
            ContinuousLinearMap.flip_apply, smul_eq_mul, neg_add_rev, Pi.neg_apply, Pi.add_apply]
          rw [show ((innerSL ℝ) u) k = inner ℝ u k from rfl]
          ring
        -- local inverse data at an admissible point
        have hloc : ∀ x ∈ admissibleSet X f, ∃ Q : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n),
            ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
            (L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) = fderiv ℝ (projGrad f) x ∧
            Q (projGrad f x) = x ∧ HasFDerivAt Q (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) (projGrad f x) ∧
            ContDiffAt ℝ 2 Q (projGrad f x) ∧
            fderiv ℝ (fstar X f) =ᶠ[nhds (projGrad f x)] F1 ∘ Q ∧
            (∀ᶠ y in nhds x, Q (projGrad f y) = y) ∧ ∃ W : Set (EuclideanSpace ℝ (Fin n)), IsOpen W ∧
              projGrad f x ∈ W ∧ ∀ q ∈ W, Q q ∈ admissibleSet X f ∧ projGrad f (Q q) = q ∧
                HasFDerivAt (fstar X f) (F1 (Q q)) q := by
          intro x hx
          obtain ⟨L, hL⟩ := hCLE x hx
          have hDx : HasFDerivAt (projGrad f) (L : EuclideanSpace ℝ (Fin n) →L[ℝ] _) x := by
            rw [hL]; exact ((hPC x hx).differentiableAt (by norm_num)).hasFDerivAt
          obtain ⟨Φ, hΦc, hxs, hpt⟩ : ∃ Φ : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n))
              (EuclideanSpace ℝ (Fin n)), (Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) =
                projGrad f ∧ x ∈ Φ.source ∧ projGrad f x ∈ Φ.target :=
            ⟨_, rfl, (hPC x hx).mem_toOpenPartialHomeomorph_source hDx (by norm_num),
              (hPC x hx).image_mem_toOpenPartialHomeomorph_target hDx (by norm_num)⟩
          have hQx : Φ.symm (projGrad f x) = x := by rw [← hΦc]; exact Φ.left_inv hxs
          obtain ⟨W, hW⟩ : ∃ W : Set (EuclideanSpace ℝ (Fin n)),
              W = Φ.target ∩ Φ.symm ⁻¹' (admissibleSet X f ∩ Φ.source) := ⟨_, rfl⟩
          have hWo : IsOpen W := hW ▸ Φ.continuousOn_symm.isOpen_inter_preimage Φ.open_target
            (hadmOpen.inter Φ.open_source)
          have hpW : projGrad f x ∈ W := hW ▸ ⟨hpt, by rw [Set.mem_preimage, hQx]; exact ⟨hx, hxs⟩⟩
          have hQD : ∀ q ∈ W, ∃ Lq : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
              (Lq : EuclideanSpace ℝ (Fin n) →L[ℝ] _) = fderiv ℝ (projGrad f) (Φ.symm q) ∧
              HasFDerivAt Φ.symm (Lq.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) q := by
            intro q hq
            have hq' : q ∈ Φ.target ∩ Φ.symm ⁻¹' (admissibleSet X f ∩ Φ.source) := hW ▸ hq
            obtain ⟨Lq, hLq⟩ := hCLE _ hq'.2.1
            refine ⟨Lq, hLq, Φ.hasFDerivAt_symm hq'.1 ?_⟩
            rw [hLq, hΦc]
            exact ((hPC _ hq'.2.1).differentiableAt (by norm_num)).hasFDerivAt
          have hfsW : ∀ q ∈ W, fstar X f q = -f (Φ.symm q) + Real.log (1 + fderiv ℝ f (Φ.symm q) (Φ.symm q)) := by
            intro q hq
            have hq' : q ∈ Φ.target ∩ Φ.symm ⁻¹' (admissibleSet X f ∩ Φ.source) := hW ▸ hq
            have h1 : projGrad f (Φ.symm q) = q := by rw [← hΦc]; exact Φ.right_inv hq'.1
            rw [← hfstarP _ hq'.2.1, h1]
          have hderW : ∀ q ∈ W, DifferentiableAt ℝ (fstar X f) q ∧ fderiv ℝ (fstar X f) q = F1 (Φ.symm q) := by
            intro q hq
            have hq' : q ∈ Φ.target ∩ Φ.symm ⁻¹' (admissibleSet X f ∩ Φ.source) := hW ▸ hq
            obtain ⟨Lq, hLq, hQq⟩ := hQD q hq
            set y := Φ.symm q with hy
            have hyA : y ∈ admissibleSet X f := hq'.2.1
            have hly : 0 < 1 + fderiv ℝ f y y := by have := hyA.2; rwa [hgr] at this
            have hg : HasFDerivAt (fun z => -f z + Real.log (1 + fderiv ℝ f z z))
                (-fderiv ℝ f y + (1 + fderiv ℝ f y y)⁻¹ • (fderiv ℝ f y + (fderiv ℝ (fderiv ℝ f) y).flip y)) y :=
              (hD1 y hyA.1).hasFDerivAt.neg.add ((hℓD y hyA.1).log hly.ne')
            have hcomp := hg.comp q hQq
            have hev : fstar X f =ᶠ[nhds q] (fun z => -f z + Real.log (1 + fderiv ℝ f z z)) ∘ Φ.symm := by
              filter_upwards [hWo.mem_nhds hq] with r hr
              exact hfsW r hr
            refine ⟨hcomp.differentiableAt.congr_of_eventuallyEq hev, ?_⟩
            rw [hev.fderiv_eq]; refine hcomp.fderiv.trans ?_
            ext k
            obtain ⟨u, rfl⟩ : ∃ u, Lq u = k := ⟨Lq.symm k, by simp⟩
            have hLu : (Lq u) = fderiv ℝ (projGrad f) y u := by rw [← hLq]; rfl
            simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearEquiv.coe_coe,
              ContinuousLinearEquiv.symm_apply_apply]
            rw [hF1]
            simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul,
              ContinuousLinearMap.add_apply, ContinuousLinearMap.neg_apply, ContinuousLinearMap.flip_apply]
            rw [hLu, hPdi y hyA u y]
            have hℓ := hly.ne'
            field_simp
            ring
          refine ⟨Φ.symm, L, hL, hQx, ?_, ?_, ?_, ?_, ?_⟩
          · obtain ⟨Lq, hLq, hQq⟩ := hQD _ hpW
            have : Lq = L := by
              apply ContinuousLinearEquiv.coe_inj.mp
              rw [hLq, hL, hQx]
            rw [← this]; exact hQq
          · apply Φ.contDiffAt_symm hpt (f₀' := L)
            · rw [hQx, hΦc]; exact hDx
            · rw [hQx, hΦc]; exact hPC x hx
          · filter_upwards [hWo.mem_nhds hpW] with q hq
            exact (hderW q hq).2
          · have := Φ.eventually_left_inverse hxs
            rw [hΦc] at this; exact this
          · refine ⟨W, hWo, hpW, fun q hq => ?_⟩
            have hq' : q ∈ Φ.target ∩ Φ.symm ⁻¹' (admissibleSet X f ∩ Φ.source) := hW ▸ hq
            refine ⟨hq'.2.1, ?_, ?_⟩
            · rw [← hΦc]; exact Φ.right_inv hq'.1
            · rw [← (hderW q hq).2]; exact (hderW q hq).1.hasFDerivAt
        have hsym : ∀ y ∈ interior X, ∀ u v : EuclideanSpace ℝ (Fin n),
            fderiv ℝ (fderiv ℝ f) y u v = fderiv ℝ (fderiv ℝ f) y v u := by
          intro y hy u v
          exact ((hCA y hy).isSymmSndFDerivAt (by simp [minSmoothness]; norm_num)) u v
        have part2 : ∀ x ∈ admissibleSet X f, ∀ u v : EuclideanSpace ℝ (Fin n),
            affMetric (fstar X f) (projGrad f x)
                (fderiv ℝ (projGrad f) x u) (fderiv ℝ (projGrad f) x v)
              = affMetric f x u v := by
          intro x hx u v
          obtain ⟨Q, L, hL, hQx, hQD, hQC, hev, -, -⟩ := hloc x hx
          have hl : 0 < 1 + fderiv ℝ f x x := by have := hx.2; rwa [hgr] at this
          have hF1x : HasFDerivAt F1 (fderiv ℝ F1 x) x := by
            have h := (hℓD x hx.1).neg.smul (innerSL ℝ).hasFDerivAt (x := x)
            have hdd : DifferentiableAt ℝ F1 x := by rw [hF1]; exact h.differentiableAt
            exact hdd.hasFDerivAt
          have h2 : fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f x) =
              (fderiv ℝ F1 x).comp (L.symm : EuclideanSpace ℝ (Fin n) →L[ℝ] _) := by
            rw [hev.fderiv_eq]
            have hF1x' : HasFDerivAt F1 (fderiv ℝ F1 x) (Q (projGrad f x)) := by rw [hQx]; exact hF1x
            have := hF1x'.comp (projGrad f x) hQD
            exact this.fderiv
          have h1 : fderiv ℝ (fstar X f) (projGrad f x) = F1 x := by
            rw [hev.eq_of_nhds]; simp [hQx]
          have hLu : ∀ w, L.symm (fderiv ℝ (projGrad f) x w) = w := by
            intro w; rw [← hL]; simp
          simp only [affMetric, hd2, h2, h1, ContinuousLinearMap.coe_comp', Function.comp_apply,
            ContinuousLinearEquiv.coe_coe, hLu, hF1D x hx.1]
          simp only [hF1, ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
          rw [hPdi x hx v u, hPdi x hx u x, hPdi x hx v x, hsym x hx.1 v u]
          have hℓ := hl.ne'
          field_simp
          ring
        have hpart3 : ∀ p ∈ dualDomain X f, ∀ h : EuclideanSpace ℝ (Fin n), h ≠ 0 →
            0 < affMetric (fstar X f) p h h := by
          intro p hp h hh
          obtain ⟨x, hx, rfl⟩ := part1.surjOn hp
          have hsurj : Function.Surjective (fderiv ℝ (projGrad f) x) := by
            have hinj : Function.Injective ((fderiv ℝ (projGrad f) x).toLinearMap) := by
              rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
              exact hDPinj x hx
            exact LinearMap.injective_iff_surjective.mp hinj
          obtain ⟨u, rfl⟩ := hsurj h
          have hu : u ≠ 0 := by rintro rfl; exact hh (map_zero _)
          rw [part2 x hx u u]
          simp only [affMetric, hd2]
          have := hG x hx.1 u hu
          nlinarith
        have hdk1 : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) y k, dk 1 g y k = fderiv ℝ g y k := by
          intro g y k; simp only [dk]; rw [iteratedFDeriv_one_apply]
        have hdk2 : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) y k,
            dk 2 g y k = fderiv ℝ (fderiv ℝ g) y k k := by
          intro g y k; simp only [dk]; rw [iteratedFDeriv_two_apply]
        have hdk3 : ∀ (g : EuclideanSpace ℝ (Fin n) → ℝ) y k,
            dk 3 g y k = fderiv ℝ (fderiv ℝ (fderiv ℝ g)) y k k k := by
          intro g y k; simp only [dk]; rw [iteratedFDeriv_succ_apply_right, iteratedFDeriv_two_apply]; rfl
        have hℓC : ∀ y ∈ interior X, ContDiffAt ℝ 2 (fun z => 1 + fderiv ℝ f z z) y := fun y hy =>
          contDiffAt_const.add (((hCA y hy).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_id)
        have hF1C : ∀ y ∈ interior X, ContDiffAt ℝ 2 F1 y := by
          intro y hy; rw [hF1]
          exact ((hℓC y hy).neg).smul ((innerSL ℝ).contDiff.contDiffAt)
        have hDopen : IsOpen (dualDomain X f) := by
          rw [isOpen_iff_mem_nhds]; intro p hp
          obtain ⟨x, hx, rfl⟩ := part1.surjOn hp
          obtain ⟨Q, L, -, -, -, -, -, -, W, hWo, hpW, hWprop⟩ := hloc x hx
          filter_upwards [hWo.mem_nhds hpW] with q hq
          obtain ⟨h1, h2, -⟩ := hWprop q hq
          rw [← h2]; exact part1.mapsTo h1
        have hC3s : ∀ p ∈ dualDomain X f, ContDiffAt ℝ 3 (fstar X f) p := by
          intro p hp
          obtain ⟨x, hx, rfl⟩ := part1.surjOn hp
          obtain ⟨Q, L, -, hQx, -, hQC, -, -, W, hWo, hpW, hWprop⟩ := hloc x hx
          rw [show (3 : WithTop ℕ∞) = ((2 : ℕ) : WithTop ℕ∞) + 1 by norm_num, contDiffAt_succ_iff_hasFDerivAt]
          refine ⟨F1 ∘ Q, ⟨W, hWo.mem_nhds hpW, fun q hq => (hWprop q hq).2.2⟩, ?_⟩
          have : ContDiffAt ℝ 2 F1 (Q (projGrad f x)) := by rw [hQx]; exact hF1C x hx.1
          exact this.comp _ hQC
        have hCond1 : ProjCond1 (dualDomain X f) (fstar X f) := by
          intro p hp h hh
          have := hpart3 p hp h hh
          simp only [affMetric, hd2] at this
          rw [hdk2, hdk1, sq]; exact this
        have hcub : ∀ x ∈ admissibleSet X f, ∀ u : EuclideanSpace ℝ (Fin n),
            fderiv ℝ (fderiv ℝ (fderiv ℝ (fstar X f))) (projGrad f x) (fderiv ℝ (projGrad f) x u)
                (fderiv ℝ (projGrad f) x u) (fderiv ℝ (projGrad f) x u)
              - 6 * fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f x) (fderiv ℝ (projGrad f) x u)
                (fderiv ℝ (projGrad f) x u) * fderiv ℝ (fstar X f) (projGrad f x) (fderiv ℝ (projGrad f) x u)
              + 4 * (fderiv ℝ (fstar X f) (projGrad f x) (fderiv ℝ (projGrad f) x u)) ^ 3
            = -(fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x u u u - 6 * fderiv ℝ (fderiv ℝ f) x u u * fderiv ℝ f x u
                + 4 * (fderiv ℝ f x u) ^ 3) := by
          intro x hx u
          obtain ⟨Q, L, hL, hQx, hQD, hQC, hev, hQP, -⟩ := hloc x hx
          have hl : 0 < 1 + fderiv ℝ f x x := by have := hx.2; rwa [hgr] at this
          have hxi : x ∈ interior X := hx.1
          have hpD : projGrad f x ∈ dualDomain X f := part1.mapsTo hx
          have hPfd : HasFDerivAt (projGrad f) (fderiv ℝ (projGrad f) x) x :=
            ((hPC x hx).differentiableAt (by norm_num)).hasFDerivAt
          have hD2P : HasFDerivAt (fderiv ℝ (projGrad f)) (fderiv ℝ (fderiv ℝ (projGrad f)) x) x :=
            (((hPC x hx).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
          have hPc : ContinuousAt (projGrad f) x := hPfd.continuousAt
          have hadmN : admissibleSet X f ∈ nhds x := hadmOpen.mem_nhds hx
          have hS1 : (fun y => fderiv ℝ (fstar X f) (projGrad f y)) =ᶠ[nhds x] F1 := by
            filter_upwards [hPc.tendsto.eventually hev, hQP] with y h1 h2
            rw [h1]; simp only [Function.comp_apply, h2]
          have hS2 : ∀ᶠ y in nhds x, (fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f y)).comp
              (fderiv ℝ (projGrad f) y) = fderiv ℝ F1 y := by
            filter_upwards [hS1.fderiv (𝕜 := ℝ), hadmN] with y h1 hy
            rw [← h1]
            have hd1 : DifferentiableAt ℝ (fderiv ℝ (fstar X f)) (projGrad f y) :=
              ((hC3s _ (part1.mapsTo hy)).fderiv_right (m := 2) (by norm_num)).differentiableAt
                (by norm_num)
            exact (fderiv_comp (g := fderiv ℝ (fstar X f)) y hd1
              ((hPC y hy).differentiableAt (by norm_num))).symm
          have hd1x : fderiv ℝ (fstar X f) (projGrad f x) = F1 x := hS1.self_of_nhds
          have hd2x : ∀ k, fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f x)
              (fderiv ℝ (projGrad f) x u) k = fderiv ℝ F1 x u k := fun k => by
            rw [← hS2.self_of_nhds]; rfl
          have hsymS : ∀ a b, fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f x) a b =
              fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f x) b a := fun a b =>
            ((hC3s _ hpD).isSymmSndFDerivAt (by simp [minSmoothness]; norm_num)) a b
          have hD3 : HasFDerivAt (fderiv ℝ (fderiv ℝ (fstar X f)))
              (fderiv ℝ (fderiv ℝ (fderiv ℝ (fstar X f))) (projGrad f x)) (projGrad f x) :=
            ((((hC3s _ hpD).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
              (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
          have hA : HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f y))
              ((fderiv ℝ (fderiv ℝ (fderiv ℝ (fstar X f))) (projGrad f x)).comp
                (fderiv ℝ (projGrad f) x)) x := HasFDerivAt.comp (g := fderiv ℝ (fderiv ℝ (fstar X f))) (f := projGrad f) x hD3 hPfd
          have hB : HasFDerivAt (fun y => fderiv ℝ (projGrad f) y u) _ x :=
            hD2P.clm_apply (hasFDerivAt_const u x)
          have hAB := (hA.clm_apply hB).clm_apply (hasFDerivAt_const (fderiv ℝ (projGrad f) x u) x)
          have hf1 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x := (hD2 x hxi).hasFDerivAt
          have hf2 : HasFDerivAt (fderiv ℝ (fderiv ℝ f)) (fderiv ℝ (fderiv ℝ (fderiv ℝ f)) x) x :=
            ((((hCA x hxi).fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
              (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
          have e1 : HasFDerivAt (fun y => fderiv ℝ f y y) _ x := hf1.clm_apply (hasFDerivAt_id x)
          have e2 : HasFDerivAt (fun y => fderiv ℝ f y u) _ x := hf1.clm_apply (hasFDerivAt_const u x)
          have e3 : HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ f) y u y) _ x :=
            (hf2.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_id x)
          have e4 : ∀ k : EuclideanSpace ℝ (Fin n), HasFDerivAt (fun y => inner ℝ y k) (innerSL ℝ k) x := by
            intro k
            refine (innerSL ℝ k).hasFDerivAt.congr_of_eventuallyEq ?_
            filter_upwards with y
            simp [real_inner_comm]
          have e5 : ∀ k, HasFDerivAt (fun y => fderiv ℝ f y k) _ x := fun k =>
            hf1.clm_apply (hasFDerivAt_const k x)
          have e6 : ∀ k, HasFDerivAt (fun y => fderiv ℝ (fderiv ℝ f) y u k) _ x := fun k =>
            (hf2.clm_apply (hasFDerivAt_const u x)).clm_apply (hasFDerivAt_const k x)
          have hl1 := e1.const_add 1
          -- the φ identity
          have hR := (hl1.neg.mul_const (inner ℝ u (fderiv ℝ (projGrad f) x u))).sub
            ((e2.add e3).mul (e4 (fderiv ℝ (projGrad f) x u)))
          have hφeq : (fun y => fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f y) (fderiv ℝ (projGrad f) y u)
              (fderiv ℝ (projGrad f) x u)) =ᶠ[nhds x]
              (fun y => -(1 + fderiv ℝ f y y) * inner ℝ u (fderiv ℝ (projGrad f) x u)
                - (fderiv ℝ f y u + fderiv ℝ (fderiv ℝ f) y u y) * inner ℝ y (fderiv ℝ (projGrad f) x u)) := by
            filter_upwards [hS2, hopen.mem_nhds hxi] with y h1 hy
            rw [← hF1D y hy u, ← h1]; rfl
          have EqΦ := congrArg (fun T => T u) (hAB.unique (hR.congr_of_eventuallyEq hφeq))
          -- the z identities
          have hψ : ∀ k, HasFDerivAt (fun y => innerSL ℝ k (fderiv ℝ (projGrad f) y u)) _ x := fun k =>
            (innerSL ℝ k).hasFDerivAt.comp x hB
          have hψexp : ∀ k, HasFDerivAt (fun y => ((1 + fderiv ℝ f y y) ^ 2)⁻¹ *
              (fderiv ℝ f y u + fderiv ℝ (fderiv ℝ f) y u y) * fderiv ℝ f y k
              - (1 + fderiv ℝ f y y)⁻¹ * fderiv ℝ (fderiv ℝ f) y u k) _ x := fun k =>
            (((HasFDerivAt.mul ((hasDerivAt_inv (pow_ne_zero 2 hl.ne')).comp_hasFDerivAt x (hl1.pow 2))
              (e2.add e3))).mul (e5 k)).sub
              (HasFDerivAt.mul ((hasDerivAt_inv hl.ne').comp_hasFDerivAt x hl1) (e6 k))
          have hψeq : ∀ k, (fun y => innerSL ℝ k (fderiv ℝ (projGrad f) y u)) =ᶠ[nhds x]
              (fun y => ((1 + fderiv ℝ f y y) ^ 2)⁻¹ *
              (fderiv ℝ f y u + fderiv ℝ (fderiv ℝ f) y u y) * fderiv ℝ f y k
              - (1 + fderiv ℝ f y y)⁻¹ * fderiv ℝ (fderiv ℝ f) y u k) := by
            intro k
            filter_upwards [hadmN] with y hy
            rw [innerSL_apply_apply]; exact hPdi y hy u k
          have Equ := congrArg (fun T => T u) ((hψ u).unique ((hψexp u).congr_of_eventuallyEq (hψeq u)))
          have Eqx := congrArg (fun T => T u) ((hψ x).unique ((hψexp x).congr_of_eventuallyEq (hψeq x)))
          simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply,
            ContinuousLinearMap.coe_comp', Function.comp_apply, ContinuousLinearMap.flip_apply,
            ContinuousLinearMap.zero_apply, ContinuousLinearMap.smul_apply, ContinuousLinearMap.neg_apply,
            ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_zero, map_zero, smul_eq_mul,
            innerSL_apply_apply, zero_add, add_zero, Pi.add_apply, Pi.mul_apply, nsmul_eq_mul,
            show (2:ℕ) - 1 = 1 from rfl, pow_one] at EqΦ Equ Eqx
          have hS : fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f x)
              (fderiv ℝ (fderiv ℝ (projGrad f)) x u u) (fderiv ℝ (projGrad f) x u) =
              -(1 + fderiv ℝ f x x) * inner ℝ u (fderiv ℝ (fderiv ℝ (projGrad f)) x u u)
                - (fderiv ℝ f x u + fderiv ℝ (fderiv ℝ f) x u x) *
                  inner ℝ x (fderiv ℝ (fderiv ℝ (projGrad f)) x u u) := by
            rw [hsymS, hd2x, hF1D x hxi]
          have hd2' : fderiv ℝ (fderiv ℝ (fstar X f)) (projGrad f x)
              (fderiv ℝ (projGrad f) x u) (fderiv ℝ (projGrad f) x u) =
              -(1 + fderiv ℝ f x x) * inner ℝ u (fderiv ℝ (projGrad f) x u)
                - (fderiv ℝ f x u + fderiv ℝ (fderiv ℝ f) x u x) * inner ℝ x (fderiv ℝ (projGrad f) x u) := by
            rw [hd2x, hF1D x hxi]
          have hd1' : fderiv ℝ (fstar X f) (projGrad f x) (fderiv ℝ (projGrad f) x u) =
              -(1 + fderiv ℝ f x x) * inner ℝ x (fderiv ℝ (projGrad f) x u) := by
            rw [hd1x, hF1]
            simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, smul_eq_mul]
          rw [eq_sub_of_add_eq' EqΦ, hS, hd2', hd1', Equ, Eqx,
            real_inner_comm u (fderiv ℝ (projGrad f) x u), hPdi x hx u u, hPdi x hx u x]
          have hℓ := hl.ne'
          field_simp
          ring
        have hCond3 : ProjCond3 γ (dualDomain X f) (fstar X f) := by
          intro p hp h
          obtain ⟨x, hx, rfl⟩ := part1.surjOn hp
          have hsurj : Function.Surjective (fderiv ℝ (projGrad f) x) := by
            have hinj : Function.Injective ((fderiv ℝ (projGrad f) x).toLinearMap) := by
              rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
              exact hDPinj x hx
            exact LinearMap.injective_iff_surjective.mp hinj
          obtain ⟨u, rfl⟩ := hsurj h
          have hGe := part2 x hx u u
          simp only [affMetric, hd2] at hGe
          have hf3 := hP3 x hx.1 u
          rw [hdk3, hdk2, hdk1] at hf3
          rw [hdk3, hdk2, hdk1, hcub x hx u, abs_neg]
          rw [sq (fderiv ℝ (fstar X f) _ _), hGe, ← sq]
          exact hf3
        exact ⟨hDopen, fun p hp => (hC3s p hp).contDiffWithinAt, hCond1, hCond3⟩
