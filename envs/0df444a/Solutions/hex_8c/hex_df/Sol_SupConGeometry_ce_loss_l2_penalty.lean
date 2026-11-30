-- Prove2me | solution 1 for SupConGeometry.ce_loss_l2_penalty
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:19:14.44895+00:00
-- url     : https://prove2.me/submissions/810d51a2-d0b8-44fe-956f-9f789b5b2dc9

import Mathlib
import Definitions.hex_65.hex_07.Def_SupConGeometry_Basic

open Finset

namespace SupConGeometry

theorem _root_.solution {N K h : ℕ} (hK : 2 ≤ K) (hKh : K ≤ h + 1) (hN : 0 < N)
    (ρ : ℝ) (hρ : 0 < ρ) (Z : Fin N → Rep h) (hZ : ∀ n, ‖Z n‖ ≤ ρ) (W : Fin K → Rep h)
    (Y : Fin N → Fin K) (hY : IsBalanced Y) (lam : ℝ) (hlam : 0 < lam) :
    Real.log (1 + ((K : ℝ) - 1) *
          Real.exp (-(ρ * ((K : ℝ) / ((K : ℝ) - 1)) * ceL2Radius K ρ lam))) +
        lam * (K : ℝ) * ceL2Radius K ρ lam ^ 2 ≤ ceLoss Z W Y + lam * frobNorm W ^ 2 ∧
    (ceLoss Z W Y + lam * frobNorm W ^ 2 =
        Real.log (1 + ((K : ℝ) - 1) *
            Real.exp (-(ρ * ((K : ℝ) / ((K : ℝ) - 1)) * ceL2Radius K ρ lam))) +
          lam * (K : ℝ) * ceL2Radius K ρ lam ^ 2 ↔
      ∃ ζ : Fin K → Rep h, (∀ n, Z n = ζ (Y n)) ∧ IsSphereInscribedRegularSimplex ζ ρ ∧
        ∀ y, W y = (ceL2Radius K ρ lam / ρ) • ζ y) := by
  classical
  have scalar {K : ℕ} (hK : 2 ≤ K) (ρ lam : ℝ) (hρ : 0 < ρ) (hlam : 0 < lam) :
      0 < ceL2Radius K ρ lam ∧
      2 * lam * ceL2Radius K ρ lam -
          ρ / (Real.exp ((K : ℝ) * ρ * ceL2Radius K ρ lam / ((K : ℝ) - 1)) + (K : ℝ) - 1) = 0 ∧
      (∀ x : ℝ, 2 * lam * x - ρ / (Real.exp ((K : ℝ) * ρ * x / ((K : ℝ) - 1)) + (K : ℝ) - 1) = 0 →
        x = ceL2Radius K ρ lam) ∧
      (∀ x : ℝ, x ≠ ceL2Radius K ρ lam →
        ceL2Profile K ρ lam (ceL2Radius K ρ lam) < ceL2Profile K ρ lam x) := by
    clear * - hK hρ hlam
    have hKr : (2 : ℝ) ≤ K := by exact_mod_cast hK
    have hK1 : (0 : ℝ) < (K : ℝ) - 1 := by linarith
    set g : ℝ → ℝ := fun x =>
      2 * lam * x - ρ / (Real.exp ((K : ℝ) * ρ * x / ((K : ℝ) - 1)) + (K : ℝ) - 1) with hg
    have hD : ∀ x : ℝ, 1 < Real.exp ((K : ℝ) * ρ * x / ((K : ℝ) - 1)) + (K : ℝ) - 1 := by
      intro x; have := Real.exp_pos ((K : ℝ) * ρ * x / ((K : ℝ) - 1)); linarith
    have hmono : StrictMono g := by
      intro x y hxy
      simp only [hg]
      have h1 : Real.exp ((K : ℝ) * ρ * x / ((K : ℝ) - 1)) <
          Real.exp ((K : ℝ) * ρ * y / ((K : ℝ) - 1)) := by
        apply Real.exp_lt_exp.2
        apply div_lt_div_of_pos_right _ hK1
        have : 0 < (K : ℝ) * ρ := by positivity
        exact mul_lt_mul_of_pos_left hxy this
      have h2 : ρ / (Real.exp ((K : ℝ) * ρ * y / ((K : ℝ) - 1)) + (K : ℝ) - 1) <
          ρ / (Real.exp ((K : ℝ) * ρ * x / ((K : ℝ) - 1)) + (K : ℝ) - 1) :=
        div_lt_div_of_pos_left hρ (by linarith only [hD x]) (by linarith only [h1])
      exact sub_lt_sub (mul_lt_mul_of_pos_left hxy (by positivity)) h2
    have hcont : Continuous g := by
      simp only [hg]
      exact (continuous_const.mul continuous_id).sub (continuous_const.div (by fun_prop)
        (fun x => by linarith [hD x]))
    have hg0 : g 0 < 0 := by
      simp only [hg]; simp
      have : (0 : ℝ) < 1 + (K : ℝ) - 1 := by linarith
      positivity
    have hg1 : 0 < g (ρ / (2 * lam)) := by
      simp only [hg]
      have hd := hD (ρ / (2 * lam))
      have : ρ / (Real.exp ((K : ℝ) * ρ * (ρ / (2 * lam)) / ((K : ℝ) - 1)) + (K : ℝ) - 1) < ρ :=
        div_lt_self hρ hd
      have e : 2 * lam * (ρ / (2 * lam)) = ρ := by field_simp
      rw [e]; linarith
    obtain ⟨r, ⟨hr0, -⟩, hr⟩ := intermediate_value_Ioo (by positivity : (0 : ℝ) ≤ ρ / (2 * lam))
      hcont.continuousOn ⟨hg0, hg1⟩
    have hR : ceL2Radius K ρ lam = r := by
      show sInf {x | g x = 0} = r
      rw [show {x | g x = 0} = {r} from Set.ext fun x =>
        ⟨fun hx => hmono.injective (hx.trans hr.symm), fun hx => by
          rw [Set.mem_singleton_iff] at hx; rw [hx]; exact hr⟩, csInf_singleton]
    rw [hR]
    refine ⟨hr0, hr, fun x hx => hmono.injective (hx.trans hr.symm), ?_⟩
    -- derivative of the profile
    have hf : ∀ x, HasDerivAt (ceL2Profile K ρ lam) (K * g x) x := by
      intro x
      have hu : HasDerivAt (fun x => 1 + ((K : ℝ) - 1) * Real.exp (-(ρ * ((K : ℝ) / ((K : ℝ) - 1)) * x)))
          (((K : ℝ) - 1) * (Real.exp (-(ρ * ((K : ℝ) / ((K : ℝ) - 1)) * x)) *
            (-(ρ * ((K : ℝ) / ((K : ℝ) - 1)) * 1)))) x :=
        ((((hasDerivAt_id x).const_mul (ρ * ((K : ℝ) / ((K : ℝ) - 1)))).neg).exp.const_mul
          ((K : ℝ) - 1)).const_add 1
      have hupos : 0 < 1 + ((K : ℝ) - 1) * Real.exp (-(ρ * ((K : ℝ) / ((K : ℝ) - 1)) * x)) := by
        positivity
      have hsq : HasDerivAt (fun x => lam * (K : ℝ) * x ^ 2) (lam * (K : ℝ) * (2 * x)) x := by
        have := ((hasDerivAt_id x).pow 2).const_mul (lam * (K : ℝ))
        refine this.congr_deriv ?_
        simp
      have := (hu.log hupos.ne').add hsq
      refine this.congr_deriv ?_
      simp only [hg]
      have e : -(ρ * ((K : ℝ) / ((K : ℝ) - 1)) * x) = -((K : ℝ) * ρ * x / ((K : ℝ) - 1)) := by
        field_simp
      rw [e, Real.exp_neg]
      have hE := Real.exp_pos ((K : ℝ) * ρ * x / ((K : ℝ) - 1))
      have hd := hD x
      field_simp
      ring
    have hfc : Continuous (ceL2Profile K ρ lam) :=
      continuous_iff_continuousAt.2 fun x => (hf x).continuousAt
    have hinc : StrictMonoOn (ceL2Profile K ρ lam) (Set.Ici r) := by
      refine strictMonoOn_of_deriv_pos (convex_Ici r) hfc.continuousOn fun x hx => ?_
      rw [interior_Ici] at hx
      rw [(hf x).deriv]
      have : g r < g x := hmono hx
      have hK0 : (0 : ℝ) < K := by linarith
      rw [hr] at this
      positivity
    have hdec : StrictAntiOn (ceL2Profile K ρ lam) (Set.Iic r) := by
      refine strictAntiOn_of_deriv_neg (convex_Iic r) hfc.continuousOn fun x hx => ?_
      rw [interior_Iic] at hx
      rw [(hf x).deriv]
      have : g x < g r := hmono hx
      have hK0 : (0 : ℝ) < K := by linarith
      rw [hr] at this
      exact mul_neg_of_pos_of_neg hK0 this
    intro x hx
    rcases lt_or_gt_of_ne hx with h | h
    · exact hdec (Set.mem_Iic.2 h.le) (Set.mem_Iic.2 le_rfl) h
    · exact hinc (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 h.le) h
  have ce :
  Real.log (1 + ((K : ℝ) - 1) *
          Real.exp (-(ρ * (Real.sqrt K / ((K : ℝ) - 1)) * frobNorm W))) ≤ ceLoss Z W Y ∧
      (W ≠ 0 →
        (ceLoss Z W Y = Real.log (1 + ((K : ℝ) - 1) *
            Real.exp (-(ρ * (Real.sqrt K / ((K : ℝ) - 1)) * frobNorm W))) ↔
          ∃ ζ : Fin K → Rep h, (∀ n, Z n = ζ (Y n)) ∧ IsSphereInscribedRegularSimplex ζ ρ ∧
            ∃ ρW : ℝ, 0 < ρW ∧ ∀ y, W y = (ρW / ρ) • ζ y)) := by
    clear scalar hlam lam
    classical
    have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
    have hk0 : (0:ℝ) < K := by linarith
    have hk1 : (0:ℝ) < K-1 := by linarith
    have hn : (0:ℝ) < N := by exact_mod_cast hN
    letI : Nonempty (Fin K) := ⟨⟨0, by omega⟩⟩
    have tangent (z : Fin K → ℝ) (k : Fin K) (t : ℝ) :
        let b := fun j : Fin K => if j = k then 0 else -t
        let D := 1 + ((K:ℝ)-1)*Real.exp (-t)
        let q := Real.exp (-t)/D
        let L := -Real.log (Real.exp (z k) / ∑ j, Real.exp (z j))
        let S := ∑ j, (z j - z k - b j)
        Real.log D + q*S ≤ L ∧
          (L = Real.log D + q*S ↔ ∀ j, z j - z k = b j) := by
      intro b D q L S
      let A := ∑ j, Real.exp (z j)
      have ha : 0 < A := Finset.sum_pos (fun _ _ => Real.exp_pos _) univ_nonempty
      have hd : 0 < D := by dsimp [D]; positivity
      have bd : ∑ j, Real.exp (b j) = D := by
        rw [← sum_erase_add _ _ (mem_univ k)]
        have hh : ∀ j ∈ univ.erase k, Real.exp (b j) = Real.exp (-t) :=
          fun j hj => by simp [b, ne_of_mem_erase hj]
        rw [sum_congr rfl hh]
        simp [D,b,card_erase_of_mem,Nat.cast_sub (by omega : 1 ≤ K),add_comm]
      let p := fun j => Real.exp (b j)/D
      have hp (j) : 0 < p j := div_pos (Real.exp_pos _) hd
      have ps : ∑ j, p j = 1 := by simp [p, ← sum_div, bd, hd.ne']
      have lval : L = Real.log A - z k := by
        change -Real.log (Real.exp _ / A) = _
        rw [Real.log_div (Real.exp_ne_zero _) ha.ne', Real.log_exp]; ring
      let u := fun j => z j - z k - b j - (L - Real.log D)
      have pe (j) : p j * Real.exp (u j) = Real.exp (z j)/A := by
        dsimp [p,u]; rw [lval]
        rw [show z j - z k - b j - (Real.log A - z k - Real.log D) =
          z j - b j + Real.log D - Real.log A by ring, Real.exp_sub, Real.exp_add,
          Real.exp_sub, Real.exp_log ha, Real.exp_log hd]
        field_simp
      have pm (j) : p j * (z j - z k - b j) = q * (z j - z k - b j) := by
        by_cases hj : j = k <;> simp [hj,p,b,q]
      let g := fun j => p j * (Real.exp (u j) - (u j + 1))
      have gp (j) : 0 ≤ g j := mul_nonneg (hp j).le (sub_nonneg.mpr (Real.add_one_le_exp _))
      have gs : ∑ j, g j = L - (Real.log D + q*S) := by
        simp only [g,mul_sub,mul_add,mul_one,sum_sub_distrib,sum_add_distrib,pe,
          ← sum_div,show (∑ j, Real.exp (z j)) = A from rfl,div_self ha.ne',ps]
        simp only [u,mul_sub]
        -- regroup the first three terms before distributing
        simp only [← mul_sub]
        change 1 - ((∑ j, p j * ((z j - z k - b j) - (L - Real.log D))) + 1) = _
        simp_rw [mul_sub (p _) (z _ - z k - b _) _,pm]
        rw [sum_sub_distrib, ← mul_sum, ← sum_mul, ps]
        dsimp [S]; ring
      have gg := Finset.sum_nonneg (s := univ) (fun j _ => gp j)
      rw [gs] at gg
      refine ⟨sub_nonneg.mp gg, ⟨?_, ?_⟩⟩
      · intro eq
        have gz := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => gp j)).mp
          (gs.trans (by linarith only [eq]))
        have uz (j) : u j = 0 := by
          by_contra hj
          have hh := Real.add_one_lt_exp hj
          exact (ne_of_gt (mul_pos (hp j) (sub_pos.mpr hh))) (gz j (mem_univ _))
        have ek := uz k
        simp [u,b] at ek
        intro j
        have ej := uz j
        dsimp [u] at ej
        linarith only [ej,ek]
      · intro eq
        have ss : S = 0 := by simp [S,eq]
        have aa : A = D * Real.exp (z k) := by
          rw [← bd, sum_mul]
          apply sum_congr rfl
          intro j _
          rw [← Real.exp_add, ← eq]; congr 1; ring
        rw [ss,lval,aa,Real.log_mul hd.ne' (Real.exp_ne_zero _),Real.log_exp]; ring
    by_cases wz : W = 0
    · subst W
      simp [ceLoss,ceInstanceLoss,frobNorm,Real.log_inv,hk0.ne',hn.ne',Real.log_div]
    have fs : (frobNorm W)^2 = ∑ j, ‖W j‖^2 :=
      Real.sq_sqrt (sum_nonneg fun j _ => sq_nonneg _)
    have fp : 0 < frobNorm W := by
      apply Real.sqrt_pos.2
      by_contra! hh
      have zz := (sum_eq_zero_iff_of_nonneg (s := univ) (fun (j : Fin K) _ => sq_nonneg ‖W j‖)).mp
        (le_antisymm hh (sum_nonneg fun _ _ => sq_nonneg _))
      apply wz
      funext j
      exact norm_eq_zero.mp (by simpa using zz j (mem_univ j))
    let r := frobNorm W / Real.sqrt K
    have sk := Real.sq_sqrt hk0.le
    have sp := Real.sqrt_pos.2 hk0
    have rp : 0 < r := div_pos fp sp
    have rs : (K:ℝ)*r^2 = ∑ j, ‖W j‖^2 := by
      rw [← fs, ← sk]; dsimp [r]; field_simp
    let a := r/ρ
    have ap : 0 < a := div_pos rp hρ
    have ar : a*ρ = r := div_mul_cancel₀ _ hρ.ne'
    let C := (K:ℝ)⁻¹ • ∑ y, W y
    have csum : (K:ℝ) • C = ∑ y, W y := by simp [C,smul_smul,hk0.ne']
    let v := fun y => W y - C
    have vs : ∑ y, ‖v y‖^2 = (K:ℝ)*(r^2 - ‖C‖^2) := by
      simp only [v,norm_sub_sq_real,sum_add_distrib,sum_sub_distrib,← mul_sum,← sum_inner,
        ← csum,real_inner_smul_left,real_inner_self_eq_norm_sq,sum_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul, ← rs]
      ring
    have balance (f : Fin K → ℝ) : ∑ n, f (Y n) = ((N:ℝ)/K) * ∑ y, f y := by
      rw [← sum_fiberwise univ Y, mul_sum]
      apply sum_congr rfl
      intro y _
      have hc : (K:ℝ)*(labelCount Y y : ℝ) = N := by exact_mod_cast hY y
      have hc' : (labelCount Y y : ℝ) = N/(K:ℝ) := (eq_div_iff hk0.ne').mpr (by linarith)
      calc
        _ = ∑ _n ∈ univ.filter (fun n => Y n = y), f y :=
          sum_congr rfl fun n hm => congrArg f (mem_filter.mp hm).2
        _ = _ := by rw [sum_const,nsmul_eq_mul]; exact congrArg (· * f y) hc'
    let x := fun n => inner ℝ (Z n) (v (Y n))
    let slack := fun n => r^2 - ‖a • Z n‖^2 + ‖a • Z n - v (Y n)‖^2
    have rad (n) : ‖a • Z n‖ ≤ r := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos ap,← ar]
      exact mul_le_mul_of_nonneg_left (hZ n) ap.le
    have rad2 (n) : ‖a • Z n‖^2 ≤ r^2 := pow_le_pow_left₀ (norm_nonneg _) (rad n) 2
    have posS (n) : 0 ≤ slack n := add_nonneg (sub_nonneg.mpr (rad2 n)) (sq_nonneg _)
    have calcS : ∑ n, slack n = 2*a*((N:ℝ)*ρ*r - ∑ n, x n) - N*‖C‖^2 := by
      have each (n) : slack n = r^2 - (2*a)*x n + ‖v (Y n)‖^2 := by
        simp only [slack,norm_sub_sq_real,real_inner_smul_left,x]; ring
      simp_rw [each]
      rw [sum_add_distrib,sum_sub_distrib,← mul_sum,balance (fun j => ‖v j‖^2),vs]
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
      field_simp
      linear_combination (2*(N:ℝ)*r)*ar.symm
    let H := (N:ℝ)*ρ*r - ∑ n, x n
    have sumpos := sum_nonneg (s := univ) (fun n _ => posS n)
    change ∑ n, slack n = 2*a*H - N*‖C‖^2 at calcS
    have Hpos : 0 ≤ H := by
      by_contra! hh
      linarith only [mul_neg_of_pos_of_neg (show 0 < 2*a by positivity) hh,
        mul_nonneg hn.le (sq_nonneg ‖C‖),calcS,sumpos]
    let t := ρ * (Real.sqrt K / ((K:ℝ)-1)) * frobNorm W
    let D := 1+((K:ℝ)-1)*Real.exp (-t)
    let q := Real.exp (-t)/D
    have qp : 0 < q := by dsimp [q,D]; positivity
    have tr : ((K:ℝ)-1)*t = K*ρ*r := by
      dsimp [t,r]; field_simp [hk1.ne',sp.ne']; first | exact sk | linear_combination sk
    let b := fun (n : Fin N) (j : Fin K) => if j = Y n then (0:ℝ) else -t
    let z := fun (n : Fin N) (j : Fin K) => inner ℝ (Z n) (W j)
    let S := fun n => ∑ j, (z n j - z n (Y n) - b n j)
    have ts (n) := tangent (z n) (Y n) t
    change ∀ n, Real.log D + q*S n ≤ ceInstanceLoss Z W Y n ∧
      (ceInstanceLoss Z W Y n = Real.log D + q*S n ↔ ∀ j, z n j - z n (Y n) = b n j) at ts
    have sumB (n) : ∑ j, b n j = -(((K:ℝ)-1)*t) := by
      rw [← sum_erase_add _ _ (mem_univ (Y n))]
      rw [sum_congr rfl (fun j hj => show b n j = -t by simp [b,ne_of_mem_erase hj])]
      simp [b,card_erase_of_mem,Nat.cast_sub (by omega : 1 ≤ K)]
    have sform (n) : S n = (K:ℝ)*(ρ*r - x n) := by
      simp only [S,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        sumB,tr,z,← inner_sum,← csum,real_inner_smul_right,x,v,inner_sub_right]
      ring
    have ss : ∑ n, S n = (K:ℝ)*H := by
      simp only [sform,← mul_sum,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,
        nsmul_eq_mul,H]; ring
    have sumL := sum_le_sum (s := univ) (fun n _ => (ts n).1)
    have sumT : ∑ n : Fin N, (Real.log D + q*S n) = N*Real.log D + q*(K*H) := by
      rw [sum_add_distrib,← mul_sum,ss]; simp
    have bound : Real.log D ≤ ceLoss Z W Y := by
      rw [ceLoss,one_div,← div_eq_inv_mul,le_div_iff₀ hn]
      rw [sumT] at sumL
      linarith only [sumL,mul_nonneg qp.le (mul_nonneg hk0.le Hpos)]
    refine ⟨bound, fun _ => ⟨?_,?_⟩⟩
    · intro eq
      change ceLoss Z W Y = Real.log D at eq
      rw [ceLoss,one_div,← div_eq_inv_mul,div_eq_iff hn.ne'] at eq
      have hz : H = 0 := by
        rw [sumT,eq] at sumL
        by_contra! ne
        have := mul_pos qp (mul_pos hk0 (lt_of_le_of_ne Hpos (Ne.symm ne)))
        linarith only [this,sumL]
      have cc : C = 0 := by
        rw [hz] at calcS
        by_contra nc
        have := mul_pos hn (sq_pos_of_pos (norm_pos_iff.mpr nc))
        linarith only [this,sumpos,calcS]
      have es := (sum_eq_zero_iff_of_nonneg (s := univ) (fun n _ => posS n)).mp
        (by simpa [hz,cc] using calcS)
      have align (n) : a • Z n = W (Y n) := by
        have e := es n (mem_univ _)
        have hsq : ‖a • Z n - v (Y n)‖^2 = 0 := by
          dsimp [slack] at e
          linarith only [sq_nonneg ‖a • Z n - v (Y n)‖,rad2 n,e]
        have he : a • Z n - v (Y n) = 0 := norm_eq_zero.mp (by simpa using hsq)
        simpa [v,cc] using sub_eq_zero.mp he
      have norms (n) : ‖Z n‖ = ρ := by
        have e := es n (mem_univ _)
        simp [slack,v,cc,align] at e
        have nr : ‖W (Y n)‖ = r := by nlinarith only [norm_nonneg (W (Y n)),e,rp]
        rw [← align,norm_smul,Real.norm_eq_abs,abs_of_pos ap,← ar] at nr
        exact mul_left_cancel₀ ap.ne' nr
      have sur (y) : ∃ n, Y n = y := by
        have cnt := hY y
        have c : 0 < labelCount Y y := by by_contra! hh; simp [Nat.eq_zero_of_le_zero hh] at cnt; omega
        obtain ⟨n,hm⟩ := card_pos.mp c
        exact ⟨n,(mem_filter.mp hm).2⟩
      choose i hi using sur
      let ζ := fun y => Z (i y)
      have wrep (y) : W y = a • ζ y := by simpa [ζ,hi] using (align (i y)).symm
      have zr (n) : Z n = ζ (Y n) := by
        have e := (align n).trans (wrep _)
        exact (smul_right_injective _ ap.ne') e
      have zsum : ∑ j, ζ j = 0 := by
        have hzero : a • ∑ j, ζ j = 0 := by
          simp_rw [Finset.smul_sum,← wrep,← csum,cc,smul_zero]
        exact (smul_eq_zero.mp hzero).resolve_left ap.ne'
      have sumEq : (∑ n, (Real.log D + q*S n)) = ∑ n, ceInstanceLoss Z W Y n := by
        rw [sumT,hz,eq]; ring
      have eL := (sum_eq_sum_iff_of_le (fun n (_ : n ∈ univ) => (ts n).1)).mp sumEq
      refine ⟨ζ,zr,⟨zsum,fun j => norms _,⟨ρ^2 - t/a,?_⟩⟩,r,rp,wrep⟩
      intro j l hj
      have e := (ts (i j)).2.mp (eL _ (mem_univ _)).symm l
      simp only [b,z,hi,if_neg (ne_of_gt hj),wrep,real_inner_smul_right] at e
      change a * inner ℝ (ζ j) (ζ l) - a * inner ℝ (ζ j) (ζ j) = -t at e
      rw [real_inner_self_eq_norm_sq,show ‖ζ j‖ = ρ from norms _] at e
      field_simp [ap.ne']; linarith only [e]
    · rintro ⟨ζ,zr,⟨zsum,zn,⟨d,dd⟩⟩,w,wp,wr⟩
      have off (j l : Fin K) (ne : l ≠ j) : inner ℝ (ζ j) (ζ l) = d := by
        rcases lt_or_gt_of_ne ne with hj|hj
        · rw [real_inner_comm]; exact dd _ _ hj
        · exact dd _ _ hj
      have gram (j : Fin K) : ((K:ℝ)-1)*d + ρ^2 = 0 := by
        have e : (∑ l, inner ℝ (ζ j) (ζ l)) = 0 := by rw [← inner_sum,zsum,inner_zero_right]
        rw [← sum_erase_add _ _ (mem_univ j),sum_congr rfl (fun l hl => off j l (ne_of_mem_erase hl))] at e
        simpa [card_erase_of_mem,Nat.cast_sub (by omega : 1 ≤ K),real_inner_self_eq_norm_sq,zn] using e
      have wa : 0 < w/ρ := div_pos wp hρ
      have wn (j) : ‖W j‖ = w := by rw [wr,norm_smul,Real.norm_eq_abs,abs_of_pos wa,zn,div_mul_cancel₀ _ hρ.ne']
      have re : r = w := by
        simp only [wn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at rs
        have hsq : r^2 = w^2 := mul_left_cancel₀ hk0.ne' rs
        exact (sq_eq_sq₀ rp.le wp.le).mp hsq
      have margin (n j) : z n j - z n (Y n) = b n j := by
        by_cases ne : j = Y n
        · simp [b,ne]
        simp only [z,zr,wr,real_inner_smul_right,b,if_neg ne,off _ _ ne,
          real_inner_self_eq_norm_sq,zn]
        have e := gram (Y n)
        have et : t = ((K:ℝ)*ρ*w)/(K-1) := (eq_div_iff hk1.ne').mpr (by rw [mul_comm,tr,re])
        rw [et, ← neg_div, eq_div_iff hk1.ne']
        calc
          _ = (w/ρ) * (((K:ℝ)-1)*d + ρ^2) - (K:ℝ)*ρ*w := by field_simp; ring
          _ = _ := by rw [e]; ring
      have eqL (n) : ceInstanceLoss Z W Y n = Real.log D := by
        have e := (ts n).2.mpr (margin n)
        have sn : S n = 0 := by simp [S,margin]
        simpa [sn] using e
      change ceLoss Z W Y = Real.log D
      simp [ceLoss,eqL,hn.ne']
  have hk : (2:ℝ) ≤ K := by exact_mod_cast hK
  have kp : (0:ℝ) < K := by linarith
  have dp : (0:ℝ) < K-1 := by linarith
  have sp := Real.sqrt_pos.2 kp
  have sk := Real.sq_sqrt kp.le
  have cap (u : ℝ) (hu : 0 ≤ u) :
      Real.sqrt (∑ _j : Fin K, u^2) = Real.sqrt K * u := by
    simp [Real.sqrt_mul kp.le, Real.sqrt_sq hu]
  have uniform (ζ : Fin K → Rep h) (hs : IsSphereInscribedRegularSimplex ζ ρ)
      (u : ℝ) (hu : 0 < u) (hw : ∀ j, W j = (u/ρ) • ζ j) :
      frobNorm W = Real.sqrt K * u := by
    have norms (j) : ‖W j‖ = u := by
      rw [hw, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hu hρ), hs.2.1,
        div_mul_cancel₀ _ hρ.ne']
    simpa only [frobNorm,norms] using cap u hu.le
  let r := ceL2Radius K ρ lam
  have opt := scalar hK ρ lam hρ hlam
  have rp : 0 < r := opt.1
  let x := frobNorm W / Real.sqrt K
  have fx : frobNorm W = Real.sqrt K * x := by
    dsimp [x]
    field_simp
  have pen : lam * frobNorm W ^ 2 = lam * (K:ℝ) * x^2 := by
    rw [fx,mul_pow,sk,mul_assoc]
  let L := fun t : ℝ => Real.log (1 + ((K:ℝ)-1) * Real.exp (-(ρ * ((K:ℝ)/((K:ℝ)-1)) * t)))
  have arg : ρ * (Real.sqrt K / ((K:ℝ)-1)) * frobNorm W =
      ρ * ((K:ℝ)/((K:ℝ)-1)) * x := by
    rw [fx]
    field_simp <;> first | exact sk | linear_combination ρ*x*sk | linear_combination x*sk | linear_combination ρ*sk
  rw [arg] at ce
  change L x ≤ ceLoss Z W Y ∧ _ at ce
  change ceL2Profile K ρ lam r ≤ _ ∧ (_ = ceL2Profile K ρ lam r ↔ _)
  have upper : ceL2Profile K ρ lam x ≤ ceLoss Z W Y + lam * frobNorm W ^ 2 := by
    rw [pen]
    exact add_le_add_left ce.1 _
  have lower : ceL2Profile K ρ lam r ≤ ceL2Profile K ρ lam x := by
    by_cases e : x = r
    · rw [e]
    exact (opt.2.2.2 x e).le
  have nz (e : x = r) : W ≠ 0 := by
    intro hz
    have z : frobNorm W = 0 := by simp [hz,frobNorm]
    exact (mul_pos sp rp).ne' ((e ▸ fx : frobNorm W = Real.sqrt K * r).symm.trans z)
  refine ⟨lower.trans upper, ?_, ?_⟩
  · intro eqn
    have e : x = r := by
      by_contra ne
      exact (opt.2.2.2 x ne).not_ge (upper.trans eqn.le)
    have ec : ceLoss Z W Y = L x := by
      rw [pen, ← e] at eqn
      exact add_right_cancel eqn
    obtain ⟨ζ,hz,hs,u,hu,hw⟩ := (ce.2 (nz e)).mp ec
    have ur : u = r := (mul_left_cancel₀ sp.ne' ((uniform ζ hs u hu hw).symm.trans fx)).trans e
    rw [ur] at hw
    exact ⟨ζ,hz,hs,hw⟩
  · rintro ⟨ζ,hz,hs,hw⟩
    have e : x = r := mul_left_cancel₀ sp.ne' (fx.symm.trans (uniform ζ hs r rp hw))
    have ec : ceLoss Z W Y = L x := (ce.2 (nz e)).mpr ⟨ζ,hz,hs,r,rp,hw⟩
    rw [ec,pen,e] <;> rfl

end SupConGeometry
