-- Prove2me | solution 1 for AlignmentUniformity.contrastive_limit_and_rate
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:51:20.857957+00:00
-- url     : https://prove2.me/submissions/969b60ce-0d81-4cfd-b0e7-bb1a72064dcb

import Mathlib
import Definitions.hex_b6.hex_fb.Def_AlignmentUniformity_Basic

open MeasureTheory Filter Topology

namespace AlignmentUniformity

theorem _root_.solution {n m : ℕ} (hm : 1 ≤ m) {τ : ℝ} (hτ : 0 < τ)
    (pdata : Measure (Vec n)) [IsProbabilityMeasure pdata]
    (ppos : Measure (Vec n × Vec n)) [IsProbabilityMeasure ppos] (hpos : IsPosPairLaw pdata ppos)
    (f : Vec n → Vec m) (hf : IsEncoder f) :
    Tendsto (fun M : ℕ => contrastiveLoss pdata ppos f τ M - Real.log M) atTop
        (𝓝 (alignTerm ppos f τ + uniformTerm pdata f τ)) ∧
      ∃ C : ℝ, ∀ M : ℕ, 1 ≤ M →
        |contrastiveLoss pdata ppos f τ M - Real.log M -
            (alignTerm ppos f τ + uniformTerm pdata f τ)| ≤ C / Real.sqrt M := by
  have marginal : ppos.map Prod.snd = pdata := by
    calc
      _ = (ppos.map Prod.swap).map Prod.fst := by
        rw [Measure.map_map measurable_fst measurable_swap]
        rfl
      _ = pdata := by rw [hpos.1, hpos.2]
  have logit (x y : Vec n) : |inner ℝ (f x) (f y)| ≤ 1 := by
    simpa [hf.2] using abs_real_inner_le_norm (f x) (f y)
  have log_identity (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (M : ℕ) (hM : 0 < M) :
      -Real.log (a / (a+b)) - Real.log M =
        -Real.log a + Real.log ((a+b)/M) := by
    rw [Real.log_div ha.ne' (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  let X (y x : Vec n) := Real.exp (inner ℝ (f x) (f y)/τ)
  let a := Real.exp (-1/τ)
  let b := Real.exp (1/τ)
  have bd (y x : Vec n) : X y x ∈ Set.Icc a b := by
    exact ⟨Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (logit x y)).1 hτ.le),
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (logit x y)).2 hτ.le)⟩
  have meas (y : Vec n) : Measurable (X y) := by
    unfold X
    exact ((hf.1.inner measurable_const).div_const τ).exp
  let Q (M : ℕ) := Measure.pi (fun _ : Fin M => pdata)
  let S (M : ℕ) (y : Vec n) : (Fin M → Vec n) → ℝ := ∑ i, fun z => X y (z i)
  have vb (M : ℕ) (y : Vec n) :
      ProbabilityTheory.variance (S M y) (Q M) ≤ (M:ℝ) * ((b-a)/2)^2 := by
    have hi := memLp_of_bounded (ae_of_all pdata (bd y)) (meas y).aestronglyMeasurable 2
    have hv := ProbabilityTheory.variance_sum_pi (fun _ : Fin M => hi)
    change ProbabilityTheory.variance (S M y) (Q M) = _ at hv
    rw [hv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ProbabilityTheory.variance_le_sq_of_bounded
      (ae_of_all pdata (bd y)) (meas y).aemeasurable) (Nat.cast_nonneg M)
  have lipschitz {x y : ℝ} (hx : a ≤ x) (hy : a ≤ y) :
      |Real.log x - Real.log y| ≤ |x-y|/a := by
    have ha : 0 < a := Real.exp_pos _
    have side (x y : ℝ) (h : a ≤ y) (hle : y ≤ x) :
        Real.log x - Real.log y ≤ (x-y)/a := by
      have yp := ha.trans_le h
      have xp := yp.trans_le hle
      rw [← Real.log_div xp.ne' yp.ne']
      calc
        _ ≤ x/y - 1 := Real.log_le_sub_one_of_pos (div_pos xp yp)
        _ = (x-y)/y := by field_simp
        _ ≤ _ := div_le_div_of_nonneg_left (sub_nonneg.mpr hle) ha h
    rcases le_total y x with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hy) h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact side x y hy h
    · rw [abs_sub_comm, abs_sub_comm x y]
      rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (ha.trans_le hx) h)),
        abs_of_nonneg (sub_nonneg.mpr h)]
      exact side y x hx h
  let U (y : Vec n) := ∫ x, X y x ∂pdata
  have intX (y : Vec n) := (memLp_of_bounded (ae_of_all pdata (bd y)) (meas y).aestronglyMeasurable 1).integrable (by simp)
  have ub (y : Vec n) : U y ∈ Set.Icc a b := by
    constructor
    · simpa [U] using integral_mono (integrable_const (μ := pdata) a) (intX y) (fun x => (bd y x).1)
    · simpa [U] using integral_mono (intX y) (integrable_const (μ := pdata) b) (fun x => (bd y x).2)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have sbd (M : ℕ) (y : Vec n) (z : Fin M → Vec n) :
      S M y z ∈ Set.Icc ((M:ℝ)*a) ((M:ℝ)*b) := by
    dsimp [S]
    simp only [Finset.sum_apply]
    constructor
    · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).1)
    · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).2)
  have sm (M : ℕ) (y : Vec n) : Measurable (S M y) := by
    change Measurable (fun z => S M y z)
    simp only [S, Finset.sum_apply]
    exact Finset.measurable_sum _ (fun i _ => (meas y).comp (measurable_pi_apply i))
  have avg (M : ℕ) (y : Vec n) : (∫ z, S M y z ∂(Q M)) = M * U y := by
    unfold S
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · have coord (i : Fin M) : (∫ z, X y (z i) ∂(Q M)) = U y := by
        have hm := measurePreserving_eval (fun _ : Fin M => pdata) i
        rw [← integral_map hm.measurable.aemeasurable (meas y).aestronglyMeasurable, hm.map_eq]
      simp [coord]
    · intro i _
      exact (measurePreserving_eval (fun _ : Fin M => pdata) i).integrable_comp_of_integrable (intX y)
  have fluct (M : ℕ) (y : Vec n) :
      (∫ z, |S M y z - M * U y| ∂(Q M)) ≤ Real.sqrt M * b := by
    let R (z : Fin M → Vec n) := |S M y z - M * U y|
    have rm : Measurable R := ((sm M y).sub_const _).abs
    have rbd : ∀ z, R z ∈ Set.Icc 0 (M*b) := by
      intro z
      have hl := (sbd M y z).1
      have hr := (sbd M y z).2
      have hu := ub y
      have m0 : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
      exact ⟨abs_nonneg _, abs_le.mpr ⟨by nlinarith [mul_nonneg m0 ha.le, mul_nonneg m0 (sub_nonneg.mpr hu.2)], by nlinarith [mul_nonneg m0 (ha.le.trans hu.1)]⟩⟩
    have hr := memLp_of_bounded (ae_of_all (Q M) rbd) rm.aestronglyMeasurable 2
    have h := ProbabilityTheory.variance_nonneg R (Q M)
    rw [ProbabilityTheory.variance_eq_sub hr] at h
    have h2 := vb M y
    rw [ProbabilityTheory.variance_eq_integral (sm M y).aemeasurable, avg] at h2
    simp only [Pi.pow_apply,R,sq_abs] at h
    have hm : 0 ≤ (M:ℝ) := Nat.cast_nonneg _
    have hab := (ub y).1.trans (ub y).2
    have hb2 : ((b-a)/2)^2 ≤ b^2 := by nlinarith [sq_nonneg (b-a), mul_nonneg ha.le (sub_nonneg.mpr hab), sq_nonneg b]
    have sq := Real.sq_sqrt hm
    have hh := mul_le_mul_of_nonneg_left hb2 hm
    have hh' : (Real.sqrt (M:ℝ)*b)^2 = (M:ℝ)*b^2 := by rw [mul_pow,sq]
    exact le_of_sq_le_sq (by linarith) (by positivity)
  have mU : Measurable U := by
    apply StronglyMeasurable.measurable
    apply StronglyMeasurable.integral_prod_right' (f := fun p : Vec n × Vec n => X p.1 p.2)
    exact (((hf.1.comp measurable_snd).inner (hf.1.comp measurable_fst)).div_const τ).exp.stronglyMeasurable
  let B (p : Vec n × Vec n) := -(inner ℝ (f p.1) (f p.2) / τ) + Real.log (U p.2)
  have normlog {u : ℝ} (hu : u ∈ Set.Icc a b) : |Real.log u| ≤ 1/τ := by
    have lo := Real.log_le_log ha hu.1
    have hi := Real.log_le_log (ha.trans_le hu.1) hu.2
    simp only [a,b,Real.log_exp] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_div] using lo, hi⟩
  have base : Integrable B ppos := by
    apply Integrable.of_bound (C := 2/τ)
    · exact ((((hf.1.comp measurable_fst).inner (hf.1.comp measurable_snd)).div_const τ).neg.add
        (mU.comp measurable_snd).log).aestronglyMeasurable
    · filter_upwards with p
      have hlo := logit p.1 p.2
      have hi := normlog (ub p.2)
      calc
        ‖B p‖ ≤ |-(inner ℝ (f p.1) (f p.2)/τ)| + |Real.log (U p.2)| := abs_add_le _ _
        _ ≤ 2/τ := by rw [abs_neg,abs_div,abs_of_pos hτ]; calc
          _ ≤ 1/τ + 1/τ := add_le_add (div_le_div_of_nonneg_right hlo hτ.le) hi
          _ = _ := by ring
  have evalB : ∫ p, B p ∂ppos = alignTerm ppos f τ + uniformTerm pdata f τ := by
    have hi : Integrable (fun p : Vec n × Vec n => inner ℝ (f p.1) (f p.2)) ppos :=
      Integrable.of_bound (((hf.1.comp measurable_fst).inner (hf.1.comp measurable_snd)).aestronglyMeasurable) 1
        (ae_of_all _ fun p => logit p.1 p.2)
    have hj : Integrable (fun p : Vec n × Vec n => Real.log (U p.2)) ppos :=
      Integrable.of_bound (mU.comp measurable_snd).log.aestronglyMeasurable (1/τ) (ae_of_all _ fun p => normlog (ub p.2))
    let J (p : Vec n × Vec n) := inner ℝ (f p.1) (f p.2)
    have h1 : Integrable (fun p => -(J p/τ)) ppos := (hi.div_const τ).neg
    have h2 : ∫ p : Vec n × Vec n, Real.log (U p.2) ∂ppos = uniformTerm pdata f τ := by
      rw [← integral_map (μ := ppos) (f := fun y => Real.log (U y)) measurable_snd.aemeasurable mU.log.aestronglyMeasurable, marginal]
      rfl
    change (∫ p, -(J p / τ) + Real.log (U p.2) ∂ppos) = _
    rw [integral_add h1 hj, integral_neg (fun p => J p/τ), integral_div τ J, h2]
    change -((∫ p, J p ∂ppos)/τ) + _ = -(1/τ)*(∫ p, J p ∂ppos) + _
    ring
  have rate (M : ℕ) (hM : 1 ≤ M) :
      |contrastiveLoss pdata ppos f τ M - Real.log M -
        (alignTerm ppos f τ + uniformTerm pdata f τ)| ≤ (2*b/a)/Real.sqrt M := by
    have m1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
    have m0 : 0 < (M:ℝ) := by linarith
    let Z (w : (Vec n × Vec n) × (Fin M → Vec n)) := (X w.1.2 w.1.1 + S M w.1.2 w.2)/M
    let D (w : (Vec n × Vec n) × (Fin M → Vec n)) := Real.log (Z w) - Real.log (U w.1.2)
    have zbd (p : Vec n × Vec n) (z : Fin M → Vec n) : Z (p,z) ∈ Set.Icc a (2*b) := by
      have hx := bd p.2 p.1
      have hs := sbd M p.2 z
      exact ⟨(le_div_iff₀ m0).mpr (by nlinarith [hx.1,hs.1]), (div_le_iff₀ m0).mpr (by nlinarith [hx.2,hs.2,mul_nonneg (sub_nonneg.mpr m1) hb.le])⟩
    have mz : Measurable Z := by
      unfold Z S X
      simp only [Finset.sum_apply]
      have mf := hf.1
      fun_prop
    have di : Integrable D (ppos.prod (Q M)) := by
      apply Integrable.of_bound (C := |Real.log a| + |Real.log (2*b)| + 1/τ)
      · exact (mz.log.sub (mU.comp (measurable_snd.comp measurable_fst)).log).aestronglyMeasurable
      · filter_upwards with w
        have hz := zbd w.1 w.2
        have hl := Real.log_le_log ha hz.1
        have hh := Real.log_le_log (ha.trans_le hz.1) hz.2
        have h := abs_sub (Real.log (Z w)) (Real.log (U w.1.2))
        change |Real.log (Z w) - Real.log (U w.1.2)| ≤ _
        exact h.trans (add_le_add (abs_le.mpr ⟨by linarith [neg_abs_le (Real.log a),abs_nonneg (Real.log (2*b))], by linarith [le_abs_self (Real.log (2*b)),abs_nonneg (Real.log a)]⟩) (normlog (ub _)))
    have ident : contrastiveLoss pdata ppos f τ M =
        (∫ p, B p ∂ppos) + Real.log M + ∫ w, D w ∂(ppos.prod (Q M)) := by
      unfold contrastiveLoss
      calc
        _ = ∫ w, (B w.1 + Real.log M) + D w ∂(ppos.prod (Q M)) := by
          apply integral_congr_ae
          filter_upwards with w
          have h := log_identity (X w.1.2 w.1.1) (S M w.1.2 w.2) (Real.exp_pos _)
            ((mul_nonneg m0.le ha.le).trans (sbd M _ _).1) M (by omega)
          simp only [X,Real.log_exp,S,Finset.sum_apply] at h
          dsimp [D,B,Z,X,S]
          simp only [Finset.sum_apply]
          linarith
        _ = _ := by
          have bi : Integrable (fun w : (Vec n × Vec n) × (Fin M → Vec n) => B w.1 + Real.log M) (ppos.prod (Q M)) :=
            (base.comp_fst (Q M)).add (integrable_const _)
          rw [integral_add bi di,
              integral_add (base.comp_fst (ν := Q M)) (integrable_const _)]
          simp [integral_fun_fst]
    rw [ident,evalB]
    rw [show ∀ x y z : ℝ, x+y+z-y-x=z by intros; ring]
    rw [integral_prod _ di]
    have rr := Real.sq_sqrt m0.le
    have rp := Real.sqrt_pos.mpr m0
    have r1 : 1 ≤ Real.sqrt (M:ℝ) := by nlinarith [Real.sqrt_nonneg (M:ℝ)]
    apply le_trans (le_of_eq (Real.norm_eq_abs _).symm)
    have hinner (p : Vec n × Vec n) :
        ‖∫ z, D (p,z) ∂(Q M)‖ ≤ (2*b/a)/Real.sqrt M := by
      let G (z : Fin M → Vec n) := (b + |S M p.2 z - M * U p.2|)/M/a
      have hg : Integrable (fun z => |S M p.2 z - M * U p.2|) (Q M) :=
        (((memLp_of_bounded (ae_of_all _ (sbd M p.2)) (sm M p.2).aestronglyMeasurable 1).integrable (by simp)).sub (integrable_const _)).abs
      have hgi : Integrable G (Q M) := (((integrable_const _).add hg).div_const _).div_const _
      calc
        _ ≤ ∫ z, ‖D (p,z)‖ ∂(Q M) := norm_integral_le_integral_norm _
        _ ≤ ∫ z, G z ∂(Q M) := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hgi
          filter_upwards with z
          apply (lipschitz (zbd p z).1 (ub p.2).1).trans
          apply div_le_div_of_nonneg_right _ ha.le
          have eq : Z (p,z) - U p.2 = (X p.2 p.1 + (S M p.2 z - M * U p.2))/M := by
            dsimp [Z]
            field_simp
            <;> ring
          rw [eq,abs_div,abs_of_pos m0]
          apply div_le_div_of_nonneg_right _ m0.le
          have hx : |X p.2 p.1| ≤ b := by rw [abs_of_pos (show 0 < X p.2 p.1 from Real.exp_pos _)]; exact (bd _ _).2
          exact (abs_add_le _ _).trans (add_le_add hx le_rfl)
        _ = (b + ∫ z, |S M p.2 z - M * U p.2| ∂(Q M))/M/a := by
          unfold G
          rw [integral_div,integral_div,integral_add (integrable_const _) hg]
          simp
        _ ≤ _ := by
          rw [div_le_div_iff₀ ha rp]
          have h := fluct M p.2
          calc
            _ ≤ ((b + Real.sqrt M*b)/M)*Real.sqrt M := by gcongr
            _ ≤ _ := by
              field_simp
              nlinarith [mul_nonneg (mul_nonneg hb.le rp.le) (sub_nonneg.mpr r1), congrArg (fun r : ℝ => r*b) rr]
    simpa using norm_integral_le_of_norm_le_const (ae_of_all ppos hinner)
  refine ⟨?_, 2*b/a, rate⟩
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    ((eventually_ge_atTop 1).mono fun M hM => rate M hM)
  exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)

end AlignmentUniformity
