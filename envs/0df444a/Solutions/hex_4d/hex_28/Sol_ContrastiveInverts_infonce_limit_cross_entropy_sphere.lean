-- Prove2me | solution 1 for ContrastiveInverts.infonce_limit_cross_entropy_sphere
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:14:35.692132+00:00
-- url     : https://prove2.me/submissions/b96c686d-0c11-4483-9585-3f2774a22d82

import Mathlib
import Definitions.hex_21.hex_1f.Def_ContrastiveInverts_Basic

open MeasureTheory Filter Topology

namespace ContrastiveInverts

theorem _root_.solution {N K : ℕ} (hN : 0 < N) (hNK : N ≤ K)
    (τ κ r : ℝ) (hτ : 0 < τ) (hκ : 0 < κ) (hr : 0 < r)
    (X : Set (Vec K)) (g : Vec N → Vec K) (hgX : ∀ z ∈ Metric.sphere (0 : Vec N) 1, g z ∈ X)
    (hg_inj : Set.InjOn g (Metric.sphere (0 : Vec N) 1))
    (hg_diff : ∃ U : Set (Vec N), IsOpen U ∧ Metric.sphere (0 : Vec N) 1 ⊆ U ∧
      DifferentiableOn ℝ g U)
    (f : Vec K → Vec N) (hf : ∀ x ∈ X, f x ∈ Metric.sphere (0 : Vec N) r)
    (hmeas : Measurable (fun z : Sph N => f (g z))) :
    Tendsto (fun M : ℕ => infoNCE κ τ (f ∘ g) M - Real.log M + Real.log (sphereArea N)) atTop
      (𝓝 (sphCrossEntropy κ τ (f ∘ g))) := by
  have hn (z : Sph N) : ‖f (g z)‖ = r := by simpa using hf _ (hgX z z.property)
  have bound (z w : Sph N) : |inner ℝ (f (g z)) (f (g w))| ≤ r^2 := by
    simpa [hn, pow_two] using abs_real_inner_le_norm (f (g z)) (f (g w))
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : Nonempty (Sph N) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  letI : IsFiniteMeasure (sphereMeasure N) := by unfold sphereMeasure; infer_instance
  letI : (sphereMeasure N).IsOpenPosMeasure := by unfold sphereMeasure; infer_instance
  have mass := IsOpen.measure_pos (μ := sphereMeasure N) isOpen_univ Set.univ_nonempty
  letI : IsProbabilityMeasure (sphereUnif N) := ⟨by
    simp [sphereUnif, mass.ne', measure_ne_top]⟩
  let V (p : Sph N × Sph N) := Real.exp (κ * inner ℝ (p.1 : Vec N) (p.2 : Vec N))
  have mv : Continuous V := by unfold V; fun_prop
  have iv (z : Sph N) : Integrable (fun w => V (z,w)) (sphereMeasure N) :=
    (mv.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have cv (z : Sph N) : 0 < vmfConst N κ z := by
    change 0 < ∫ w, V (z,w) ∂sphereMeasure N
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) (iv z)]
    simpa [Function.support, V, (Real.exp_pos _).ne'] using mass
  have mc : Measurable (fun z : Sph N => vmfConst N κ z) :=
    mv.stronglyMeasurable.integral_prod_right'.measurable
  let d (p : Sph N × Sph N) := vmfCond N κ p.1 p.2
  have md : Measurable d := mv.measurable.div (mc.comp measurable_fst)
  have dp (p : Sph N × Sph N) : 0 ≤ d p := (div_pos (Real.exp_pos _) (cv p.1)).le
  have dnorm (z : Sph N) : ∫⁻ w, ENNReal.ofReal (d (z,w)) ∂sphereMeasure N = 1 := by
    change (∫⁻ w, ENNReal.ofReal (V (z,w) / vmfConst N κ z) ∂sphereMeasure N) = 1
    rw [← ofReal_integral_eq_lintegral_ofReal ((iv z).div_const (vmfConst N κ z)) (ae_of_all _ fun w => dp (z,w))]
    change ENNReal.ofReal (∫ w, V (z,w) / vmfConst N κ z ∂sphereMeasure N) = 1
    rw [integral_div, show (∫ w, V (z,w) ∂sphereMeasure N) = vmfConst N κ z from rfl,
      div_self (cv z).ne', ENNReal.ofReal_one]
  letI : IsProbabilityMeasure (sphPosPairLaw N κ) := ⟨by
    unfold sphPosPairLaw
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      lintegral_prod _ md.ennreal_ofReal.aemeasurable]
    simpa only [dnorm, lintegral_const, measure_univ, mul_one]⟩
  let F (z : Sph N) := f (g z)
  have mf : Measurable F := hmeas
  have log_identity (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (M : ℕ) (hM : 0 < M) :
      -Real.log (a / (a+b)) - Real.log M =
        -Real.log a + Real.log ((a+b)/M) := by
    rw [Real.log_div ha.ne' (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  let X (y x : Sph N) := Real.exp (inner ℝ (F y) (F x)/τ)
  let a := Real.exp (-(r^2)/τ)
  let b := Real.exp (r^2/τ)
  have bd (y x : Sph N) : X y x ∈ Set.Icc a b := by
    exact ⟨Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (bound y x)).1 hτ.le),
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (bound y x)).2 hτ.le)⟩
  have meas (y : Sph N) : Measurable (X y) := by
    unfold X
    exact ((measurable_const.inner mf).div_const τ).exp
  let Q (M : ℕ) := Measure.pi (fun _ : Fin M => (sphereUnif N))
  let S (M : ℕ) (y : Sph N) : (Fin M → Sph N) → ℝ := ∑ i, fun z => X y (z i)
  have vb (M : ℕ) (y : Sph N) :
      ProbabilityTheory.variance (S M y) (Q M) ≤ (M:ℝ) * ((b-a)/2)^2 := by
    have hi := memLp_of_bounded (ae_of_all (sphereUnif N) (bd y)) (meas y).aestronglyMeasurable 2
    have hv := ProbabilityTheory.variance_sum_pi (fun _ : Fin M => hi)
    change ProbabilityTheory.variance (S M y) (Q M) = _ at hv
    rw [hv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ProbabilityTheory.variance_le_sq_of_bounded
      (ae_of_all (sphereUnif N) (bd y)) (meas y).aemeasurable) (Nat.cast_nonneg M)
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
  let U (y : Sph N) := ∫ x, X y x ∂(sphereUnif N)
  have intX (y : Sph N) := (memLp_of_bounded (ae_of_all (sphereUnif N) (bd y)) (meas y).aestronglyMeasurable 1).integrable (by simp)
  have ub (y : Sph N) : U y ∈ Set.Icc a b := by
    constructor
    · simpa [U] using integral_mono (integrable_const (μ := (sphereUnif N)) a) (intX y) (fun x => (bd y x).1)
    · simpa [U] using integral_mono (intX y) (integrable_const (μ := (sphereUnif N)) b) (fun x => (bd y x).2)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have sbd (M : ℕ) (y : Sph N) (z : Fin M → Sph N) :
      S M y z ∈ Set.Icc ((M:ℝ)*a) ((M:ℝ)*b) := by
    dsimp [S]
    simp only [Finset.sum_apply]
    constructor
    · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).1)
    · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).2)
  have sm (M : ℕ) (y : Sph N) : Measurable (S M y) := by
    change Measurable (fun z => S M y z)
    simp only [S, Finset.sum_apply]
    exact Finset.measurable_sum _ (fun i _ => (meas y).comp (measurable_pi_apply i))
  have avg (M : ℕ) (y : Sph N) : (∫ z, S M y z ∂(Q M)) = M * U y := by
    unfold S
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · have coord (i : Fin M) : (∫ z, X y (z i) ∂(Q M)) = U y := by
        have hm := measurePreserving_eval (fun _ : Fin M => (sphereUnif N)) i
        rw [← integral_map hm.measurable.aemeasurable (meas y).aestronglyMeasurable, hm.map_eq]
      simp [coord]
    · intro i _
      exact (measurePreserving_eval (fun _ : Fin M => (sphereUnif N)) i).integrable_comp_of_integrable (intX y)
  have fluct (M : ℕ) (y : Sph N) :
      (∫ z, |S M y z - M * U y| ∂(Q M)) ≤ Real.sqrt M * b := by
    let R (z : Fin M → Sph N) := |S M y z - M * U y|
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
    apply StronglyMeasurable.integral_prod_right' (f := fun p : Sph N × Sph N => X p.1 p.2)
    exact (((mf.comp measurable_fst).inner (mf.comp measurable_snd)).div_const τ).exp.stronglyMeasurable
  let B (p : Sph N × Sph N) := -(inner ℝ (F p.1) (F p.2) / τ) + Real.log (U p.1)
  have normlog {u : ℝ} (hu : u ∈ Set.Icc a b) : |Real.log u| ≤ r^2/τ := by
    have lo := Real.log_le_log ha hu.1
    have hi := Real.log_le_log (ha.trans_le hu.1) hu.2
    simp only [a,b,Real.log_exp] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_div] using lo, hi⟩
  have base : Integrable B (sphPosPairLaw N κ) := by
    refine Integrable.of_bound ?_ (2*r^2/τ) ?_
    · exact ((((mf.comp measurable_fst).inner (mf.comp measurable_snd)).div_const τ).neg.add
        (mU.comp measurable_fst).log).aestronglyMeasurable
    · filter_upwards with p
      have hlo := bound p.1 p.2
      have hi := normlog (ub p.1)
      calc
        ‖B p‖ ≤ |-(inner ℝ (F p.1) (F p.2)/τ)| + |Real.log (U p.1)| := abs_add_le _ _
        _ ≤ 2*r^2/τ := by rw [abs_neg,abs_div,abs_of_pos hτ]; calc
          _ ≤ r^2/τ + r^2/τ := add_le_add (div_le_div_of_nonneg_right hlo hτ.le) hi
          _ = _ := by ring
  have rate (M : ℕ) (hM : 1 ≤ M) :
      |infoNCE κ τ (f ∘ g) M - Real.log M -
        (∫ p, B p ∂(sphPosPairLaw N κ))| ≤ (2*b/a)/Real.sqrt M := by
    have m1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
    have m0 : 0 < (M:ℝ) := by linarith
    let Z (w : (Sph N × Sph N) × (Fin M → Sph N)) := (X w.1.1 w.1.2 + S M w.1.1 w.2)/M
    let D (w : (Sph N × Sph N) × (Fin M → Sph N)) := Real.log (Z w) - Real.log (U w.1.1)
    have zbd (p : Sph N × Sph N) (z : Fin M → Sph N) : Z (p,z) ∈ Set.Icc a (2*b) := by
      have hx := bd p.1 p.2
      have hs := sbd M p.1 z
      exact ⟨(le_div_iff₀ m0).mpr (by nlinarith [hx.1,hs.1]), (div_le_iff₀ m0).mpr (by nlinarith [hx.2,hs.2,mul_nonneg (sub_nonneg.mpr m1) hb.le])⟩
    have mz : Measurable Z := by
      unfold Z S X
      simp only [Finset.sum_apply]
      fun_prop
    have di : Integrable D ((sphPosPairLaw N κ).prod (Q M)) := by
      refine Integrable.of_bound ?_ (|Real.log a| + |Real.log (2*b)| + r^2/τ) ?_
      · exact (mz.log.sub (mU.comp (measurable_fst.comp measurable_fst)).log).aestronglyMeasurable
      · filter_upwards with w
        have hz := zbd w.1 w.2
        have hl := Real.log_le_log ha hz.1
        have hh := Real.log_le_log (ha.trans_le hz.1) hz.2
        have h := abs_sub (Real.log (Z w)) (Real.log (U w.1.1))
        change |Real.log (Z w) - Real.log (U w.1.1)| ≤ _
        exact h.trans (add_le_add (abs_le.mpr ⟨by linarith [neg_abs_le (Real.log a),abs_nonneg (Real.log (2*b))], by linarith [le_abs_self (Real.log (2*b)),abs_nonneg (Real.log a)]⟩) (normlog (ub _)))
    have ident : infoNCE κ τ (f ∘ g) M =
        (∫ p, B p ∂(sphPosPairLaw N κ)) + Real.log M + ∫ w, D w ∂((sphPosPairLaw N κ).prod (Q M)) := by
      unfold infoNCE
      calc
        _ = ∫ w, (B w.1 + Real.log M) + D w ∂((sphPosPairLaw N κ).prod (Q M)) := by
          apply integral_congr_ae
          filter_upwards with w
          have h := log_identity (X w.1.1 w.1.2) (S M w.1.1 w.2) (Real.exp_pos _)
            ((mul_nonneg m0.le ha.le).trans (sbd M _ _).1) M (by omega)
          simp only [X,F,Real.log_exp,S,Finset.sum_apply] at h
          dsimp [D,B,Z,X,S,F,Function.comp_def]
          simp only [Finset.sum_apply]
          linarith
        _ = _ := by
          have bi : Integrable (fun w : (Sph N × Sph N) × (Fin M → Sph N) => B w.1 + Real.log M) ((sphPosPairLaw N κ).prod (Q M)) :=
            (base.comp_fst (Q M)).add (integrable_const _)
          rw [integral_add bi di,
              integral_add (base.comp_fst (ν := Q M)) (integrable_const _)]
          simp [integral_fun_fst]
    rw [ident]
    rw [show ∀ x y z : ℝ, x+y+z-y-x=z by intros; ring]
    rw [integral_prod _ di]
    have rr := Real.sq_sqrt m0.le
    have rp := Real.sqrt_pos.mpr m0
    have r1 : 1 ≤ Real.sqrt (M:ℝ) := by nlinarith [Real.sqrt_nonneg (M:ℝ)]
    apply le_trans (le_of_eq (Real.norm_eq_abs _).symm)
    have hinner (p : Sph N × Sph N) :
        ‖∫ z, D (p,z) ∂(Q M)‖ ≤ (2*b/a)/Real.sqrt M := by
      let G (z : Fin M → Sph N) := (b + |S M p.1 z - M * U p.1|)/M/a
      have hg : Integrable (fun z => |S M p.1 z - M * U p.1|) (Q M) :=
        (((memLp_of_bounded (ae_of_all _ (sbd M p.1)) (sm M p.1).aestronglyMeasurable 1).integrable (by simp)).sub (integrable_const _)).abs
      have hgi : Integrable G (Q M) := (((integrable_const _).add hg).div_const _).div_const _
      calc
        _ ≤ ∫ z, ‖D (p,z)‖ ∂(Q M) := norm_integral_le_integral_norm _
        _ ≤ ∫ z, G z ∂(Q M) := by
          apply integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) hgi
          filter_upwards with z
          apply (lipschitz (zbd p z).1 (ub p.1).1).trans
          apply div_le_div_of_nonneg_right _ ha.le
          have eq : Z (p,z) - U p.1 = (X p.1 p.2 + (S M p.1 z - M * U p.1))/M := by
            dsimp [Z]
            field_simp
            <;> ring
          rw [eq,abs_div,abs_of_pos m0]
          apply div_le_div_of_nonneg_right _ m0.le
          have hx : |X p.1 p.2| ≤ b := by rw [abs_of_pos (show 0 < X p.1 p.2 from Real.exp_pos _)]; exact (bd _ _).2
          exact (abs_add_le _ _).trans (add_le_add hx le_rfl)
        _ = (b + ∫ z, |S M p.1 z - M * U p.1| ∂(Q M))/M/a := by
          unfold G
          rw [integral_div,integral_div,integral_add (integrable_const _) hg]
          simp
        _ ≤ _ := by
          rw [div_le_div_iff₀ ha rp]
          have h := fluct M p.1
          calc
            _ ≤ ((b + Real.sqrt M*b)/M)*Real.sqrt M := by gcongr
            _ ≤ _ := by
              field_simp
              nlinarith [mul_nonneg (mul_nonneg hb.le rp.le) (sub_nonneg.mpr r1), congrArg (fun r : ℝ => r*b) rr]
    simpa using norm_integral_le_of_norm_le_const (ae_of_all (sphPosPairLaw N κ) hinner)
  have limB : Tendsto (fun M : ℕ => infoNCE κ τ (f ∘ g) M - Real.log M) atTop
      (𝓝 (∫ p, B p ∂sphPosPairLaw N κ)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun M hM => rate M hM)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have area : 0 < sphereArea N := ENNReal.toReal_pos mass.ne' (measure_ne_top _ _)
  have partition (z : Sph N) : sphModelConst τ (f ∘ g) z = sphereArea N * U z := by
    unfold U sphereUnif
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change _ = sphereArea N * ((sphereArea N)⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ area.ne', one_mul]
    apply integral_congr_ae
    filter_upwards with w
    exact congrArg (fun t : ℝ => Real.exp (t/τ)) (real_inner_comm (F z) (F w))
  let H (p : Sph N × Sph N) := B p + Real.log (sphereArea N)
  have ih : Integrable H (sphPosPairLaw N κ) := base.add (integrable_const _)
  have he (p : Sph N × Sph N) : H p = -Real.log (sphModelCond τ (f ∘ g) p.1 p.2) := by
    have up := ha.trans_le (ub p.1).1
    unfold sphModelCond
    rw [partition, Real.log_div (Real.exp_pos _).ne' (mul_pos area up).ne',
      Real.log_exp, Real.log_mul area.ne' up.ne']
    dsimp [H,B,F,Function.comp_def]
    rw [real_inner_comm (f (g p.2)) (f (g p.1))]
    ring
  let ρ := (sphereUnif N).prod (sphereMeasure N)
  have ft : ∀ᵐ p ∂ρ, ENNReal.ofReal (d p) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have iw := (integrable_withDensity_iff_integrable_smul' md.ennreal_ofReal ft).mp ih
  have idCE : (∫ p, B p ∂sphPosPairLaw N κ) + Real.log (sphereArea N) =
      sphCrossEntropy κ τ (f ∘ g) := by
    calc
      _ = ∫ p, H p ∂sphPosPairLaw N κ := by simp [H, integral_add base (integrable_const _)]
      _ = ∫ p, (ENNReal.ofReal (d p)).toReal • H p ∂ρ :=
        integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal ft H
      _ = _ := by
        rw [integral_prod _ iw]
        unfold sphCrossEntropy sphCondCrossEntropy
        apply integral_congr_ae
        filter_upwards with z
        apply integral_congr_ae
        filter_upwards with w
        rw [ENNReal.toReal_ofReal (dp _), he, smul_eq_mul]
  rw [← idCE]
  exact limB.add_const _

end ContrastiveInverts
