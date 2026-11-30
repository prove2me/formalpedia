-- Prove2me | solution 1 for ContrastiveInverts.delta_infonce_limit_cross_entropy
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:57:36.692888+00:00
-- url     : https://prove2.me/submissions/362d0183-3c71-4943-b2d3-6334266d523d

import Mathlib
import Definitions.hex_21.hex_1f.Def_ContrastiveInverts_Basic

open MeasureTheory Filter Topology

namespace ContrastiveInverts

theorem _root_.solution {N K : ℕ} (hNK : N ≤ K) (Z Z' : Set (Vec N))
    (hZ : IsConvexBody Z) (hZ' : IsConvexBody Z') (lam τ : ℝ) (hlam : 0 < lam) (hτ : 0 < τ)
    (δ : Vec N → Vec N → ℝ) (hδ : IsNormSemimetric δ)
    (X : Set (Vec K)) (g : Vec N → Vec K) (hgX : ∀ z ∈ Z, g z ∈ X) (hg_inj : Set.InjOn g Z)
    (f : Vec K → Vec N) (hf : ∀ x ∈ X, f x ∈ Z')
    (hmeas : AEMeasurable (f ∘ g) (volume.restrict Z)) :
    Tendsto (fun M : ℕ => deltaInfoNCE lam δ τ δ Z (f ∘ g) M - Real.log M +
        Real.log (bodyVolume Z)) atTop
      (𝓝 (bodyCrossEntropy lam δ τ δ Z (f ∘ g))) := by
  classical
  obtain ⟨ν,j,hn,hj,hd⟩ := hδ
  have nneg (x : Vec N) : ν (-x) = ν x := by simpa using hn.smul (-1) x
  have nz := (hn.eq_zero_iff 0).2 rfl
  have nn (x : Vec N) : 0 ≤ ν x := by
    have hh := hn.add_le x (-x)
    rw [add_neg_cancel, nz, nneg] at hh
    linarith
  have cv : ConvexOn ℝ Set.univ ν := by
    refine ⟨convex_univ, ?_⟩
    intro x hx y hy a b ha hb hab
    simpa [hn.smul, abs_of_nonneg ha, abs_of_nonneg hb] using hn.add_le (a • x) (b • y)
  have cn : Continuous ν := continuousOn_univ.mp (cv.continuousOn isOpen_univ)
  have cd : Continuous (fun p : Vec N × Vec N => δ p.1 p.2) := by
    simp only [hd]
    apply ContinuousOn.comp_continuous hj.2.1 (cn.comp (continuous_fst.sub continuous_snd))
    exact fun x => nn _
  have sym (x y : Vec N) : δ x y = δ y x := by rw [hd, hd, ← neg_sub x y, nneg]
  have diag (x : Vec N) : δ x x = 0 := by simp [hd, nz, hj.2.2]
  have bounded := (hZ'.2.1.prod hZ'.2.1).bddAbove_image cd.continuousOn
  obtain ⟨B,hB⟩ := bounded
  have lower (x y : Vec N) : 0 ≤ δ x y := by
    rw [hd]
    exact hj.1.1 (nn _)
  have mass : 0 < volume Z := (IsOpen.measure_pos (μ := volume) isOpen_interior hZ.2.2).trans_le (measure_mono interior_subset)
  letI : IsFiniteMeasure (volume.restrict Z) := ⟨by simpa using hZ.2.1.measure_lt_top (μ := volume)⟩
  letI : IsProbabilityMeasure (bodyUnif Z) := ⟨by simpa [bodyUnif] using ENNReal.inv_mul_cancel mass.ne' (hZ.2.1.measure_ne_top (μ := volume))⟩
  let V (p : Vec N × Vec N) := Real.exp (-lam * δ p.1 p.2)
  have mv : Continuous V := (continuous_const.mul cd).rexp
  have iv (z : Vec N) : Integrable (fun w => V (z,w)) (volume.restrict Z) :=
    (mv.comp (continuous_const.prodMk continuous_id)).continuousOn.integrableOn_compact hZ.2.1
  have cvp (z : Vec N) : 0 < expConst lam δ Z z := by
    change 0 < ∫ w in Z, V (z,w)
    rw [setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ fun _ => (Real.exp_pos _).le) (iv z)]
    simpa [Function.support, V, (Real.exp_pos _).ne'] using mass
  have mc : Measurable (expConst lam δ Z) := mv.stronglyMeasurable.integral_prod_right'.measurable
  let d (p : Vec N × Vec N) := expCond lam δ Z p.1 p.2
  have de (z w : Vec N) : d (z,w) = V (z,w) / expConst lam δ Z z := by simp only [d,expCond,V,sym w z]
  have md : Measurable d := (mv.measurable.comp measurable_swap).div (mc.comp measurable_fst)
  have dn (z : Vec N) : ∫⁻ w, ENNReal.ofReal (d (z,w)) ∂volume.restrict Z = 1 := by
    simp only [de]
    rw [← ofReal_integral_eq_lintegral_ofReal ((iv z).div_const _) (ae_of_all _ fun w => (div_pos (Real.exp_pos _) (cvp z)).le)]
    change ENNReal.ofReal (∫ w in Z, V (z,w) / expConst lam δ Z z) = 1
    rw [integral_div, show (∫ w in Z, V (z,w)) = expConst lam δ Z z from rfl, div_self (cvp z).ne', ENNReal.ofReal_one]
  let P := bodyPosPairLaw lam δ Z
  letI : IsProbabilityMeasure P := ⟨by
    change ((bodyUnif Z).prod (volume.restrict Z)).withDensity _ Set.univ = 1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_prod _ md.ennreal_ofReal.aemeasurable]
    simpa only [dn, lintegral_const, measure_univ, mul_one]⟩
  have marginal : P.map Prod.fst = bodyUnif Z := by
    ext s hs
    rw [Measure.map_apply measurable_fst hs]
    change ((bodyUnif Z).prod (volume.restrict Z)).withDensity _ (Prod.fst ⁻¹' s) = _
    rw [withDensity_apply _ (measurable_fst hs)]
    rw [show Prod.fst ⁻¹' s = s ×ˢ (Set.univ : Set (Vec N)) by ext; simp, ← Measure.prod_restrict, Measure.restrict_univ,
      lintegral_prod _ md.ennreal_ofReal.aemeasurable]
    change (∫⁻ z, ∫⁻ w, ENNReal.ofReal (d (z,w)) ∂volume.restrict Z ∂(bodyUnif Z).restrict s) = _
    simp [dn]
  obtain ⟨v,hv⟩ := hZ'.2.2.mono interior_subset
  let F (z : Vec N) := if hmeas.mk (f ∘ g) z ∈ Z' then hmeas.mk (f ∘ g) z else v
  have mf : Measurable F := Measurable.ite (hmeas.measurable_mk hZ'.2.1.measurableSet) hmeas.measurable_mk measurable_const
  have fr (z) : F z ∈ Z' := by dsimp [F]; split <;> assumption
  have eV : (f ∘ g) =ᵐ[volume.restrict Z] F := by
    filter_upwards [hmeas.ae_eq_mk, ae_restrict_mem hZ.2.1.measurableSet] with z he hz
    have hm : hmeas.mk (f ∘ g) z ∈ Z' := he ▸ hf _ (hgX _ hz)
    exact he.trans (if_pos hm).symm
  have eU : (f ∘ g) =ᵐ[bodyUnif Z] F := Measure.ae_smul_measure eV _
  have eP : ∀ᵐ p ∂P, (f ∘ g) p.1 = F p.1 ∧ (f ∘ g) p.2 = F p.2 :=
    (withDensity_absolutelyContinuous _ _).ae_le ((Measure.quasiMeasurePreserving_fst.ae eU).and (Measure.quasiMeasurePreserving_snd.ae eV))
  have eqLoss (M : ℕ) : deltaInfoNCE lam δ τ δ Z (f ∘ g) M = deltaInfoNCE lam δ τ δ Z F M := by
    unfold deltaInfoNCE
    apply integral_congr_ae
    have ec : ∀ᵐ z ∂Measure.pi (fun _ : Fin M => bodyUnif Z), ∀ i, (f ∘ g) (z i) = F (z i) :=
      ae_all_iff.mpr fun i => (measurePreserving_eval (fun _ : Fin M => bodyUnif Z) i).quasiMeasurePreserving.ae eU
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae eP, Measure.quasiMeasurePreserving_snd.ae ec] with w hp hn
    simp only [hp.1,hp.2,hn]
  have log_identity (a b : ℝ) (ha : 0 < a) (hb : 0 ≤ b) (M : ℕ) (hM : 0 < M) :
      -Real.log (a / (a+b)) - Real.log M =
        -Real.log a + Real.log ((a+b)/M) := by
    rw [Real.log_div ha.ne' (by positivity), Real.log_div (by positivity) (by positivity)]
    ring
  have bound (y x : Vec N) : |-δ (F y) (F x)| ≤ B := by
    rw [abs_neg,abs_of_nonneg (lower _ _)]
    exact hB ⟨(F y,F x),⟨fr y,fr x⟩,rfl⟩
  let X (y x : Vec N) := Real.exp (-δ (F y) (F x)/τ)
  let a := Real.exp (-(B)/τ)
  let b := Real.exp (B/τ)
  have bd (y x : Vec N) : X y x ∈ Set.Icc a b := by
    exact ⟨Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (bound y x)).1 hτ.le),
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (abs_le.mp (bound y x)).2 hτ.le)⟩
  have meas (y : Vec N) : Measurable (X y) := by
    unfold X
    exact (((cd.measurable.comp (measurable_const.prodMk mf)).neg).div_const τ).exp
  let Q (M : ℕ) := Measure.pi (fun _ : Fin M => (bodyUnif Z))
  let S (M : ℕ) (y : Vec N) : (Fin M → Vec N) → ℝ := ∑ i, fun z => X y (z i)
  have vb (M : ℕ) (y : Vec N) :
      ProbabilityTheory.variance (S M y) (Q M) ≤ (M:ℝ) * ((b-a)/2)^2 := by
    have hi := memLp_of_bounded (ae_of_all (bodyUnif Z) (bd y)) (meas y).aestronglyMeasurable 2
    have hv := ProbabilityTheory.variance_sum_pi (fun _ : Fin M => hi)
    change ProbabilityTheory.variance (S M y) (Q M) = _ at hv
    rw [hv]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_left (ProbabilityTheory.variance_le_sq_of_bounded
      (ae_of_all (bodyUnif Z) (bd y)) (meas y).aemeasurable) (Nat.cast_nonneg M)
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
  let U (y : Vec N) := ∫ x, X y x ∂(bodyUnif Z)
  have intX (y : Vec N) := (memLp_of_bounded (ae_of_all (bodyUnif Z) (bd y)) (meas y).aestronglyMeasurable 1).integrable (by simp)
  have ub (y : Vec N) : U y ∈ Set.Icc a b := by
    constructor
    · simpa [U] using integral_mono (integrable_const (μ := (bodyUnif Z)) a) (intX y) (fun x => (bd y x).1)
    · simpa [U] using integral_mono (intX y) (integrable_const (μ := (bodyUnif Z)) b) (fun x => (bd y x).2)
  have ha : 0 < a := Real.exp_pos _
  have hb : 0 < b := Real.exp_pos _
  have sbd (M : ℕ) (y : Vec N) (z : Fin M → Vec N) :
      S M y z ∈ Set.Icc ((M:ℝ)*a) ((M:ℝ)*b) := by
    dsimp [S]
    simp only [Finset.sum_apply]
    constructor
    · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).1)
    · simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin M))) (fun i _ => (bd y (z i)).2)
  have sm (M : ℕ) (y : Vec N) : Measurable (S M y) := by
    change Measurable (fun z => S M y z)
    simp only [S, Finset.sum_apply]
    exact Finset.measurable_sum _ (fun i _ => (meas y).comp (measurable_pi_apply i))
  have avg (M : ℕ) (y : Vec N) : (∫ z, S M y z ∂(Q M)) = M * U y := by
    unfold S
    simp only [Finset.sum_apply]
    rw [integral_finsetSum]
    · have coord (i : Fin M) : (∫ z, X y (z i) ∂(Q M)) = U y := by
        have hm := measurePreserving_eval (fun _ : Fin M => (bodyUnif Z)) i
        rw [← integral_map hm.measurable.aemeasurable (meas y).aestronglyMeasurable, hm.map_eq]
      simp [coord]
    · intro i _
      exact (measurePreserving_eval (fun _ : Fin M => (bodyUnif Z)) i).integrable_comp_of_integrable (intX y)
  have fluct (M : ℕ) (y : Vec N) :
      (∫ z, |S M y z - M * U y| ∂(Q M)) ≤ Real.sqrt M * b := by
    let R (z : Fin M → Vec N) := |S M y z - M * U y|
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
    apply StronglyMeasurable.integral_prod_right' (f := fun p : Vec N × Vec N => X p.1 p.2)
    exact ((cd.measurable.comp ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd))).neg.div_const τ).exp.stronglyMeasurable
  let L (p : Vec N × Vec N) := -(-δ (F p.1) (F p.2) / τ) + Real.log (U p.1)
  have normlog {u : ℝ} (hu : u ∈ Set.Icc a b) : |Real.log u| ≤ B/τ := by
    have lo := Real.log_le_log ha hu.1
    have hi := Real.log_le_log (ha.trans_le hu.1) hu.2
    simp only [a,b,Real.log_exp] at lo hi
    exact abs_le.mpr ⟨by simpa only [neg_div] using lo, hi⟩
  have base : Integrable L (P) := by
    refine Integrable.of_bound ?_ (2*B/τ) ?_
    · exact (((cd.measurable.comp ((mf.comp measurable_fst).prodMk (mf.comp measurable_snd))).neg.div_const τ).neg.add
        (mU.comp measurable_fst).log).aestronglyMeasurable
    · filter_upwards with p
      have hlo := bound p.1 p.2
      have hi := normlog (ub p.1)
      calc
        ‖L p‖ ≤ |-(-δ (F p.1) (F p.2)/τ)| + |Real.log (U p.1)| := abs_add_le _ _
        _ ≤ 2*B/τ := by rw [abs_neg,abs_div,abs_of_pos hτ]; calc
          _ ≤ B/τ + B/τ := add_le_add (div_le_div_of_nonneg_right hlo hτ.le) hi
          _ = _ := by ring
  have rate (M : ℕ) (hM : 1 ≤ M) :
      |deltaInfoNCE lam δ τ δ Z F M - Real.log M -
        (∫ p, L p ∂(P))| ≤ (2*b/a)/Real.sqrt M := by
    have m1 : 1 ≤ (M:ℝ) := by exact_mod_cast hM
    have m0 : 0 < (M:ℝ) := by linarith
    let T (w : (Vec N × Vec N) × (Fin M → Vec N)) := (X w.1.1 w.1.2 + S M w.1.1 w.2)/M
    let D (w : (Vec N × Vec N) × (Fin M → Vec N)) := Real.log (T w) - Real.log (U w.1.1)
    have zbd (p : Vec N × Vec N) (z : Fin M → Vec N) : T (p,z) ∈ Set.Icc a (2*b) := by
      have hx := bd p.1 p.2
      have hs := sbd M p.1 z
      exact ⟨(le_div_iff₀ m0).mpr (by nlinarith [hx.1,hs.1]), (div_le_iff₀ m0).mpr (by nlinarith [hx.2,hs.2,mul_nonneg (sub_nonneg.mpr m1) hb.le])⟩
    have mz : Measurable T := by
      unfold T S X
      simp only [Finset.sum_apply]
      have cm := cd.measurable
      apply Measurable.div_const
      apply Measurable.add
      · exact ((cm.comp ((mf.comp (measurable_fst.comp measurable_fst)).prodMk (mf.comp (measurable_snd.comp measurable_fst)))).neg.div_const _).exp
      · apply Finset.measurable_sum
        intro i _
        exact ((cm.comp ((mf.comp (measurable_fst.comp measurable_fst)).prodMk (mf.comp ((measurable_pi_apply i).comp measurable_snd)))).neg.div_const _).exp
    have di : Integrable D ((P).prod (Q M)) := by
      refine Integrable.of_bound ?_ (|Real.log a| + |Real.log (2*b)| + B/τ) ?_
      · exact (mz.log.sub (mU.comp (measurable_fst.comp measurable_fst)).log).aestronglyMeasurable
      · filter_upwards with w
        have hz := zbd w.1 w.2
        have hl := Real.log_le_log ha hz.1
        have hh := Real.log_le_log (ha.trans_le hz.1) hz.2
        have h := abs_sub (Real.log (T w)) (Real.log (U w.1.1))
        change |Real.log (T w) - Real.log (U w.1.1)| ≤ _
        exact h.trans (add_le_add (abs_le.mpr ⟨by linarith [neg_abs_le (Real.log a),abs_nonneg (Real.log (2*b))], by linarith [le_abs_self (Real.log (2*b)),abs_nonneg (Real.log a)]⟩) (normlog (ub _)))
    have ident : deltaInfoNCE lam δ τ δ Z F M =
        (∫ p, L p ∂(P)) + Real.log M + ∫ w, D w ∂((P).prod (Q M)) := by
      unfold deltaInfoNCE
      calc
        _ = ∫ w, (L w.1 + Real.log M) + D w ∂((P).prod (Q M)) := by
          apply integral_congr_ae
          filter_upwards with w
          have h := log_identity (X w.1.1 w.1.2) (S M w.1.1 w.2) (Real.exp_pos _)
            ((mul_nonneg m0.le ha.le).trans (sbd M _ _).1) M (by omega)
          simp only [X,Real.log_exp,S,Finset.sum_apply] at h
          dsimp [D,L,T,X,S]
          simp only [Finset.sum_apply]
          linarith
        _ = _ := by
          have bi : Integrable (fun w : (Vec N × Vec N) × (Fin M → Vec N) => L w.1 + Real.log M) ((P).prod (Q M)) :=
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
    have hinner (p : Vec N × Vec N) :
        ‖∫ z, D (p,z) ∂(Q M)‖ ≤ (2*b/a)/Real.sqrt M := by
      let G (z : Fin M → Vec N) := (b + |S M p.1 z - M * U p.1|)/M/a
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
          have eq : T (p,z) - U p.1 = (X p.1 p.2 + (S M p.1 z - M * U p.1))/M := by
            dsimp [T]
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
    simpa using norm_integral_le_of_norm_le_const (ae_of_all (P) hinner)
  have limB : Tendsto (fun M : ℕ => deltaInfoNCE lam δ τ δ Z F M - Real.log M) atTop
      (𝓝 (∫ p, L p ∂P)) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      ((eventually_ge_atTop 1).mono fun M hM => rate M hM)
    exact tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  have vol : 0 < bodyVolume Z := ENNReal.toReal_pos mass.ne' (hZ.2.1.measure_ne_top (μ := volume))
  have partition (z : Vec N) (hz : (f ∘ g) z = F z) :
      bodyModelConst τ δ Z (f ∘ g) z = bodyVolume Z * U z := by
    unfold U bodyUnif
    rw [integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul]
    change _ = bodyVolume Z * ((bodyVolume Z)⁻¹ * _)
    rw [← mul_assoc, mul_inv_cancel₀ vol.ne', one_mul]
    unfold bodyModelConst
    apply integral_congr_ae
    filter_upwards [eV] with w hw
    rw [hw,hz,sym]
  let H (p : Vec N × Vec N) := L p + Real.log (bodyVolume Z)
  have ih : Integrable H P := base.add (integrable_const _)
  have he (z w : Vec N) (hz : (f ∘ g) z = F z) (hw : (f ∘ g) w = F w) :
      H (z,w) = -Real.log (bodyModelCond τ δ Z (f ∘ g) z w) := by
    have up := ha.trans_le (ub z).1
    unfold bodyModelCond
    rw [partition z hz, Real.log_div (Real.exp_pos _).ne' (mul_pos vol up).ne',
      Real.log_exp, Real.log_mul vol.ne' up.ne', hw,hz,sym (F w) (F z)]
    dsimp [H,L]
    ring
  let ρ := (bodyUnif Z).prod (volume.restrict Z)
  have ft : ∀ᵐ p ∂ρ, ENNReal.ofReal (d p) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  have iw := (integrable_withDensity_iff_integrable_smul' md.ennreal_ofReal ft).mp ih
  have idCE : (∫ p, L p ∂P) + Real.log (bodyVolume Z) =
      bodyCrossEntropy lam δ τ δ Z (f ∘ g) := by
    calc
      _ = ∫ p, H p ∂P := by simp [H, integral_add base (integrable_const _)]
      _ = ∫ p, (ENNReal.ofReal (d p)).toReal • H p ∂ρ :=
        integral_withDensity_eq_integral_toReal_smul md.ennreal_ofReal ft H
      _ = _ := by
        rw [integral_prod _ iw]
        unfold bodyCrossEntropy bodyCondCrossEntropy
        apply integral_congr_ae
        filter_upwards [eU] with z hz
        apply integral_congr_ae
        filter_upwards [eV] with w hw
        have dp : 0 ≤ d (z,w) := by rw [de]; exact (div_pos (Real.exp_pos _) (cvp z)).le
        rw [ENNReal.toReal_ofReal dp, he z w hz hw, smul_eq_mul]
  rw [← idCE]
  simp only [eqLoss]
  exact limB.add_const _

end ContrastiveInverts
