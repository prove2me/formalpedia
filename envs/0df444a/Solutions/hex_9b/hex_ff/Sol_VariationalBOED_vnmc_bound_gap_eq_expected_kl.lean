-- Prove2me | solution 1 for VariationalBOED.vnmc_bound_gap_eq_expected_kl
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:07:13.766365+00:00
-- url     : https://prove2.me/submissions/07daa472-fe6b-4df8-9638-641b7b804f3f

import Mathlib
import Definitions.hex_f2.hex_54.Def_VariationalBOED_Basic

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped ENNReal

namespace VariationalBOED

theorem _root_.solution {Th Y : Type*} [MeasurableSpace Th] [MeasurableSpace Y]
    (nuT : Measure Th) (nuY : Measure Y) [SigmaFinite nuT] [SigmaFinite nuY]
    (p : Th → ℝ) (lik : Th → Y → ℝ) (hM : IsModel nuT nuY p lik)
    (qv : Y → Th → ℝ) (hq : IsValidVNMCProposal nuT p lik qv)
    (hEIG : Integrable (eigIntegrand nuT p lik) (jointLaw nuT nuY p lik))
    (L : ℕ) (hL : 1 ≤ L) :
    (Integrable (vnmcIntegrand p lik qv L) (vnmcLaw nuT nuY p lik qv L) ↔
      (∫⁻ y, klDiv (vnmcProposalProd nuT qv L y) (vnmcMixture nuT p lik qv L y)
        ∂marginalLaw nuT nuY p lik) ≠ ⊤) ∧
    (Integrable (vnmcIntegrand p lik qv L) (vnmcLaw nuT nuY p lik qv L) →
      vnmcBound nuT nuY p lik qv L - eig nuT nuY p lik =
        (∫⁻ y, klDiv (vnmcProposalProd nuT qv L y) (vnmcMixture nuT p lik qv L y)
          ∂marginalLaw nuT nuY p lik).toReal) := by
  classical
  let j (z : Th × Y) := p z.1 * lik z.1 z.2
  let m := marginal nuT p lik
  let J := jointLaw nuT nuY p lik
  let M := densMeasure nuY m
  have hj : Measurable j := (hM.1.1.comp measurable_fst).mul hM.2.1
  have j0 (z) : 0 ≤ j z := mul_nonneg (hM.1.2.1 _) (hM.2.2.1 _ _)
  have hm : Measurable m := hj.stronglyMeasurable.integral_prod_left'.measurable
  have m0 (y) : 0 ≤ m y := integral_nonneg fun θ => j0 (θ,y)
  have jmass (θ) : (∫ y, j (θ,y) ∂nuY) = p θ := by
    simp [j, integral_const_mul, hM.2.2.2 θ]
  have ji : Integrable j (nuT.prod nuY) := by
    apply (integrable_prod_iff hj.aestronglyMeasurable).2
    constructor
    · exact ae_of_all _ fun θ => (Integrable.of_integral_ne_zero (by rw [hM.2.2.2 θ]; norm_num)).const_mul (p θ)
    · simp_rw [Real.norm_eq_abs, abs_of_nonneg (j0 _), jmass]
      exact Integrable.of_integral_ne_zero (by rw [hM.1.2.2]; norm_num)
  have mi : Integrable m nuY := ji.integral_prod_right
  have mone : (∫ y, m y ∂nuY) = 1 := by
    change (∫ y, ∫ θ, j (θ,y) ∂nuT ∂nuY) = 1
    rw [← integral_prod_symm _ ji, integral_prod _ ji]
    simpa only [jmass] using hM.1.2.2
  have proj : J.map Prod.snd = M := by
    as_aux_lemma =>
      apply Measure.ext_of_lintegral
      intro g hg
      change (∫⁻ y, g y ∂(jointLaw nuT nuY p lik).map Prod.snd) = _
      rw [lintegral_map hg measurable_snd]
      change (∫⁻ z, g z.2 ∂(nuT.prod nuY).withDensity (fun z => ENNReal.ofReal (j z))) =
        ∫⁻ y, g y ∂nuY.withDensity (fun y => ENNReal.ofReal (m y))
      have hg2 : Measurable (fun z : Th × Y => g z.2) := hg.comp measurable_snd
      rw [lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hg2,
        lintegral_withDensity_eq_lintegral_mul _ hm.ennreal_ofReal hg,
        lintegral_prod_symm _ ((hj.ennreal_ofReal.mul hg2).aemeasurable)]
      apply lintegral_congr_ae
      filter_upwards [ji.prod_left_ae] with y hy
      simp only [Pi.mul_apply]
      have hsect : Measurable (fun θ => ENNReal.ofReal (j (θ,y))) := hj.ennreal_ofReal.comp (measurable_id.prodMk measurable_const)
      rw [lintegral_mul_const _ hsect,
        ← ofReal_integral_eq_lintegral_ofReal hy (ae_of_all _ fun θ => j0 (θ,y))]
      rfl
  have mpos : ∀ᵐ y ∂M, 0 < m y := (ae_withDensity_iff hm.ennreal_ofReal).2
    (ae_of_all _ fun y hy => by simpa using (pos_iff_ne_zero.mpr hy))
  have both : ∀ᵐ z ∂J, 0 < lik z.1 z.2 ∧ 0 < m z.2 := by
    have hl : ∀ᵐ z ∂J, 0 < lik z.1 z.2 := by
      apply (ae_withDensity_iff hj.ennreal_ofReal).2
      exact ae_of_all _ fun z hz => lt_of_le_of_ne (hM.2.2.1 _ _) (fun e => hz (by simp [j, ← e]))
    exact hl.and (ae_of_ae_map measurable_snd.aemeasurable (proj.symm ▸ mpos))
  let D (x : (Th × Y) × (Fin L → Th)) := ∏ i, qv x.1.2 (x.2 i)
  have hD : Measurable D := by
    apply Finset.measurable_prod
    intro i _
    exact hq.1.1.1.comp ((measurable_snd.comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  have D0 x : 0 ≤ D x := Finset.prod_nonneg fun i _ => hq.1.1.2.1 _ _
  have Done (z : Th × Y) : (∫ v, D (z,v) ∂Measure.pi (fun _ : Fin L => nuT)) = 1 := by
    change (∫ v : Fin L → Th, ∏ i, qv z.2 (v i) ∂Measure.pi (fun _ : Fin L => nuT)) = 1
    rw [integral_fintype_prod_eq_pow (qv z.2), hq.1.1.2.2, one_pow]
  let V := vnmcLaw nuT nuY p lik qv L
  have hfull : Measurable (fun x : (Th × Y) × (Fin L → Th) => j x.1 * D x) :=
    (hj.comp measurable_fst).mul hD
  have dis (g : (Th × Y) × (Fin L → Th) → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, g x ∂V) = ∫⁻ z, ∫⁻ v, ENNReal.ofReal (D (z,v)) * g (z,v)
        ∂Measure.pi (fun _ : Fin L => nuT) ∂J := by
    let H x := ENNReal.ofReal (D x) * g x
    have hH : Measurable H := hD.ennreal_ofReal.mul hg
    change (∫⁻ x, g x ∂((nuT.prod nuY).prod _).withDensity (fun x => ENNReal.ofReal (j x.1 * D x))) =
      ∫⁻ z, (∫⁻ v, H (z,v) ∂Measure.pi fun _ : Fin L => nuT) ∂(nuT.prod nuY).withDensity (fun z => ENNReal.ofReal (j z))
    rw [lintegral_withDensity_eq_lintegral_mul _ hfull.ennreal_ofReal hg,
      lintegral_withDensity_eq_lintegral_mul _ hj.ennreal_ofReal hH.lintegral_prod_right',
      lintegral_prod _ (hfull.ennreal_ofReal.mul hg).aemeasurable]
    apply lintegral_congr
    intro z
    simp only [Pi.mul_apply, ENNReal.ofReal_mul (j0 _),mul_assoc]
    exact lintegral_const_mul _ (hH.comp (show Measurable (fun v : Fin L → Th => (z,v)) from measurable_const.prodMk measurable_id))
  have hp : V.map Prod.fst = J := by
    apply Measure.ext_of_lintegral
    intro g hg
    rw [lintegral_map hg measurable_fst, dis (fun x => g x.1) (hg.comp measurable_fst)]
    apply lintegral_congr
    intro z
    have hd : Measurable (fun v => ENNReal.ofReal (D (z,v))) :=
      hD.ennreal_ofReal.comp (show Measurable (fun v : Fin L → Th => (z,v)) from measurable_const.prodMk measurable_id)
    change (∫⁻ v, ENNReal.ofReal (D (z,v)) * g z ∂Measure.pi (fun _ : Fin L => nuT)) = g z
    rw [lintegral_mul_const _ hd, ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero ((Done z).trans_ne one_ne_zero))
      (ae_of_all _ fun v => D0 (z,v)), Done]; simp
  have supp : ∀ᵐ x ∂V, D x ≠ 0 := by
    apply (ae_withDensity_iff hfull.ennreal_ofReal).2
    exact ae_of_all _ fun x hx he => hx (by simp [he])
  let T := Fin L → Th
  let μ := Measure.pi (fun _ : Fin L => nuT)
  let a (y : Y) (v : T) := ∏ i, qv y (v i)
  let b (y : Y) (v : T) := (1 / (L : ℝ)) * ∑ i, posterior nuT p lik y (v i) * ∏ k ∈ Finset.univ.erase i, qv y (v k)
  let r (y : Y) (v : T) := (1 / (L : ℝ)) * ∑ i, posterior nuT p lik y (v i) / qv y (v i)
  have hn : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have a0 y (v : T) : 0 ≤ a y v := Finset.prod_nonneg fun _ _ => hq.1.1.2.1 _ _
  have post0 y θ : 0 ≤ posterior nuT p lik y θ := div_nonneg (j0 (θ,y)) (m0 _)
  have r0 y (v : T) : 0 ≤ r y v := mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => div_nonneg (post0 _ _) (hq.1.1.2.1 _ _))
  have hrpos y (hy : 0 < m y) (v : T) (ha : a y v ≠ 0) : 0 < r y v := by
    letI : Nonempty (Fin L) := ⟨⟨0, by omega⟩⟩
    apply mul_pos (by positivity)
    apply Finset.sum_pos
    · intro i _
      have hqi := lt_of_le_of_ne (hq.1.1.2.1 y (v i)) (fun he => ha (Finset.prod_eq_zero (Finset.mem_univ i) he.symm))
      exact div_pos ((hq.1.2 y hy _).1 hqi) hqi
    · exact Finset.univ_nonempty
  have factor y (hy : 0 < m y) (v : T) : a y v * r y v = b y v := by
    unfold r b
    rw [mul_left_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    have e : a y v = qv y (v i) * ∏ k ∈ Finset.univ.erase i, qv y (v k) := (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
    rw [e]
    by_cases h : qv y (v i) = 0
    · have hz := le_antisymm (le_of_not_gt fun hp => ((hq.1.2 y hy _).2 hp).ne' h) (post0 y (v i))
      simp [h,hz]
    · field_simp
  have delta : ∀ᵐ x ∂V, vnmcIntegrand p lik qv L x - eigIntegrand nuT p lik x.1 = -Real.log (r x.1.2 x.2) := by
    as_aux_lemma =>
      filter_upwards [supp, ae_of_ae_map measurable_fst.aemeasurable (hp.symm ▸ both)] with x hx h
      have pos := hrpos _ h.2 x.2 hx
      have id : (1 / (L : ℝ)) * ∑ i, p (x.2 i) * lik (x.2 i) x.1.2 / qv x.1.2 (x.2 i) = m x.1.2 * r x.1.2 x.2 := by
        unfold r
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        change _ = m x.1.2 * ( (_ / m x.1.2) / _)
        field_simp [h.2.ne']
      change (Real.log _ - Real.log _) - Real.log (_ / m x.1.2) = _
      rw [id, Real.log_mul h.2.ne' pos.ne', Real.log_div h.1.ne' h.2.ne']; ring
  have ma : Measurable (Function.uncurry a) := by
    apply Finset.measurable_prod
    intro i _
    exact hq.1.1.1.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have mr : Measurable (Function.uncurry r) := by
    apply measurable_const.mul
    apply Finset.measurable_sum
    intro i _
    have e : Measurable (fun z : Y × T => z.2 i) := (measurable_pi_apply i).comp measurable_snd
    exact (((hM.1.1.comp e).mul (hM.2.1.comp (e.prodMk measurable_fst))).div (hm.comp measurable_fst)).div
      (hq.1.1.1.comp (measurable_fst.prodMk e))
  let Q := vnmcProposalProd nuT qv L
  let B := vnmcMixture nuT p lik qv L
  have Qone (y) : IsProbabilityMeasure (Q y) := by
    have I : (∫ v, a y v ∂μ) = 1 := by
      change (∫ v : Fin L → Th, ∏ i, qv y (v i) ∂Measure.pi (fun _ : Fin L => nuT)) = 1
      rw [integral_fintype_prod_eq_pow (qv y),hq.1.1.2.2,one_pow]
    constructor
    change (μ.withDensity (fun v => ENNReal.ofReal (a y v))) Set.univ = 1
    simp [withDensity_apply, ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero (I.trans_ne one_ne_zero))
      (ae_of_all _ (a0 y)), I]
  have anorm (y) (hy : 0 < m y) : (∫ v, b y v ∂μ) = 1 := by
    as_aux_lemma =>
      let f (i k : Fin L) (θ : Th) := if k = i then posterior nuT p lik y θ else qv y θ
      have I (i k : Fin L) : (∫ θ, f i k θ ∂nuT) = 1 := by
        by_cases h : k = i
        · simp only [f, if_pos h, posterior, integral_div]
          exact div_self hy.ne'
        · simp [f,h,hq.1.1.2.2]
      have II (i : Fin L) : (∫ v, ∏ k, f i k (v k) ∂μ) = 1 := by
        rw [integral_fintype_prod_eq_prod (f i)]; simp [I]
      have eq (v : T) (i : Fin L) : posterior nuT p lik y (v i) * ∏ k ∈ Finset.univ.erase i, qv y (v k) = ∏ k, f i k (v k) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun k => f i k (v k)) (Finset.mem_univ i)]
        simp only [f,if_pos rfl]
        congr 1
        exact Finset.prod_congr rfl fun k hk => (if_neg (Finset.ne_of_mem_erase hk)).symm
      simp only [b, eq, integral_const_mul]
      rw [integral_finsetSum Finset.univ (fun i _ => Integrable.of_integral_ne_zero ((II i).trans_ne one_ne_zero))]
      simp [II,hn.ne']
  have slice (y) (hy : 0 < m y) : B y = (Q y).withDensity (fun v => ENNReal.ofReal (r y v)) := by
    change μ.withDensity (fun v => ENNReal.ofReal (b y v)) =
      (μ.withDensity (fun v => ENNReal.ofReal (a y v))).withDensity _
    have hma : Measurable (a y) := ma.of_uncurry_left
    have hmr : Measurable (r y) := mr.of_uncurry_left
    rw [← withDensity_mul μ hma.ennreal_ofReal hmr.ennreal_ofReal]
    congr 1
    funext v
    simp only [Pi.mul_apply, ← ENNReal.ofReal_mul (a0 y v), factor y hy v]
  have b0 y v : 0 ≤ b y v := mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ =>
    mul_nonneg (post0 _ _) (Finset.prod_nonneg fun k _ => hq.1.1.2.1 _ _))
  have Bprob (y) (hy : 0 < m y) : IsProbabilityMeasure (B y) := by
    constructor
    change (μ.withDensity (fun v => ENNReal.ofReal (b y v))) Set.univ = 1
    simp [withDensity_apply, ← ofReal_integral_eq_lintegral_ofReal (Integrable.of_integral_ne_zero ((anorm y hy).trans_ne one_ne_zero))
      (ae_of_all _ (b0 y)), anorm y hy]
  let c (y : Y) (v : T) := r y v - 1 - Real.log (r y v)
  have mc : Measurable (Function.uncurry c) := (mr.sub measurable_const).sub (Real.measurable_log.comp mr)
  have fiber y (hy : 0 < m y) : klDiv (Q y) (B y) = ∫⁻ v, ENNReal.ofReal (c y v) ∂Q y := by
    as_aux_lemma =>
      letI : IsProbabilityMeasure (Q y) := Qone y
      letI : IsProbabilityMeasure (B y) := Bprob y hy
      have hma : Measurable (a y) := ma.of_uncurry_left
      have hmr : Measurable (r y) := mr.of_uncurry_left
      have nz : ∀ᵐ v ∂Q y, 0 < r y v := (ae_withDensity_iff hma.ennreal_ofReal).2
        (ae_of_all _ fun v hv => hrpos y hy v (fun e => hv (by simp [e])))
      have hinv : Measurable (fun v => (r y v)⁻¹) := hmr.inv
      have inv : Q y = (B y).withDensity (fun v => ENNReal.ofReal ((r y v)⁻¹)) := by
        rw [slice y hy, ← withDensity_mul _ hmr.ennreal_ofReal hinv.ennreal_ofReal]
        conv_lhs => rw [← withDensity_one (μ := Q y)]
        apply withDensity_congr_ae
        filter_upwards [nz] with v hv
        change 0 < r y v at hv
        simp [← ENNReal.ofReal_mul hv.le,hv.ne']
      have ac : Q y ≪ B y := inv ▸ withDensity_absolutelyContinuous _ _
      have rn : (Q y).rnDeriv (B y) =ᵐ[B y] fun v => ENNReal.ofReal ((r y v)⁻¹) := by
        change (Q y).rnDeriv (B y) =ᵐ[B y] _
        nth_rw 1 [inv]
        exact Measure.rnDeriv_withDensity _ hinv.ennreal_ofReal
      rw [klDiv_eq_lintegral_klFun_of_ac ac]
      calc
        _ = ∫⁻ v, ENNReal.ofReal (klFun ((r y v)⁻¹)) ∂B y := by
          apply lintegral_congr_ae
          filter_upwards [rn] with v hv
          simp [hv, ENNReal.toReal_ofReal (inv_nonneg.mpr (r0 y v))]
        _ = _ := by
          have hkl : Measurable (fun v => ENNReal.ofReal (klFun ((r y v)⁻¹))) := (measurable_klFun.comp hinv).ennreal_ofReal
          rw [slice y hy, lintegral_withDensity_eq_lintegral_mul _ hmr.ennreal_ofReal hkl]
          apply lintegral_congr_ae
          filter_upwards [nz] with v hv
          rw [Pi.mul_apply, ← ENNReal.ofReal_mul hv.le]
          congr 1
          simp [klFun,c,Real.log_inv,hv.ne',mul_add,mul_sub,← mul_assoc]
          <;> ring
  have lift (g : Y × T → ℝ≥0∞) (hg : Measurable g) :
      (∫⁻ x, g (x.1.2,x.2) ∂V) = ∫⁻ y, ∫⁻ v, g (y,v) ∂Q y ∂M := by
    as_aux_lemma =>
      let H (u : Y × T) := ENNReal.ofReal (a u.1 u.2) * g u
      have hH : Measurable H := ma.ennreal_ofReal.mul hg
      let t (y : Y) := ∫⁻ v, H (y,v) ∂μ
      have ht : Measurable t := hH.lintegral_prod_right'
      have hmap : (∫⁻ z, t z.2 ∂J) = ∫⁻ y, t y ∂M := by rw [← proj,lintegral_map ht measurable_snd]
      have cond (y) : (∫⁻ v, g (y,v) ∂Q y) = t y := by
        have hma : Measurable (a y) := ma.of_uncurry_left
        have hg' : Measurable (fun v => g (y,v)) := hg.comp (show Measurable (fun v : T => (y,v)) from measurable_const.prodMk measurable_id)
        exact lintegral_withDensity_eq_lintegral_mul μ hma.ennreal_ofReal hg'
      simp_rw [cond]
      rw [← hmap]
      exact dis (fun x => g (x.1.2,x.2)) (hg.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  let pr (x : (Th × Y) × T) : Y × T := (x.1.2,x.2)
  have hpr : Measurable pr := (measurable_snd.comp measurable_fst).prodMk measurable_snd
  let R := Function.uncurry r ∘ pr
  let C := Function.uncurry c ∘ pr
  have mR : Measurable R := mr.comp hpr
  have mC : Measurable C := mc.comp hpr
  have Rpos : ∀ᵐ x ∂V, 0 < R x := by
    filter_upwards [supp, ae_of_ae_map measurable_fst.aemeasurable (hp.symm ▸ both)] with x hx h using hrpos _ h.2 _ hx
  have cpos : 0 ≤ᵐ[V] C := Rpos.mono fun x h => sub_nonneg.mpr (Real.log_le_sub_one_of_pos h)
  have Mprob : IsProbabilityMeasure M := by
    constructor
    simp [M,densMeasure,withDensity_apply, ← ofReal_integral_eq_lintegral_ofReal mi (ae_of_all _ m0),mone]
  letI : IsProbabilityMeasure J := ⟨by
    have h := congrArg (fun ν : Measure Y => ν Set.univ) proj
    simpa only [Measure.map_apply measurable_snd MeasurableSet.univ,Set.preimage_univ,Mprob.measure_univ] using h⟩
  letI : IsProbabilityMeasure V := ⟨by
    have h := congrArg (fun ν : Measure (Th × Y) => ν Set.univ) hp
    simpa only [Measure.map_apply measurable_fst MeasurableSet.univ,Set.preimage_univ,measure_univ] using h⟩
  have rone : (∫⁻ x, ENNReal.ofReal (R x) ∂V) = 1 := by
    rw [show (∫⁻ x, ENNReal.ofReal (R x) ∂V) = _ from lift (fun z => ENNReal.ofReal (r z.1 z.2)) mr.ennreal_ofReal]
    have e : ∀ᵐ y ∂M, (∫⁻ v, ENNReal.ofReal (r y v) ∂Q y) = 1 := by
      filter_upwards [mpos] with y hy
      have h := (Bprob y hy).measure_univ
      simpa [slice y hy, withDensity_apply] using h
    rw [lintegral_congr_ae e]; simp
  have ri : Integrable R V := (lintegral_ofReal_ne_top_iff_integrable mR.aestronglyMeasurable (Rpos.mono fun _ h => h.le)).1 (rone.trans_ne ENNReal.one_ne_top)
  have ri1 : (∫ x, R x ∂V) = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal ri (Rpos.mono fun _ h => h.le)] at rone
    simpa [ENNReal.toReal_ofReal (integral_nonneg_of_ae (Rpos.mono fun _ h => h.le))] using congrArg ENNReal.toReal rone
  let K := ∫⁻ y, klDiv (Q y) (B y) ∂M
  have val : K = ∫⁻ x, ENNReal.ofReal (C x) ∂V := by
    exact (lintegral_congr_ae (mpos.mono fun y hy => fiber y hy)).trans
      (lift (fun z => ENNReal.ofReal (c z.1 z.2)) mc.ennreal_ofReal).symm
  let E (x : (Th × Y) × T) := eigIntegrand nuT p lik x.1
  let U := vnmcIntegrand p lik qv L
  have ei : Integrable E V := by
    apply (integrable_map_measure (μ := V) (f := Prod.fst) (g := eigIntegrand nuT p lik) (by rw [hp]; exact hEIG.1) measurable_fst.aemeasurable).1
    rwa [hp]
  have es : (∫ x, E x ∂V) = eig nuT nuY p lik := by
    change (∫ x, eigIntegrand nuT p lik x.1 ∂V) = _
    rw [← integral_map (μ := V) (φ := Prod.fst) measurable_fst.aemeasurable (show AEStronglyMeasurable (eigIntegrand nuT p lik) (V.map Prod.fst) by rw [hp]; exact hEIG.1), hp]; rfl
  have eqc : C =ᵐ[V] (R - (fun _ => 1)) + (U - E) := by
    filter_upwards [delta] with x hx
    change R x - 1 - Real.log (R x) = R x - 1 + (U x - E x)
    change U x - E x = -Real.log (R x) at hx
    rw [hx]; ring
  have base : Integrable (R - fun _ => 1) V := ri.sub (integrable_const _)
  have iffC : Integrable U V ↔ Integrable C V := by
    constructor
    · intro hi
      exact (base.add (hi.sub ei)).congr eqc.symm
    · intro hi
      apply (((hi.sub base).add ei).congr _)
      filter_upwards [eqc] with x hx
      change (C x - (R x - 1)) + E x = U x
      change C x = R x - 1 + (U x - E x) at hx
      linarith
  change (Integrable U V ↔ K ≠ ⊤) ∧ (Integrable U V → _ = K.toReal)
  rw [val]
  refine ⟨iffC.trans (lintegral_ofReal_ne_top_iff_integrable mC.aestronglyMeasurable cpos).symm, ?_⟩
  intro hi
  rw [← ofReal_integral_eq_lintegral_ofReal (iffC.1 hi) cpos, ENNReal.toReal_ofReal (integral_nonneg_of_ae cpos),
    integral_congr_ae eqc]
  simp only [Pi.add_apply,Pi.sub_apply]
  rw [integral_add (f := fun x => R x - 1) (g := fun x => U x - E x) base (hi.sub ei), integral_sub ri (integrable_const _),
    integral_sub hi ei, es, ri1]
  simp [vnmcBound,U,V]

end VariationalBOED
