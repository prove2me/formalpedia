-- Prove2me | solution 1 for DynThreshRD.tauHat_measurable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:33:45.460093+00:00
-- url     : https://prove2.me/submissions/408d58c9-d56e-4ff7-993f-72500ec39ceb

import Definitions.hex_11.hex_ac.Def_DynThreshRD_Conditions
open DynThreshRD MeasureTheory ProbabilityTheory Set
open scoped Topology
noncomputable section
private lemma measurable_selection {B : Type*} [TopologicalSpace B] [MeasurableSpace B]
    [BorelSpace B] [PolishSpace B] {m : ℕ} (F : B → LLRParam m → ℝ)
    (hF : Continuous (fun p : B × LLRParam m => F p.1 p.2))
    (huniq : ∀ z, (minNormArgmin (F z)).Subsingleton) :
    Measurable (fun z => selParam (minNormArgmin (F z))) := by
  classical
  let P := LLRParam m
  have hsq : Continuous (sqNorm (m := m)) := by unfold sqNorm; fun_prop
  let G : Set (B × P) := {p | p.2 ∈ minNormArgmin (F p.1)}
  let bad (k : ℕ) : Set (B × P) := {p | ∃ q ∈ Metric.closedBall (0 : P) k,
    F p.1 q ≤ F p.1 p.2 ∧ sqNorm q + 1 / ((k : ℝ)+1) ≤ sqNorm p.2}
  have hc (k : ℕ) : IsClosed (bad k) := by
    let Z := ↥(Metric.closedBall (0 : P) k)
    let D : Set ((B × P) × Z) := {r | F r.1.1 r.2 ≤ F r.1.1 r.1.2 ∧
      sqNorm (r.2 : P) + 1 / ((k:ℝ)+1) ≤ sqNorm r.1.2}
    have hcD : IsClosed D := by
      apply IsClosed.inter
      · exact isClosed_le (hF.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_subtype_val.comp continuous_snd))) (hF.comp continuous_fst)
      · exact isClosed_le ((hsq.comp (continuous_subtype_val.comp continuous_snd)).add continuous_const)
          (hsq.comp (continuous_snd.comp continuous_fst))
    have he : bad k = Prod.fst '' D := by
      ext p
      constructor
      · rintro ⟨q,hq,h⟩
        exact ⟨(p,⟨q,hq⟩),h,rfl⟩
      · rintro ⟨⟨p,q⟩,h,rfl⟩
        exact ⟨q,q.property,h⟩
    rw [he]; exact isClosedMap_fst_of_compactSpace D hcD
  have hG : MeasurableSet G := by
    let A : Set (B × P) := ⋂ q : P, {p | F p.1 p.2 ≤ F p.1 q}
    have hA : IsClosed A := isClosed_iInter fun q =>
      isClosed_le hF (hF.comp (continuous_fst.prodMk continuous_const))
    have he : G = A ∩ (⋃ k, bad k)ᶜ := by
      ext p
      constructor
      · rintro ⟨hmin,hbest⟩
        refine ⟨mem_iInter.mpr hmin,?_⟩
        rintro hbad
        obtain ⟨k,q,_,hFq,hsq'⟩ := mem_iUnion.mp hbad
        have h := hbest q (fun r => hFq.trans (hmin r))
        linarith [show 0 < 1 / ((k:ℝ)+1) by positivity]
      · rintro ⟨ha,hb⟩
        have hm : IsMinOf (F p.1) p.2 := mem_iInter.mp ha
        refine ⟨hm,?_⟩
        intro q hq
        by_contra! hh
        obtain ⟨k,hk⟩ := exists_nat_gt (max ‖q‖ (1/(sqNorm p.2-sqNorm q)))
        apply hb
        apply mem_iUnion.mpr
        refine ⟨k,q,?_,hq _,?_⟩
        · simpa [Metric.mem_closedBall,dist_zero_right] using (lt_of_le_of_lt (le_max_left _ _) hk).le
        · have h1 := lt_of_le_of_lt (le_max_right _ _) hk
          rw [div_lt_iff₀ (sub_pos.mpr hh)] at h1
          have h2 : 1 / ((k:ℝ)+1) ≤ sqNorm p.2 - sqNorm q := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith
          linarith
    rw [he]
    exact hA.measurableSet.inter (MeasurableSet.iUnion fun k => (hc k).measurableSet).compl
  have hinj : InjOn Prod.fst G := by
    rintro ⟨z,x⟩ hx ⟨w,y⟩ hy (h : z = w)
    subst w
    exact Prod.ext rfl (huniq z hx hy)
  have hr : MeasurableSet (Prod.fst '' G) := hG.image_of_measurable_injOn measurable_fst hinj
  intro E hE
  have h1 : MeasurableSet (Prod.fst '' (G ∩ Prod.snd ⁻¹' E)) :=
    (hG.inter (measurable_snd hE)).image_of_measurable_injOn measurable_fst (hinj.mono inter_subset_left)
  by_cases hz : (0 : P) ∈ E
  · convert h1.union hr.compl using 1
    ext z
    by_cases hn : (minNormArgmin (F z)).Nonempty
    · have ht := hn.some_mem
      have hzr : z ∈ Prod.fst '' G := ⟨(z,hn.some),ht,rfl⟩
      simp only [mem_preimage,selParam,dif_pos hn,mem_union,mem_compl_iff,hzr,not_true_eq_false,or_false]
      exact ⟨fun h => ⟨(z,_),⟨ht,h⟩,rfl⟩,fun ⟨⟨_,v⟩,⟨hv,hvE⟩,rfl⟩ => (huniq _ hv ht) ▸ hvE⟩
    · have hzr : z ∉ Prod.fst '' G := fun ⟨⟨_,v⟩,hv,h⟩ => hn (h ▸ ⟨v,hv⟩)
      simp [selParam,hn,hzr,hz]
  · convert h1 using 1
    ext z
    by_cases hn : (minNormArgmin (F z)).Nonempty
    · have ht := hn.some_mem
      simp only [mem_preimage,selParam,dif_pos hn]
      exact ⟨fun h => ⟨(z,_),⟨ht,h⟩,rfl⟩,fun ⟨⟨_,v⟩,⟨hv,hvE⟩,rfl⟩ => (huniq _ hv ht) ▸ hvE⟩
    · simp only [mem_preimage,selParam,dif_neg hn,hz,false_iff]
      rintro ⟨⟨_,v⟩,⟨hv,_⟩,rfl⟩
      exact hn ⟨v,hv⟩

private def avgP {m : ℕ} (x y : LLRParam m) : LLRParam m :=
  ((x.1+y.1)/2, fun t => (x.2.1 t+y.2.1 t)/2, (x.2.2.1+y.2.2.1)/2, (x.2.2.2+y.2.2.2)/2)

private lemma sq_avg {m : ℕ} (x y : LLRParam m) :
    4*sqNorm (avgP x y) + sqNorm (x-y) = 2*sqNorm x+2*sqNorm y := by
  have e : 4 * (∑ t, ((x.2.1 t+y.2.1 t)/2)^2) + ∑ t, (x.2.1 t-y.2.1 t)^2 =
      2 * (∑ t, x.2.1 t ^ 2) + 2 * ∑ t, y.2.1 t^2 := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp [sqNorm,avgP,Prod.sub_def,Pi.sub_apply]
  linarith only [e]

private lemma sq_zero {m : ℕ} (u : LLRParam m) (h : sqNorm u ≤ 0) : u = 0 := by
  obtain ⟨x,a,b,c⟩ := u
  change x^2 + ∑ t, a t^2 + b^2 + c^2 ≤ 0 at h
  have ha : 0 ≤ ∑ t, a t^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have he (i : Fin (m+1)) : a i^2 ≤ ∑ t, a t^2 := Finset.single_le_sum
    (fun j _ => sq_nonneg (a j)) (Finset.mem_univ i)
  have hx : x = 0 := by nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg x]
  have hb : b = 0 := by nlinarith [sq_nonneg x,sq_nonneg c,sq_nonneg b]
  have hc : c = 0 := by nlinarith [sq_nonneg x,sq_nonneg b,sq_nonneg c]
  have hα : a = 0 := by ext i; change a i = 0; nlinarith [he i,sq_nonneg (a i)]
  subst x; subst b; subst c; subst a
  rfl

private abbrev Rows (m n : ℕ) := Fin n → Fin (m+1) → Fin 4 → ℝ

private def resid {m : ℕ} (d : Fin 4 → ℝ) (t : Fin (m+1)) (θ : LLRParam m) :=
  d 1 - θ.1*d 2 - θ.2.1 t - θ.2.2.1*d 3 - θ.2.2.2*d 2*d 3

private def criterion {m n : ℕ} (d : Rows m n) (θ : LLRParam m) : ℝ :=
  ∑ i, ∑ t, max 0 (d i t 0) * resid (d i t) t θ ^ 2

private lemma criterion_uniq {m n : ℕ} (d : Rows m n) : (minNormArgmin (criterion d)).Subsingleton := by
  intro x hx y hy
  have hmid : 2 * criterion d (avgP x y) ≤ criterion d x + criterion d y := by
    simp only [criterion, Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro t _
    have hres : resid (d i t) t (avgP x y) = (resid (d i t) t x + resid (d i t) t y)/2 := by
      simp only [resid,avgP]; ring
    rw [hres]
    nlinarith only [mul_nonneg (le_max_left 0 (d i t 0)) (sq_nonneg (resid (d i t) t x-resid (d i t) t y))]
  have hm : IsMinOf (criterion d) (avgP x y) := fun v => by linarith [hx.1 v,hy.1 v]
  have hx' := hx.2 _ hm
  have hy' := hy.2 _ hm
  exact sub_eq_zero.mp (sq_zero _ (by linarith [sq_avg x y]))

theorem solution (γ c : ℝ) (K : ℝ → ℝ) (h : ℝ) (Tn n : ℕ) (R : Resp)
    (hγ : 0 ≤ γ) (hK : KernelOK K) :
    Measurable (fun D : Sample n => tauHat γ c K h Tn R D) := by
  let d (D : Sample n) (i : Fin n) (t : Fin (Tn+1)) : Fin 4 → ℝ :=
    ![(1/(n:ℝ))*γ^(t:ℕ)*kw K h c (Zt (D i) t), Gam γ Tn R (D i) t, At (D i) t, zc c (D i) t]
  have hfit (D : Sample n) : llrObj γ c K h Tn R D = criterion (d D) := by
    funext θ
    simp only [llrObj,criterion, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro t _
    have hw : 0 ≤ kw K h c (Zt (D i) t) := by unfold kw; split <;> simp [hK.2.1]
    change (1/(n:ℝ)) * (γ^(t:ℕ)*kw K h c (Zt (D i) t)*llrResid γ c Tn R (D i) t θ^2) =
      max 0 ((1/(n:ℝ))*γ^(t:ℕ)*kw K h c (Zt (D i) t))*llrResid γ c Tn R (D i) t θ^2
    rw [max_eq_right (mul_nonneg (mul_nonneg (by positivity) (pow_nonneg hγ _)) hw)]
    ring
  have hs := measurable_selection (B := Rows Tn n) criterion (by unfold criterion resid; fun_prop) criterion_uniq
  have hd : Measurable d := by
    apply measurable_pi_lambda; intro i
    apply measurable_pi_lambda; intro t
    apply measurable_pi_lambda; intro j
    have hm (k : ℕ) : Measurable (fun D : Sample n => Zt (D i) k) := by unfold Zt; fun_prop
    have ha (k : ℕ) : Measurable (fun D : Sample n => At (D i) k) := by
      unfold At
      apply Measurable.ite _ measurable_const measurable_const
      apply measurableSet_eq_fun _ measurable_const
      fun_prop
    have hy (k : ℕ) : Measurable (fun D : Sample n => Yt (D i) k) := by unfold Yt; fun_prop
    have hr (k : ℕ) : Measurable (fun D : Sample n => R.at (D i) k) := by cases R <;> first | exact hy k | exact ha k
    fin_cases j
    · change Measurable (fun D : Sample n => (1/(n:ℝ))*γ^(t:ℕ)*kw K h c (Zt (D i) t))
      unfold kw
      apply measurable_const.mul
      apply Measurable.ite (measurableSet_eq_fun (hm _) measurable_const) measurable_const
      exact hK.1.measurable.comp ((((show Measurable EReal.toReal by fun_prop).comp (hm _)).sub_const c).abs.div_const h)
    · change Measurable (fun D : Sample n => Gam γ Tn R (D i) t)
      unfold Gam
      fun_prop
    · exact ha t
    · change Measurable (fun D : Sample n => (Zt (D i) t).toReal - c)
      exact ((show Measurable EReal.toReal by fun_prop).comp (hm _)).sub_const c
  simpa only [tauHat,llrFit,hfit,Function.comp_def] using measurable_fst.comp (hs.comp hd)
