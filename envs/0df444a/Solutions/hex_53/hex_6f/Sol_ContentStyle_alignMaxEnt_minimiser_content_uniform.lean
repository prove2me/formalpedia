-- Prove2me | solution 1 for ContentStyle.alignMaxEnt_minimiser_content_uniform
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T22:22:20.500732+00:00
-- url     : https://prove2.me/submissions/ff46d4ad-4b9c-4ee3-8ccf-87dbfc7e1ae0

import Mathlib
import Definitions.hex_bd.hex_91.Def_ContentStyle_Basic

open MeasureTheory
open scoped ContDiff

namespace ContentStyle

theorem _root_.solution {nc ns d : ℕ} (hnc : 1 ≤ nc) (hns : 1 ≤ ns)
    (C : Set (Fin nc → ℝ)) (S : Set (Fin ns → ℝ)) (hZ : IsLatentSpace C S)
    (M : LatentModel nc ns) (f : Latent nc ns → Obs d)
    (hM : IsAugModel C S M) (hi : CondI C S f) (hii : CondII C S M) (hiii : CondIII S M)
    (g : Obs d → (Fin nc → ℝ)) (hg : SmoothOnSet (f '' (C ×ˢ S)) g)
    (hcube : Set.MapsTo g (f '' (C ×ˢ S)) (cube nc))
    (hzero : alignMaxEntLoss C S M f g = 0) :
    (∀ c ∈ C, ∀ s ∈ S, ∀ s' ∈ S, g (f (c, s)) = g (f (c, s'))) ∧
      (latentLaw C S M).map (fun z => g (f z)) = volume.restrict (cube nc) := by
  classical
  have hmass : IsProbabilityMeasure (latentLaw C S M) := by
    constructor
    simpa [latentLaw, withDensity_apply _ MeasurableSet.univ] using hM.2.2.1
  have hvol : volume (cube nc) = 1 := by
    simp [cube, volume_pi_pi, Real.volume_Ioo]
  have hopen : IsOpen (cube nc) := isOpen_set_pi Set.finite_univ (fun i _ => isOpen_Ioo)
  have hunif : diffEntropy (volume.restrict (cube nc)) = 0 := by
    rw [diffEntropy, if_pos Measure.absolutelyContinuous_restrict]
    have hz : (fun x => Real.negMulLog (((volume.restrict (cube nc)).rnDeriv volume x).toReal))
        =ᵐ[volume] 0 := by
      filter_upwards [Measure.rnDeriv_restrict_self volume hopen.measurableSet] with x hx
      by_cases h : x ∈ cube nc <;> simp [hx,Set.indicator,h]
    have hp : (∫⁻ x, ENNReal.ofReal (Real.negMulLog (((volume.restrict (cube nc)).rnDeriv volume x).toReal))) = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (by filter_upwards [hz] with x hx; simpa using congrArg ENNReal.ofReal hx)
    have hn : (∫⁻ x, ENNReal.ofReal (-Real.negMulLog (((volume.restrict (cube nc)).rnDeriv volume x).toReal))) = 0 :=
      lintegral_eq_zero_of_ae_eq_zero (by filter_upwards [hz] with x hx; simpa using congrArg (fun a : ℝ => ENNReal.ofReal (-a)) hx)
    simp [hp,hn]
  have hae : ∀ᵐ z ∂(latentLaw C S M), z ∈ C ×ˢ S :=
    (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hZ.1.measurableSet)
  have uniform (μ : Measure (Fin nc → ℝ)) [IsProbabilityMeasure μ]
      (hs : ∀ᵐ x ∂μ, x ∈ cube nc) (hn : 0 ≤ diffEntropy μ) :
      μ = volume.restrict (cube nc) := by
    unfold diffEntropy at hn
    split_ifs at hn with hac
    · have rev := EReal.add_le_of_le_sub hn
      rw [zero_add] at rev
      have rev' := EReal.coe_ennreal_le_coe_ennreal_iff.mp rev
      let r := μ.rnDeriv volume
      let e := fun x => Real.negMulLog (r x).toReal
      let b := (cube nc).indicator (fun _ => (1 : ENNReal))
      have hb : Measurable b := measurable_const.indicator hopen.measurableSet
      have hr : Measurable r := Measure.measurable_rnDeriv _ _
      have he : Measurable e := Real.continuous_negMulLog.measurable.comp hr.ennreal_toReal
      have hpoint : ∀ᵐ x ∂volume, ENNReal.ofReal (e x) + r x ≤ b x + ENNReal.ofReal (-e x) := by
        filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae volume hs, μ.rnDeriv_lt_top volume] with x hx hf
        by_cases h : x ∈ cube nc
        · rw [show b x = 1 from Set.indicator_of_mem h _, ← ENNReal.ofReal_toReal (show r x ≠ ⊤ from hf.ne)]
          have ht : e x ≤ 1 - (r x).toReal := Real.negMulLog_le_one_sub_self ENNReal.toReal_nonneg
          by_cases hpos : 0 ≤ e x
          · rw [← ENNReal.ofReal_add hpos ENNReal.toReal_nonneg]
            exact (ENNReal.ofReal_le_ofReal (show e x + (r x).toReal ≤ 1 by linarith)).trans (by simp)
          · rw [ENNReal.ofReal_of_nonpos (le_of_not_ge hpos), zero_add, ← ENNReal.ofReal_one,
              ← ENNReal.ofReal_add zero_le_one (neg_nonneg.mpr (le_of_not_ge hpos))]
            exact ENNReal.ofReal_le_ofReal (by linarith)
        · have hz : r x = 0 := not_ne_iff.mp (fun hn => h (hx hn))
          simp [e, b, hz, h]
      have hi : ∫⁻ x, b x = 1 := by simp [b, lintegral_indicator hopen.measurableSet, hvol]
      have mass : ∫⁻ x, r x = 1 := (Measure.lintegral_rnDeriv hac).trans measure_univ
      have mp : Measurable (fun x => ENNReal.ofReal (e x)) := ENNReal.measurable_ofReal.comp he
      have mn : Measurable (fun x => ENNReal.ofReal (-e x)) := ENNReal.measurable_ofReal.comp he.neg
      have posbound : (∫⁻ x, ENNReal.ofReal (e x)) ≤ 1 := by
        rw [← hi]
        apply lintegral_mono_ae
        filter_upwards [Measure.ae_rnDeriv_ne_zero_imp_of_ae volume hs] with x hx
        by_cases h : x ∈ cube nc
        · rw [show b x = 1 from Set.indicator_of_mem h _, ← ENNReal.ofReal_one]
          apply ENNReal.ofReal_le_ofReal
          exact (Real.negMulLog_le_one_sub_self ENNReal.toReal_nonneg).trans
            (sub_le_self _ ENNReal.toReal_nonneg)
        · have hz : r x = 0 := not_ne_iff.mp (fun hn => h (hx hn))
          simp [e,b,hz,h]
      have eqp := ae_eq_of_ae_le_of_lintegral_le hpoint (by
        rw [lintegral_add_left mp,mass]
        exact ENNReal.add_ne_top.mpr ⟨ne_top_of_le_ne_top ENNReal.one_ne_top posbound, ENNReal.one_ne_top⟩)
        (hb.add mn).aemeasurable (by
          rw [lintegral_add_left hb, lintegral_add_left mp,hi,mass,add_comm (1 : ENNReal)]
          exact add_le_add_left rev' _)
      have dens : r =ᵐ[volume] b := by
        filter_upwards [eqp, Measure.ae_rnDeriv_ne_zero_imp_of_ae volume hs, μ.rnDeriv_lt_top volume] with x hx hsx hf
        change ENNReal.ofReal (e x) + r x = b x + ENNReal.ofReal (-e x) at hx
        by_cases h : x ∈ cube nc
        · have hb1 : b x = 1 := Set.indicator_of_mem h _
          rw [hb1] at hx ⊢
          have hh := congrArg ENNReal.toReal hx
          rw [ENNReal.toReal_add ENNReal.ofReal_ne_top hf.ne,
            ENNReal.toReal_add ENNReal.one_ne_top ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal', ENNReal.toReal_ofReal', ENNReal.toReal_one] at hh
          have ht : (r x).toReal = 1 := by
            by_contra hne
            have strict : e x < 1 - (r x).toReal := Real.negMulLog_lt_one_sub_self ENNReal.toReal_nonneg hne
            rcases le_total 0 (e x) with hp | hp
            · rw [max_eq_left hp, max_eq_right (neg_nonpos.mpr hp)] at hh
              linarith
            · rw [max_eq_right hp, max_eq_left (neg_nonneg.mpr hp)] at hh
              linarith
          rw [← ENNReal.ofReal_toReal (show r x ≠ ⊤ from hf.ne), ht, ENNReal.ofReal_one]
        · have hz : r x = 0 := not_ne_iff.mp (fun hn => h (hsx hn))
          simp [b,h,hz]
      calc
        μ = volume.withDensity r := (Measure.withDensity_rnDeriv_eq _ _ hac).symm
        _ = volume.withDensity b := withDensity_congr_ae dens
        _ = _ := withDensity_indicator_one hopen.measurableSet
    · simp at hn
  unfold alignMaxEntLoss at hzero
  split_ifs at hzero with hm
  · have hs : ∀ᵐ x ∂(latentLaw C S M).map (fun z => g (f z)), x ∈ cube nc := by
      apply (ae_map_iff hm hopen.measurableSet).mpr
      filter_upwards [hae] with z hz using hcube ⟨z,hz,rfl⟩
    letI := Measure.isProbabilityMeasure_map hm
    have hu := uniform _ hs ((EReal.coe_ennreal_nonneg _).trans (EReal.sub_nonpos.mp hzero.le))
    rw [hu,hunif,sub_zero] at hzero
    have halign := EReal.coe_ennreal_eq_zero.mp hzero
    refine ⟨?_,hu⟩
    have distCont {X : Type} [TopologicalSpace X] {p : X} {u v : X → Fin nc → ℝ}
        (hu : ContinuousAt u p) (hv : ContinuousAt v p) :
        ContinuousAt (fun b => sqDist (u b) (v b)) p := by
      have cc : Continuous (fun w : (Fin nc → ℝ) × (Fin nc → ℝ) => sqDist w.1 w.2) :=
        continuous_finsetSum _ fun i _ => (((continuous_apply i).comp continuous_fst).sub
          ((continuous_apply i).comp continuous_snd)).pow 2
      exact (cc.continuousAt (x := (u p,v p))).comp (f := fun t => (u t,v t)) (x := p) (hu.prodMk hv)
    let Z := C ×ˢ S
    let hc := fun z => g (f z)
    have cont {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup F] [NormedSpace ℝ F] {T : Set E} {u : E → F}
        (h : SmoothOnSet T u) : ContinuousOn u T := by
      intro x hx
      obtain ⟨U,hU,hxU,G,hG,he⟩ := h x hx
      apply ((hG.continuousOn.continuousAt (hU.mem_nhds hxU)).continuousWithinAt :
        ContinuousWithinAt G T x).congr_of_eventuallyEq_of_mem _ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y hy hyT
      exact he ⟨hy,hyT⟩
    have hcontinuous : ContinuousOn hc Z :=
      (cont hg).comp (cont hi.1) (Set.mapsTo_image f Z)
    have style : ∀ c ∈ C, ∀ s ∈ S, ∀ s' ∈ S, hc (c,s) = hc (c,s') := by
      unfold pairLIntegral at halign
      have each := Finset.sum_eq_zero_iff.mp halign
      intro c hcC s hs s' hs'
      have hcont := hZ.1.continuousOn_iff.mp hcontinuous
      have step (l : Fin ns) (x : Fin ns → ℝ) (hx : x ∈ S) :
          ∀ᶠ p : (Fin ns → ℝ) × (Fin ns → ℝ) in nhds (x,x),
            hc (c,p.1) = hc (c,Function.update p.1 l (p.2 l)) := by
        obtain ⟨A, hl, hp, hsm, hpos⟩ := hiii l
        have hz := (mul_eq_zero.mp (each A (Finset.mem_univ A))).resolve_left
          (ne_of_gt (ENNReal.ofReal_pos.mpr hp))
        let g (p : Latent nc ns × (A → ℝ)) : Latent nc ns := (p.1.1, merge A p.1.2 p.2)
        have cg : Continuous g := by
          apply Continuous.prodMk (continuous_fst.comp continuous_fst)
          apply continuous_pi
          intro i
          by_cases hi : i ∈ A <;> simp only [merge, hi, dite_true, dite_false]
          · exact (continuous_apply _).comp continuous_snd
          · exact (continuous_apply _).comp (continuous_snd.comp continuous_fst)
        have cr : Continuous (restr A) := continuous_pi fun i => continuous_apply i.val
        have mr (z : Fin ns → ℝ) (t : A → ℝ) : restr A (merge A z t) = t := by
          ext i
          simp [restr, merge, i.property]
        let q (p : Latent nc ns × (A → ℝ)) := M.q A (restr A p.1.2) p.2
        have cq (p) (h1 : p.1 ∈ C ×ˢ S) (h2 : g p ∈ C ×ˢ S) : ContinuousAt q p := by
          let a (b : Latent nc ns × (A → ℝ)) := (restr A b.1.2,b.2)
          have ca : Continuous a := (cr.comp (continuous_snd.comp continuous_fst)).prodMk continuous_snd
          apply Filter.Tendsto.comp (hsm.continuousOn (a p) ⟨⟨_,h1.2,rfl⟩,⟨_,h2.2,mr _ _⟩⟩)
            (f := a)
          apply tendsto_nhdsWithin_iff.mpr
          refine ⟨ca.continuousAt, ?_⟩
          filter_upwards [continuous_fst.continuousAt (hZ.1.mem_nhds h1),
            cg.continuousAt (hZ.1.mem_nhds h2)] with b hb hb'
          exact ⟨⟨_,hb.2,rfl⟩,⟨_,hb'.2,mr _ _⟩⟩
        have agree (p) (h1 : p.1 ∈ C ×ˢ S) (h2 : g p ∈ C ×ˢ S) (hq : 0 < q p) :
            hc p.1 = hc (g p) := by
          by_contra hn
          let D := fun b => sqDist (hc b.1) (hc (g b))
          have hd : 0 < D p := by
            obtain ⟨i,hi⟩ := Function.ne_iff.mp hn
            exact Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i,Finset.mem_univ _,sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
          have cd : ContinuousAt D p := by
            apply distCont (u := fun b => hc b.1) (v := fun b => hc (g b))
            · exact (hcont h1).comp continuous_fst.continuousAt
            · exact (hcont h2).comp cg.continuousAt
          let k := q p * D p / 2
          have hk : 0 < k := half_pos (mul_pos hq hd)
          have ev : ∀ᶠ b in nhds p, b.1 ∈ C ×ˢ S ∧ k < q b * D b := by
            have e1 : ∀ᶠ b in nhds p, b.1 ∈ C ×ˢ S := continuous_fst.continuousAt (hZ.1.mem_nhds h1)
            exact e1.and
              (((cq p h1 h2).mul cd).eventually (lt_mem_nhds (half_lt_self (mul_pos hq hd))))
          obtain ⟨U,V,hU,hu,hV,hv,hrect⟩ := mem_nhds_prod_iff'.mp ev
          let K := ENNReal.ofReal k * volume V
          have hK : 0 < K := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hk).ne' (hV.measure_pos volume ⟨_,hv⟩).ne'
          have bound : ∫⁻ z in C ×ˢ S, U.indicator (fun z => ENNReal.ofReal (M.pz z) * K) z = 0 := by
            apply le_antisymm _ zero_le
            rw [← hz]
            apply lintegral_mono
            intro z
            by_cases hzU : z ∈ U
            · rw [Set.indicator_of_mem hzU]
              apply mul_le_mul_right
              calc
                K = ∫⁻ t in V, ENNReal.ofReal k := by simp [K]
                _ ≤ _ := by
                  apply le_trans _ (setLIntegral_le_lintegral V _)
                  apply setLIntegral_mono' hV.measurableSet
                  intro t ht
                  have hlt := (hrect (a := (z,t)) ⟨hzU,ht⟩).2
                  change ENNReal.ofReal k ≤ ENNReal.ofReal (q (z,t)) * ENNReal.ofReal (D (z,t))
                  rw [← ENNReal.ofReal_mul (hM.2.2.2.2.2 A |>.2.1 _ ⟨z.2,(hrect (a := (z,t)) ⟨hzU,ht⟩).1.2,rfl⟩ t)]
                  exact ENNReal.ofReal_le_ofReal hlt.le
            · simp [Set.indicator_of_notMem hzU]
          have ha := (lintegral_eq_zero_iff ((ENNReal.measurable_ofReal.comp hM.1).mul
            (measurable_const (a := K)) |>.indicator hU.measurableSet)).mp bound
          have hnull : ∀ᵐ z ∂volume.restrict (C ×ˢ S), z ∉ U := by
            filter_upwards [ha,hii.2] with z he hpos hzU
            exact (ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hpos).ne' hK.ne').ne' (by simpa [hzU] using he)
          have sub : U ⊆ C ×ˢ S := fun z hzU => (hrect (a := (z,p.2)) ⟨hzU,hv⟩).1
          rw [ae_iff] at hnull
          simpa [Measure.restrict_apply hU.measurableSet, Set.inter_eq_left.mpr sub,
            (hU.measure_pos volume ⟨_,hu⟩).ne'] using hnull
        let F (b : (Fin ns → ℝ) × (Fin ns → ℝ)) := ((c,b.1), restr A (Function.update b.1 l (b.2 l)))
        have cF : Continuous F := (continuous_const.prodMk continuous_fst).prodMk
          (cr.comp (continuous_fst.update l ((continuous_apply l).comp continuous_snd)))
        have gF (b) : g (F b) = (c,Function.update b.1 l (b.2 l)) := by
          refine Prod.ext ?_ ?_
          · rfl
          funext i
          by_cases hi : i ∈ A
          · simp [g,F,merge,restr,hi]
          · have hil : i ≠ l := fun h => hi (h ▸ hl)
            simp [g,F,merge,restr,hi,Function.update_of_ne hil]
        have h1 : (F (x,x)).1 ∈ C ×ˢ S := ⟨hcC,hx⟩
        have h2 : g (F (x,x)) ∈ C ×ˢ S := by simpa [gF] using h1
        obtain ⟨O,_,ha,ho⟩ := hpos (restr A x) ⟨x,hx,rfl⟩
        have hq : 0 < q (F (x,x)) := by simpa [q,F] using ho _ ha
        have e1 : ∀ᶠ b in nhds (x,x), (F b).1 ∈ C ×ˢ S :=
          (continuous_fst.comp cF).continuousAt (hZ.1.mem_nhds h1)
        have e2 : ∀ᶠ b in nhds (x,x), g (F b) ∈ C ×ˢ S :=
          (cg.comp cF).continuousAt (hZ.1.mem_nhds h2)
        have e3 : ∀ᶠ b in nhds (x,x), 0 < q (F b) :=
          ((cq _ h1 h2).comp cF.continuousAt).eventually (lt_mem_nhds hq)
        filter_upwards [e1,e2,e3] with b hb hb' hq'
        simpa only [gF] using agree (F b) hb hb' hq'
      have loc (x : Fin ns → ℝ) (hx : x ∈ S) : ∀ᶠ y in nhds x, hc (c,y) = hc (c,x) := by
        let f (B : Finset (Fin ns)) (y : Fin ns → ℝ) := fun i => if i ∈ B then y i else x i
        have h (B : Finset (Fin ns)) : ∀ᶠ y in nhds x, hc (c,f B y) = hc (c,x) := by
          induction B using Finset.induction_on with
          | empty => simp [f]
          | @insert i B hi ih =>
            have cf : Continuous (f B) := continuous_pi fun j => by
              by_cases hj : j ∈ B <;> simp [f,hj,continuous_apply,continuous_const]
            have fx : f B x = x := by funext j; simp [f]
            have e := (cf.prodMk continuous_id).continuousAt (x := x) |>.eventually
              (show ∀ᶠ p in nhds (f B x,x), hc (c,p.1) = hc (c,Function.update p.1 i (p.2 i)) by
                rw [fx]; exact step i x hx)
            filter_upwards [ih,e] with y hy he
            have eqn : f (insert i B) y = Function.update (f B y) i (y i) := by
              funext j
              by_cases hj : j = i <;> simp [f,hj,Function.update_of_ne]
            exact (congrArg (fun v => hc (c,v)) eqn).trans (he.symm.trans hy)
        simpa [f] using h Finset.univ
      letI : SimplyConnectedSpace (C ×ˢ S : Set (Latent nc ns)) := hZ.2
      have hlocal : IsLocallyConstant (fun z : (C ×ˢ S : Set (Latent nc ns)) => hc (c,z.val.2)) := by
        apply (IsLocallyConstant.iff_eventually_eq _).2
        intro z
        exact (continuous_snd.comp continuous_subtype_val).continuousAt.eventually (loc _ z.property.2)
      exact hlocal.apply_eq_of_preconnectedSpace ⟨(c,s),hcC,hs⟩ ⟨(c,s'),hcC,hs'⟩
    exact style
  · simp at hzero

end ContentStyle
