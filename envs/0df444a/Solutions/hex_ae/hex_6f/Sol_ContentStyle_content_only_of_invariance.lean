-- Prove2me | solution 1 for ContentStyle.content_only_of_invariance
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:39:54.397682+00:00
-- url     : https://prove2.me/submissions/473d67ab-ff5f-4e65-85b4-7a714ca7c52a

import Mathlib
import Definitions.hex_bd.hex_91.Def_ContentStyle_Basic

open MeasureTheory
open scoped ContDiff

namespace ContentStyle

theorem _root_.solution {nc ns : ℕ}
    (C : Set (Fin nc → ℝ)) (S : Set (Fin ns → ℝ)) (hZ : IsLatentSpace C S)
    (M : LatentModel nc ns) (hM : IsAugModel C S M) (hii : CondII C S M) (hiii : CondIII S M)
    (hc : Latent nc ns → (Fin nc → ℝ)) (hsmooth : ContDiffOn ℝ ∞ hc (C ×ˢ S))
    (hinv : pairProb C S M {w | hc w.1 ≠ hc w.2} = 0) :
    ∀ c ∈ C, ∀ s ∈ S, ∀ s' ∈ S, hc (c, s) = hc (c, s') := by
  classical
  
  unfold pairProb pairLIntegral at hinv
  have each := Finset.sum_eq_zero_iff.mp hinv
  intro c hcC s hs s' hs'
  have hcont := hZ.1.continuousOn_iff.mp hsmooth.continuousOn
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
      let k := q p / 2
      have hk : 0 < k := half_pos hq
      have ev : ∀ᶠ b in nhds p, b.1 ∈ C ×ˢ S ∧ k < q b ∧ hc b.1 ≠ hc (g b) := by
        have e1 : ∀ᶠ b in nhds p, b.1 ∈ C ×ˢ S := continuous_fst.continuousAt (hZ.1.mem_nhds h1)
        exact e1.and (((cq p h1 h2).eventually (lt_mem_nhds (half_lt_self hq))).and
          ((((hcont h1).comp continuous_fst.continuousAt).ne_iff_eventually_ne
            ((hcont h2).comp cg.continuousAt)).mp hn))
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
              obtain ⟨_, hlt, hne⟩ := hrect (a := (z,t)) ⟨hzU,ht⟩
              simp only [Set.indicator_of_mem (show (z,z.1,merge A z.2 t) ∈ {w | hc w.1 ≠ hc w.2} from hne), mul_one]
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

end ContentStyle
