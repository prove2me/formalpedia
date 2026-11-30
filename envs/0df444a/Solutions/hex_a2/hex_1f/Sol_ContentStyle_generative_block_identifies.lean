-- Prove2me | solution 1 for ContentStyle.generative_block_identifies
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:41:28.170585+00:00
-- url     : https://prove2.me/submissions/a0bd1213-f8e3-4450-b430-389e29330ac1

import Mathlib
import Definitions.hex_bd.hex_91.Def_ContentStyle_Basic

open MeasureTheory
open scoped ContDiff

namespace ContentStyle

theorem _root_.solution {nc ns d : ℕ} (hnc : 1 ≤ nc) (hns : 1 ≤ ns)
    (C : Set (Fin nc → ℝ)) (S : Set (Fin ns → ℝ)) (hZ : IsLatentSpace C S)
    (M : LatentModel nc ns) (f : Latent nc ns → Obs d)
    (hM : IsAugModel C S M) (hi : CondI C S f) (hii : CondII C S M) (hiii : CondIII S M)
    (Mhat : LatentModel nc ns) (fhat : Latent nc ns → Obs d)
    (hMhat : IsAugModel C S Mhat) (hihat : CondI C S fhat) (hiihat : CondII C S Mhat)
    (hiiihat : CondIII S Mhat)
    (hX : fhat '' (C ×ˢ S) = f '' (C ×ˢ S))
    (hmatch : ∀ E : Set (Obs d × Obs d), MeasurableSet E →
      obsPairProb C S M f E = obsPairProb C S Mhat fhat E) :
    BlockIdentifies C S f (fun x => (Function.invFunOn fhat (C ×ˢ S) x).1) := by
  classical
  let Z := C ×ˢ S
  have factor (M Mhat : LatentModel nc ns) (f fhat : Latent nc ns → Obs d)
      (hM : IsAugModel C S M) (hMhat : IsAugModel C S Mhat)
      (hf : CondI C S f) (hfhat : CondI C S fhat)
      (hii : CondII C S M) (hiii : CondIII S M)
      (hX : fhat '' Z = f '' Z)
      (hmatch : ∀ E : Set (Obs d × Obs d), MeasurableSet E →
        obsPairProb C S M f E = obsPairProb C S Mhat fhat E) :
      ∀ c ∈ C, ∀ s ∈ S, ∀ s' ∈ S, (Function.invFunOn fhat Z (f (c,s))).1 =
        (Function.invFunOn fhat Z (f (c,s'))).1 := by
    let X := fhat '' Z
    let k := fun x => (Function.invFunOn fhat Z x).1
    have hk : ContinuousOn k X := by
      intro x hx
      obtain ⟨U,hU,hxU,G,hG,he⟩ := hfhat.2.2 x hx
      apply (continuous_fst.continuousAt.comp_continuousWithinAt
        ((hG.continuousOn.continuousAt (hU.mem_nhds hxU)).continuousWithinAt :
          ContinuousWithinAt G X x)).congr_of_eventuallyEq_of_mem _ hx
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hxU), self_mem_nhdsWithin] with y hy hyX
      exact congrArg Prod.fst (he ⟨hy,hyX⟩)
    let hc := k ∘ f
    have hfc : ContinuousOn f Z := by
      intro z hz
      obtain ⟨U,hU,hzU,G,hG,he⟩ := hf.1 z hz
      apply ((hG.continuousOn.continuousAt (hU.mem_nhds hzU)).continuousWithinAt :
        ContinuousWithinAt G Z z).congr_of_eventuallyEq_of_mem _ hz
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hU.mem_nhds hzU), self_mem_nhdsWithin] with y hy hyZ
      exact he ⟨hy,hyZ⟩
    have hcontinuous : ContinuousOn hc Z := hk.comp hfc (by
      intro z hz
      change f z ∈ fhat '' Z
      rw [hX]
      exact ⟨z,hz,rfl⟩)
    have hinv : pairProb C S M {w | hc w.1 ≠ hc w.2} = 0 := by
      have hp : ContinuousOn (fun w : Obs d × Obs d => (k w.1,k w.2)) (X ×ˢ X) :=
        (hk.comp continuous_fst.continuousOn (fun _ h => h.1)).prodMk
          (hk.comp continuous_snd.continuousOn (fun _ h => h.2))
      obtain ⟨E,hE,he⟩ := continuousOn_iff'.mp hp _ isClosed_diagonal.isOpen_compl
      have hm := hmatch E hE.measurableSet
      have agree (x y : Obs d) (hx : x ∈ X) (hy : y ∈ X) :
          ((x,y) ∈ E ↔ k x ≠ k y) := by
        have he' := Set.ext_iff.mp he (x,y)
        simpa [Set.diagonal, hx, hy] using he'.symm
      have compare (N : LatentModel nc ns) (hN : IsAugModel C S N)
          (F : Latent nc ns → Obs d) (hF : Set.MapsTo F Z X) (hZ : MeasurableSet Z) :
          obsPairProb C S N F E = pairProb C S N {w | k (F w.1) ≠ k (F w.2)} := by
        unfold obsPairProb pairProb pairLIntegral
        apply Finset.sum_congr rfl
        intro A _
        congr 1
        apply setLIntegral_congr_fun hZ
        intro z hz
        apply congrArg (fun v : ENNReal => ENNReal.ofReal (N.pz z) * v)
        apply lintegral_congr
        intro t
        by_cases ht : merge A z.2 t ∈ S
        · have hv := agree _ _ (hF hz) (hF (show (z.1,merge A z.2 t) ∈ Z from ⟨hz.1,ht⟩))
          simp only [Set.indicator, Set.mem_setOf_eq]
          simp_rw [hv]
        · simp [(hN.2.2.2.2.2 A).2.2.2 z.2 hz.2 t ht]
      have zeroOnDomain (u : Latent nc ns → ENNReal) (hu : ∀ z ∈ Z, u z = 0) :
          ∫⁻ z in Z, u z = 0 := by
        rw [← iSup_lintegral_measurable_le_eq_lintegral]
        apply le_antisymm _ bot_le
        refine iSup_le fun g => iSup_le fun hg => iSup_le fun hgu => ?_
        apply le_of_eq
        apply lintegral_eq_zero_of_ae_eq_zero
        apply (ae_restrict_iff (measurableSet_eq_fun hg measurable_const)).2
        exact Filter.Eventually.of_forall fun z hz => le_antisymm ((hgu z).trans (hu z hz).le) bot_le
      have fittedZero : obsPairProb C S Mhat fhat E = 0 := by
        unfold obsPairProb pairLIntegral
        apply Finset.sum_eq_zero
        intro A _
        suffices H : (∫⁻ z in Z, ENNReal.ofReal (Mhat.pz z) * ∫⁻ t : A → ℝ,
            ENNReal.ofReal (Mhat.q A (restr A z.2) t) *
              (E.indicator (fun _ => 1) (fhat z,fhat (z.1,merge A z.2 t)))) = 0 by exact mul_eq_zero.mpr (Or.inr H)
        apply zeroOnDomain
        intro z hz
        suffices HH : ∀ t : A → ℝ, ENNReal.ofReal (Mhat.q A (restr A z.2) t) *
            (E.indicator (fun _ => 1) (fhat z,fhat (z.1,merge A z.2 t))) = 0 by simp [HH]
        intro t
        by_cases ht : merge A z.2 t ∈ S
        · have hzt : (z.1,merge A z.2 t) ∈ Z := ⟨hz.1,ht⟩
          have e1 : k (fhat z) = z.1 := congrArg Prod.fst (hfhat.2.1.leftInvOn_invFunOn hz)
          have e2 : k (fhat (z.1,merge A z.2 t)) = z.1 := by
            change (Function.invFunOn fhat Z _).1 = _
            rw [hfhat.2.1.leftInvOn_invFunOn hzt]
          have hn := agree _ _ ⟨z,hz,rfl⟩ ⟨_,hzt,rfl⟩
          simp [Set.indicator,hn,e1,e2]
        · simp [(hMhat.2.2.2.2.2 A).2.2.2 z.2 hz.2 t ht]
      have trueZero := hm.trans fittedZero
      have onMeasurable (hZ : MeasurableSet Z) :
          pairProb C S M {w | k (f w.1) ≠ k (f w.2)} = 0 := by
        rw [← compare M hM f (by intro z hz; change f z ∈ fhat '' Z; rw [hX]; exact ⟨z,hz,rfl⟩) hZ]
        exact trueZero
      exact onMeasurable hZ.1.measurableSet
    unfold pairProb pairLIntegral at hinv
    have each := Finset.sum_eq_zero_iff.mp hinv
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
  let k := Function.invFunOn fhat Z
  have hb : Set.BijOn k (f '' Z) Z := by
    rw [← hX]
    exact hihat.2.1.bijOn_image.symm hihat.2.1.bijOn_image.invOn_invFunOn.symm
  have hab : Set.BijOn (k ∘ f) Z Z := hb.comp hi.2.1.bijOn_image
  have hreverse : Set.BijOn (Function.invFunOn f Z ∘ fhat) Z Z := by
    apply Set.BijOn.comp _ hihat.2.1.bijOn_image
    rw [hX]
    exact hi.2.1.bijOn_image.symm hi.2.1.bijOn_image.invOn_invFunOn.symm
  let r := Function.invFunOn f Z ∘ fhat
  have cancel (z) (hz : z ∈ Z) : r ((k ∘ f) z) = z := by
    have hx : f z ∈ fhat '' Z := by rw [hX]; exact ⟨z,hz,rfl⟩
    change Function.invFunOn f Z (fhat (k (f z))) = z
    rw [show fhat (k (f z)) = f z from hihat.2.1.bijOn_image.surjOn.rightInvOn_invFunOn hx]
    exact hi.2.1.leftInvOn_invFunOn hz
  by_cases hs : S.Nonempty
  · obtain ⟨s,hs⟩ := hs
    let a := fun c => (k (f (c,s))).1
    let b := fun c => (r (c,s)).1
    suffices H : (∀ z ∈ Z, (k (f z)).1 = a z.1) ∧ (∀ z ∈ Z, (r z).1 = b z.1) by
      refine ⟨a, ?_, H.1⟩
      have hleft (c) (hc : c ∈ C) : b (a c) = c := by
        have hz : (c,s) ∈ Z := ⟨hc,hs⟩
        exact (H.2 _ (hab.mapsTo hz)).symm.trans (congrArg Prod.fst (cancel _ hz))
      intro c hc c' hc' he
      exact (hleft c hc).symm.trans ((congrArg b he).trans (hleft c' hc'))
    constructor
    · intro z hz
      exact factor M Mhat f fhat hM hMhat hi hihat hii hiii hX hmatch z.1 hz.1 z.2 hz.2 s hs
    · intro z hz
      exact factor Mhat M fhat f hMhat hM hihat hi hiihat hiiihat hX.symm
        (fun E hm => (hmatch E hm).symm) z.1 hz.1 z.2 hz.2 s hs
  · exact ⟨id, Set.injOn_id C, fun z hz => (hs ⟨z.2,hz.2⟩).elim⟩

end ContentStyle
