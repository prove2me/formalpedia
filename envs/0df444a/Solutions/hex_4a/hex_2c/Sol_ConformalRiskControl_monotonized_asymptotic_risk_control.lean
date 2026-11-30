-- Prove2me | solution 1 for ConformalRiskControl.monotonized_asymptotic_risk_control
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:17:49.995221+00:00
-- url     : https://prove2.me/submissions/e41d0298-5f0d-488a-a917-757f7977863c

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] (Λ : Set ℝ) (hΛ : IsCompact Λ)
    (hΛne : Λ.Nonempty) (B α : ℝ) (hαB : α < B) (L : ℕ → Ω → ℝ → ℝ) (hiid : IsIID P Λ L)
    (hrc : ∀ i ω, IsRightContOn Λ (L i ω)) (lo : ℝ) (hlo : ∀ᵐ ω ∂P, ∀ i, ∀ x ∈ Λ, lo ≤ L i ω x)
    (h5 : ∀ᵐ ω ∂P, ∀ i, LossBounds Λ B α (L i ω)) :
    limsup (fun n : ℕ => upperExp P B (fun ω => L n ω (lhatPlus Λ α (fun i : Fin n => L i ω))))
      atTop ≤ (α : EReal) := by
  classical
  have tailBound (ω : Ω) (hω : ∀ i, LossBounds Λ B α (L i ω)) (m : ℕ) (hm : 0 < m) (x : ℝ)
      (hx : x ∈ Λ) (hgood : supRight Λ (empRisk (fun i : Fin m => L i ω)) x ≤ α) :
      ∀ t ∈ Λ, x ≤ t → empRisk (fun i : Fin m => L i ω) t ≤ α := by
    intro t ht hxt
    apply le_trans _ hgood
    unfold supRight
    apply le_ciSup (f := fun u : {t : ℝ // t ∈ Λ ∧ x ≤ t} => empRisk (fun i : Fin m => L i ω) u) (c := (⟨t,ht,hxt⟩ : {t : ℝ // t ∈ Λ ∧ x ≤ t}))
    refine ⟨B, ?_⟩
    rintro _ ⟨u,rfl⟩
    apply (div_le_iff₀ (by exact_mod_cast hm : (0:ℝ) < m)).2
    calc
      _ ≤ ∑ _i : Fin m, B := Finset.sum_le_sum fun i _ => (hω i).1 _ u.2.1
      _ = _ := by simp [mul_comm]
  have selectedTail (ω : Ω) (hb : ∀ i, LossBounds Λ B α (L i ω)) (m : ℕ) (hm : 0 < m) :
      let x := lhatPlus Λ α (fun i : Fin m => L i ω)
      x ∈ Λ ∧ ∀ t ∈ Λ, x ≤ t → empRisk (fun i : Fin m => L i ω) t ≤ α := by
    let f := empRisk (fun i : Fin m => L i ω)
    let S := {x ∈ Λ | supRight Λ f x ≤ α}
    have top := hΛ.sSup_mem hΛne
    have ftop : f (sSup Λ) ≤ α := by
      apply (div_le_iff₀ (Nat.cast_pos.mpr hm : (0:ℝ) < m)).2
      calc
        _ ≤ ∑ _i : Fin m, α := Finset.sum_le_sum fun i _ => (hb i).2
        _ = _ := by simp [mul_comm]
    have ne : S.Nonempty := by
      refine ⟨_,top,?_⟩
      letI : Nonempty {t : ℝ // t ∈ Λ ∧ sSup Λ ≤ t} := ⟨⟨_,top,le_rfl⟩⟩
      apply ciSup_le
      intro t
      change f t.val ≤ α
      rw [le_antisymm (le_csSup hΛ.bddAbove t.2.1) t.2.2]
      exact ftop
    have sub : S ⊆ Λ := fun _ h => h.1
    have bd := hΛ.bddBelow.mono sub
    have cl := csInf_mem_closure ne bd
    have hx := (closure_minimal sub hΛ.isClosed) cl
    change (if S.Nonempty then sInf S else sSup Λ) ∈ Λ ∧ _
    simp only [lhatPlus, infOrMax, show {x ∈ Λ | supRight Λ (empRisk (fun i : Fin m => L i ω)) x ≤ α} = S from rfl, if_pos ne]
    refine ⟨hx,?_⟩
    intro t ht hxt
    rcases eq_or_lt_of_le hxt with rfl|hlt
    · have rc : ContinuousWithinAt f (Λ ∩ Set.Ici (sInf S)) (sInf S) := by
        apply ContinuousWithinAt.div_const
        exact tendsto_finsetSum _ fun i _ => (hrc i ω _ hx).tendsto
      exact (rc.mono (show S ⊆ Λ ∩ Set.Ici (sInf S) from fun _ h => ⟨sub h, csInf_le bd h⟩)).closure_le cl continuousWithinAt_const
        (fun t h => tailBound ω hb m hm t h.1 h.2 t h.1 le_rfl)
    · obtain ⟨u,hu,hut⟩ := exists_lt_of_csInf_lt ne hlt
      exact tailBound ω hb m hm u hu.1 hu.2 t ht hut.le
  let R (x : ℝ) := ∫ ω, L 0 ω x ∂P
  have deviation (m : ℕ) (hm : 0 < m) (x : Λ) (δ : ℝ) (hδ : 0 < δ)
      (hr : α + δ ≤ R x) :
      P {ω | empRisk (fun i : Fin m => L i ω) x ≤ α} ≤
        ENNReal.ofReal (((B-lo)/2)^2 / ((m:ℝ)*δ^2)) := by
    let X (i : Fin m) (ω : Ω) := L i ω x
    have bound (i : Fin m) : ∀ᵐ ω ∂P, X i ω ∈ Set.Icc lo B := by
      filter_upwards [hlo,h5] with ω hl hb using ⟨hl i x x.2,(hb i).1 x x.2⟩
    have lp (i : Fin m) : MemLp (X i) 2 P :=
      memLp_of_bounded (bound i) (hiid.1 i x x.2).aestronglyMeasurable _
    have ev : Measurable (fun z : Λ → ℝ => z x) := measurable_pi_apply x
    have mean (i : Fin m) : ∫ ω, X i ω ∂P = R x :=
      ((hiid.2.2 i 0).comp ev).integral_eq
    let S := ∑ i : Fin m, X i
    have sm : ∫ ω, S ω ∂P = (m:ℝ)*R x := by
      simp only [S,Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (lp i).integrable (by norm_num)]
      simp [mean]
    have vr : variance S P ≤ (m:ℝ)*((B-lo)/2)^2 := by
      rw [show variance S P = ∑ i : Fin m, variance (X i) P from
        IndepFun.variance_sum (fun i _ => lp i) (fun i _ j _ hij =>
          (hiid.2.1.indepFun (Fin.val_ne_of_ne hij)).comp ev ev)]
      simpa using Finset.sum_le_sum (s := (Finset.univ : Finset (Fin m))) (fun i _ =>
        variance_le_sq_of_bounded (bound i) (hiid.1 i x x.2).aemeasurable)
    have mp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm
    calc
      _ ≤ P {ω | (m:ℝ)*δ ≤ |S ω - ∫ w, S w ∂P|} := by
        apply measure_mono
        intro ω hw
        change (∑ i : Fin m, X i ω) / m ≤ α at hw
        change (m:ℝ)*δ ≤ |S ω - ∫ w, S w ∂P|
        rw [sm]
        apply le_trans _ (neg_le_abs _)
        simp only [S, Finset.sum_apply]
        nlinarith [(div_le_iff₀ mp).1 hw, mul_le_mul_of_nonneg_left hr mp.le]
      _ ≤ _ := (meas_ge_le_variance_div_sq (X := S) (memLp_finsetSum' _ (fun i _ => lp i)) (mul_pos mp hδ)).trans (by
        apply ENNReal.ofReal_le_ofReal
        apply (div_le_iff₀ (sq_pos_of_pos (mul_pos mp hδ))).2
        exact vr.trans_eq (by field_simp [mp.ne',hδ.ne'] <;> ring))
  let sel (m : ℕ) (ω : Ω) := lhatPlus Λ α (fun i : Fin m => L i ω)
  have selectedDeviation (m : ℕ) (hm : 0 < m) (δ : ℝ) (hδ : 0 < δ) :
      P {ω | α + δ ≤ R (sel m ω)} ≤ ENNReal.ofReal (((B-lo)/2)^2 / ((m:ℝ)*δ^2)) := by
    let D := {t ∈ Λ | α + δ ≤ R t}
    let C := ENNReal.ofReal (((B-lo)/2)^2 / ((m:ℝ)*δ^2))
    have fixed (t : ℝ) (ht : t ∈ D) : P {ω | sel m ω ≤ t} ≤ C := by
      apply le_trans _ (deviation m hm ⟨t,ht.1⟩ δ hδ ht.2)
      apply measure_mono_ae
      filter_upwards [h5] with ω hb using fun h => (selectedTail ω hb m hm).2 t ht.1 h
    by_cases ne : D.Nonempty
    · have bd := hΛ.bddAbove.mono (show D ⊆ Λ from fun _ h => h.1)
      by_cases ht : sSup D ∈ D
      · apply le_trans _ (fixed _ ht)
        apply measure_mono_ae
        filter_upwards [h5] with ω hb using fun h =>
          le_csSup bd (show sel m ω ∈ D from ⟨(selectedTail ω hb m hm).1,h⟩)
      · obtain ⟨u,hu,hlim,huD⟩ := exists_seq_tendsto_sSup ne bd
        let A (k : ℕ) := {ω | sel m ω ≤ u k}
        have mon : Monotone A := fun i j hij ω hω => le_trans hω (hu hij)
        calc
          _ ≤ P (⋃ k, A k) := by
            apply measure_mono_ae
            filter_upwards [h5] with ω hb
            intro h
            have hx : sel m ω ∈ D := ⟨(selectedTail ω hb m hm).1,h⟩
            have lt := lt_of_le_of_ne (le_csSup bd hx) (fun he => ht (he ▸ hx))
            obtain ⟨k,hk⟩ := (hlim.eventually (lt_mem_nhds lt)).exists
            exact Set.mem_iUnion.mpr ⟨k,hk.le⟩
          _ = _ := mon.measure_iUnion
          _ ≤ _ := iSup_le fun k => fixed _ (huD k)
    · have hz : P {ω | α + δ ≤ R (sel m ω)} ≤ P ∅ := by
        apply measure_mono_ae
        filter_upwards [h5] with ω hb using fun h =>
          (ne ⟨_,(selectedTail ω hb m hm).1,h⟩).elim
      simpa using hz.trans (show P ∅ ≤ C by simp)
  have htop : sSup Λ ∈ Λ := hΛ.sSup_mem hΛne
  let top : Λ := ⟨sSup Λ, htop⟩
  let d (q : ℚ) : Λ :=
    if hq : (Λ ∩ Set.Iic (q : ℝ)).Nonempty then
      ⟨sSup (Λ ∩ Set.Iic (q : ℝ)), ((hΛ.inter_right isClosed_Iic).sSup_mem hq).1⟩
    else
      top
  have hd_sandwich {x : ℝ} (hx : x ∈ Λ) {q : ℚ} (hxq : x ≤ (q : ℝ)) :
      x ≤ (d q : ℝ) ∧ (d q : ℝ) ≤ (q : ℝ) := by
    have hne_q : (Λ ∩ Set.Iic (q : ℝ)).Nonempty := ⟨x, hx, hxq⟩
    have hcomp_q : IsCompact (Λ ∩ Set.Iic (q : ℝ)) := hΛ.inter_right isClosed_Iic
    have hd_eq : (d q : ℝ) = sSup (Λ ∩ Set.Iic (q : ℝ)) := by dsimp [d]; rw [dif_pos hne_q]
    rw [hd_eq]
    exact ⟨le_csSup hcomp_q.bddAbove ⟨hx, hxq⟩, (hcomp_q.sSup_mem hne_q).2⟩
  let Z (m : ℕ) (ω : Ω) (i : Fin m) (x : Λ) := L i ω x
  let good {m : ℕ} (z : Fin m → Λ → ℝ) (q : ℚ) :=
    ∀ r : ℚ, (d q : ℝ) ≤ d r → (∑ i, z i (d r)) / (m:ℝ) ≤ α
  let T {m : ℕ} (z : Fin m → Λ → ℝ) := ⨅ q : ℚ, if good z q then (d q : ℝ) else (top : ℝ)
  have mT (m : ℕ) : Measurable (T (m := m)) := by
    apply Measurable.iInf
    intro q
    apply Measurable.ite _ measurable_const measurable_const
    change MeasurableSet {z : Fin m → Λ → ℝ | ∀ r : ℚ, _}
    simp only [Set.setOf_forall]
    apply MeasurableSet.iInter
    intro r
    apply MeasurableSet.iInter
    intro _
    apply measurableSet_le _ measurable_const
    exact (Finset.measurable_fun_sum _ fun i _ => (measurable_pi_apply (d r)).comp (measurable_pi_apply i)).div_const _
  have eqT (m : ℕ) (hm : 0 < m) (ω : Ω) (hb : ∀ i, LossBounds Λ B α (L i ω)) :
      T (Z m ω) = sel m ω := by
    let x := sel m ω
    let f := empRisk (fun i : Fin m => L i ω)
    obtain ⟨hx,tail⟩ := selectedTail ω hb m hm
    have bd : BddBelow (Set.range (fun q : ℚ => if good (Z m ω) q then (d q : ℝ) else (top : ℝ))) := by
      apply hΛ.bddBelow.mono
      rintro _ ⟨q,rfl⟩
      change (if good (Z m ω) q then (d q : ℝ) else (top : ℝ)) ∈ Λ
      split_ifs
      exacts [(d q).2,top.2]
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show x < x+ε by linarith)
      have hs := hd_sandwich hx hq.le
      have hg : good (Z m ω) q := fun r hr => tail _ (d r).2 (hs.1.trans hr)
      exact (ciInf_le bd q).trans (by rw [if_pos hg]; exact hs.2.trans hq'.le)
    · apply le_ciInf
      intro q
      split_ifs with hg
      · have allTail (t : ℝ) (ht : t ∈ Λ) (hqt : (d q : ℝ) ≤ t) : f t ≤ α := by
          apply le_of_forall_pos_le_add
          intro ε hε
          have rc : ContinuousWithinAt f (Λ ∩ Set.Ici t) t := by
            apply ContinuousWithinAt.div_const
            exact tendsto_finsetSum _ fun i _ => (hrc i ω t ht).tendsto
          obtain ⟨δ,hδ,hc⟩ := Metric.continuousWithinAt_iff.1 rc ε hε
          obtain ⟨r,hr,hr'⟩ := exists_rat_btwn (show t < t+δ by linarith)
          have hs := hd_sandwich ht hr.le
          have dist' : dist (d r : ℝ) t < δ := by
            rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hs.1)]
            linarith [hs.2]
          have hh := hc ⟨(d r).2,hs.1⟩ dist'
          rw [Real.dist_eq,abs_lt] at hh
          have v : f (d r) ≤ α := hg r (hqt.trans hs.1)
          linarith [hh.1]
        let S := {t ∈ Λ | supRight Λ f t ≤ α}
        have hq : (d q : ℝ) ∈ S := by
          refine ⟨(d q).2,?_⟩
          letI : Nonempty {t : ℝ // t ∈ Λ ∧ (d q : ℝ) ≤ t} := ⟨⟨_,(d q).2,le_rfl⟩⟩
          exact ciSup_le fun t => allTail _ t.2.1 t.2.2
        change (if S.Nonempty then sInf S else sSup Λ) ≤ _
        rw [if_pos (show S.Nonempty from ⟨_,hq⟩)]
        exact csInf_le (hΛ.bddBelow.mono (fun _ h => h.1 : S ⊆ Λ)) hq
      · exact le_csSup hΛ.bddAbove hx
  let g (k : ℕ) (x : ℝ) : ℚ := (⌈x*((k:ℝ)+1)⌉ : ℚ) / ((k:ℚ)+1)
  let eval (p : ℝ × (Λ → ℝ)) := limsup (fun k => p.2 (d (g k p.1))) atTop
  have mEval : Measurable eval := by
    apply Measurable.limsup
    intro k
    have mg : Measurable (g k) := (measurable_of_countable
      (f := fun j : ℤ => (j : ℚ) / ((k:ℚ)+1))).comp
        (Int.measurable_ceil.comp (measurable_id.mul_const _))
    have me : Measurable (fun p : ℚ × (Λ → ℝ) => p.2 (d p.1)) :=
      measurable_from_prod_countable_right fun q => measurable_pi_apply (d q)
    exact me.comp ((mg.comp measurable_fst).prodMk measurable_snd)
  have evEq (x : ℝ) (hx : x ∈ Λ) (f : ℝ → ℝ) (hf : IsRightContOn Λ f) :
      eval (x,fun t => f t) = f x := by
    have hs (k : ℕ) : x ≤ (d (g k x) : ℝ) ∧ (d (g k x) : ℝ) ≤ x + 1/((k:ℝ)+1) := by
      have hp : 0 < (k:ℝ)+1 := by positivity
      have hq : (g k x : ℝ) = (⌈x*((k:ℝ)+1)⌉ : ℝ) / ((k:ℝ)+1) := by simp [g]
      have hd := hd_sandwich hx (show x ≤ (g k x : ℝ) by
        rw [hq]; exact (le_div_iff₀ hp).2 (Int.le_ceil _))
      refine ⟨hd.1, hd.2.trans ?_⟩
      rw [hq, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
      exact (Int.ceil_lt_add_one _).le
    have ht : Tendsto (fun k => (d (g k x) : ℝ)) atTop (nhds x) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (by simpa using (tendsto_const_nhds (x := x)).add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        (fun k => (hs k).1) (fun k => (hs k).2)
    exact ((hf x hx).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨ht, Eventually.of_forall fun k => ⟨(d _).2,(hs k).1⟩⟩)).limsup_eq
  let Y (m : ℕ) (ω : Ω) (t : Λ) := L m ω t
  have mY (m : ℕ) : Measurable (Y m) := measurable_pi_lambda _ fun t => hiid.1 m t t.2
  let U (m : ℕ) (ω : Ω) := T (Z m ω)
  have mU (m : ℕ) : Measurable (U m) := (mT m).comp (measurable_pi_lambda _ fun i => mY i)
  have ind (m : ℕ) : IndepFun (U m) (Y m) P := by
    let s := Finset.range m
    let t := ({m} : Finset ℕ)
    have H := hiid.2.1.indepFun_finset s t (by simp [s,t]) mY
    let a (z : s → Λ → ℝ) := T (fun i : Fin m => z ⟨i,Finset.mem_range.mpr i.isLt⟩)
    have ma : Measurable a := (mT m).comp (measurable_pi_lambda _ fun i => measurable_pi_apply _)
    exact H.comp ma (measurable_pi_apply (⟨m,by simp [t]⟩ : t))
  let F (p : ℝ × (Λ → ℝ)) := ENNReal.ofReal (B-eval p)
  have mF : Measurable F := ENNReal.measurable_ofReal.comp (measurable_const.sub mEval)
  let G (m : ℕ) (x : ℝ) := ∫⁻ y, F (x,y) ∂(P.map (Y m))
  have mG (m : ℕ) : Measurable (G m) := mF.lintegral_prod_right'
  have Gval (m : ℕ) (x : ℝ) (hx : x ∈ Λ) : G m x = ENNReal.ofReal (B-R x) := by
    rw [show G m x = _ from lintegral_map (mF.comp measurable_prodMk_left) (mY m)]
    have he (ω : Ω) : F (x,Y m ω) = ENNReal.ofReal (B-L m ω x) := by
      unfold F
      rw [evEq x hx (L m ω) (hrc m ω)]
    simp_rw [he]
    have hi : Integrable (fun ω => L m ω x) P := Integrable.of_mem_Icc lo B (hiid.1 m x hx).aemeasurable
      (by filter_upwards [hlo,h5] with ω hl hb using ⟨hl m x hx,(hb m).1 x hx⟩)
    rw [← ofReal_integral_eq_lintegral_ofReal (f := fun ω => B - L m ω x) ((integrable_const B).sub hi)
      (by filter_upwards [h5] with ω hb using sub_nonneg.mpr ((hb m).1 x hx))]
    have mean : ∫ ω, L m ω x ∂P = R x :=
      ((hiid.2.2 m 0).comp (measurable_pi_apply (⟨x,hx⟩ : Λ))).integral_eq
    rw [integral_sub (integrable_const B) hi, integral_const,probReal_univ,one_smul,mean]
  have factor (m : ℕ) (hm : 0 < m) :
      (∫⁻ ω, ENNReal.ofReal (B-L m ω (sel m ω)) ∂P) = ∫⁻ ω, G m (U m ω) ∂P := by
    calc
      _ = ∫⁻ ω, F (U m ω,Y m ω) ∂P := by
        apply lintegral_congr_ae
        filter_upwards [h5] with ω hb
        change _ = ENNReal.ofReal (B-eval (T (Z m ω),Y m ω))
        rw [eqT m hm ω hb, evEq _ (selectedTail ω hb m hm).1 (L m ω) (hrc m ω)]
      _ = ∫⁻ p, F p ∂(P.map (U m)).prod (P.map (Y m)) := by
        rw [← (ind m).map_prod_eq_prod_map_map (mU m).aemeasurable (mY m).aemeasurable]
        exact (lintegral_map mF ((mU m).prodMk (mY m))).symm
      _ = _ := (lintegral_prod F mF.aemeasurable).trans (lintegral_map (mG m) (mU m))
  by_contra! hfail
  obtain ⟨b,hab,hb⟩ := EReal.exists_between_coe_real hfail
  have hab' : α < b := by exact_mod_cast hab
  obtain ⟨c,hac,hc⟩ := exists_between (lt_min hab' hαB)
  have hcb := hc.trans_le (min_le_left _ _)
  have hcB := hc.trans_le (min_le_right _ _)
  let p := (b-c)/(B-c)
  have hp : 0 < p := div_pos (sub_pos.mpr hcb) (sub_pos.mpr hcB)
  let δ := c-α
  have hδ : 0 < δ := sub_pos.mpr hac
  let K := ((B-lo)/2)^2
  obtain ⟨N,hN⟩ := exists_nat_gt (K / (δ^2*p))
  apply hb.not_ge
  apply limsup_le_of_le isCobounded_le_of_bot
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with m hm hm0
  have hm' : (N:ℝ) ≤ m := by exact_mod_cast hm
  have hmp : 0 < (m:ℝ) := Nat.cast_pos.mpr hm0
  have prob : K/((m:ℝ)*δ^2) ≤ p := by
    apply (div_le_iff₀ (mul_pos hmp (sq_pos_of_pos hδ))).2
    have h := (div_lt_iff₀ (mul_pos (sq_pos_of_pos hδ) hp)).1 (hN.trans_le hm')
    nlinarith only [h]
  let A := {ω | ENNReal.ofReal (B-c) ≤ G m (U m ω)}
  have mA : MeasurableSet A := measurableSet_le measurable_const ((mG m).comp (mU m))
  have bad : P Aᶜ ≤ ENNReal.ofReal p := by
    refine (measure_mono_ae ?_).trans ((selectedDeviation m hm0 δ hδ).trans (ENNReal.ofReal_le_ofReal prob))
    filter_upwards [h5] with ω hb'
    intro h
    change ¬ ENNReal.ofReal (B-c) ≤ G m (T (Z m ω)) at h
    rw [eqT m hm0 ω hb', Gval _ _ (selectedTail ω hb' m hm0).1] at h
    change α + δ ≤ R (sel m ω)
    dsimp [δ]
    by_contra! hn
    exact h (ENNReal.ofReal_le_ofReal (by linarith))
  have mass : ENNReal.ofReal (1-p) ≤ P A := by
    rw [ENNReal.ofReal_sub _ hp.le, ENNReal.ofReal_one]
    apply tsub_le_iff_right.mpr
    calc
      1 = P A + P Aᶜ := by rw [measure_add_measure_compl mA,measure_univ]
      _ ≤ _ := add_le_add le_rfl bad
  have lower : ENNReal.ofReal (B-b) ≤ ∫⁻ ω, ENNReal.ofReal (B-L m ω (sel m ω)) ∂P := by
    rw [factor m hm0]
    calc
      _ = ENNReal.ofReal (B-c) * ENNReal.ofReal (1-p) := by
        rw [← ENNReal.ofReal_mul (sub_nonneg.mpr hcB.le)]
        congr 1
        dsimp [p]
        field_simp [(sub_pos.mpr hcB).ne']
        <;> ring
      _ ≤ ENNReal.ofReal (B-c) * P A := mul_le_mul_right mass _
      _ = _ := (lintegral_indicator_const mA _).symm
      _ ≤ _ := lintegral_mono fun ω => by
        by_cases h : ω ∈ A
        · rw [Set.indicator_of_mem h]; exact h
        · simp [Set.indicator_of_notMem h]
  have hh := EReal.coe_ennreal_le_coe_ennreal_iff.mpr lower
  rw [EReal.coe_ennreal_ofReal] at hh
  unfold upperExp
  calc
    _ ≤ (B:EReal) - ((B-b:ℝ):EReal) := EReal.sub_le_sub le_rfl ((EReal.coe_le_coe_iff.mpr (le_max_left (B-b) 0)).trans hh)
    _ = _ := by norm_cast; ring

end ConformalRiskControl
