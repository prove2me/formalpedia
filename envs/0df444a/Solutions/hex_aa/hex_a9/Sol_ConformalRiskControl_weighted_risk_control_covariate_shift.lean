-- Prove2me | solution 1 for ConformalRiskControl.weighted_risk_control_covariate_shift
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:14:56.491923+00:00
-- url     : https://prove2.me/submissions/5e1a5d4e-8bc2-4809-9b2d-16b30edd4d4c

import Mathlib
import Definitions.hex_ee.hex_1b.Def_ConformalRiskControl_Basic

open MeasureTheory ProbabilityTheory Filter

namespace ConformalRiskControl

theorem _root_.solution {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] (Ptr Pte : Measure (X × Y)) [IsProbabilityMeasure Ptr]
    [IsProbabilityMeasure Pte] (w : X → ℝ) (hw : Measurable w) (hw0 : ∀ x, 0 ≤ w x)
    (hshift : Pte = Ptr.withDensity fun z => ENNReal.ofReal (w z.1))
    (n : ℕ) (hn : 0 < n) (Λ : Set ℝ) (hΛ : IsCompact Λ) (hΛne : Λ.Nonempty) (B α : ℝ)
    (hαB : α < B) (ℓ : X × Y → ℝ → ℝ) (hℓ : ∀ x ∈ Λ, Measurable fun z => ℓ z x)
    (hanti : ∀ z, AntitoneOn (ℓ z) Λ) (hrc : ∀ z, IsRightContOn Λ (ℓ z))
    (hbd : ∀ᵐ z ∂Ptr, LossBounds Λ B α (ℓ z) ∧ ∀ x ∈ Λ, 0 ≤ ℓ z x) :
    upperExp ((Measure.pi fun _ : Fin n => Ptr).prod Pte) B
        (fun D => ℓ D.2 (weightedLhat Λ B α w (fun i => ℓ (D.1 i)) (fun i => (D.1 i).1) D.2.1))
      ≤ (α : EReal) := by
  classical
  have attain (f : ℝ → ℝ) (hr : IsRightContOn Λ f) (S : Set ℝ)
      (hS : S = {x ∈ Λ | f x ≤ α}) (hne : S.Nonempty) : sInf S ∈ S := by
    have sub : S ⊆ Λ := fun x hx => (hS ▸ hx : x ∈ {x ∈ Λ | f x ≤ α}).1
    have bd := hΛ.bddBelow.mono sub
    have hcl := csInf_mem_closure hne bd
    have hx := (closure_minimal sub hΛ.isClosed) hcl
    have hc := (hr _ hx).mono (show S ⊆ Λ ∩ Set.Ici (sInf S) from
      fun x h => ⟨sub h, csInf_le bd h⟩)
    nth_rw 1 [hS]
    exact ⟨hx, hc.closure_le hcl continuousWithinAt_const (fun x h => (hS ▸ h : x ∈ {x ∈ Λ | f x ≤ α}).2)⟩
  have hzero : Pte {z | w z.1 = 0} = 0 := by
    have hm : MeasurableSet {z : X × Y | w z.1 = 0} := (hw.comp measurable_fst) (measurableSet_singleton 0)
    rw [hshift, withDensity_apply _ hm]
    apply setLIntegral_eq_zero hm 
    intro z hz
    simp [show w z.1 = 0 from hz]
  let I := Fin (n+1)
  let P := Measure.pi fun _ : Fin (n+1) => Ptr
  let W (z : I → X × Y) (i : I) := w (z i).1
  let T (z : I → X × Y) := ∑ j, W z j
  let R (z : I → X × Y) (x : ℝ) := ∑ j, W z j * (ℓ (z j) x - α)
  let S (z : I → X × Y) := {x ∈ Λ | R z x ≤ 0}
  let a (z : I → X × Y) := sInf (S z)
  have ht := hΛ.sSup_mem hΛne
  have hmin (z : I → X × Y) (hb : ∀ j, LossBounds Λ B α (ℓ (z j))) : a z ∈ S z := by
    apply attain (fun x => R z x + α)
    · intro x hx
      apply ContinuousWithinAt.add _ continuousWithinAt_const
      exact tendsto_finsetSum _ fun j _ =>
        (continuousWithinAt_const.mul ((hrc (z j) x hx).sub continuousWithinAt_const)).tendsto
    · ext x
      simp [S]
    · exact ⟨_, ht, Finset.sum_nonpos fun j _ => mul_nonpos_of_nonneg_of_nonpos
        (hw0 _) (sub_nonpos.mpr (hb j).2)⟩
  have hmono (z : I → X × Y) : AntitoneOn (R z) Λ := by
    intro x hx y hy hxy
    exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
      (sub_le_sub_right (hanti (z j) hx hy hxy) _) (hw0 _)
  have hcmp (z : I → X × Y) (hb : ∀ j, LossBounds Λ B α (ℓ (z j))) (hp : 0 < T z) :
      ℓ (z (Fin.last n)) (weightedLhat Λ B α w (fun i : Fin n => ℓ (z i.castSucc))
        (fun i : Fin n => (z i.castSucc).1) (z (Fin.last n)).1) ≤ ℓ (z (Fin.last n)) (a z) := by
    let C := {x ∈ Λ | ((∑ i : Fin n, W z i.castSucc * ℓ (z i.castSucc) x) +
      W z (Fin.last n) * B) / T z ≤ α}
    have hs : C ⊆ S z := by
      intro x hx
      obtain ⟨hx,hc⟩ := hx
      have H := (div_le_iff₀ hp).mp hc
      refine ⟨hx, ?_⟩
      have hlast := mul_le_mul_of_nonneg_left ((hb (Fin.last n)).1 _ hx) (hw0 (z (Fin.last n)).1)
      dsimp only [R,T,I] at *
      simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
      rw [Fin.sum_univ_castSucc (fun i => W z i * ℓ (z i) x), Fin.sum_univ_castSucc (W z)]
      rw [Fin.sum_univ_castSucc (W z)] at H
      dsimp only [W] at *
      linarith
    have hm := hmin z hb
    have sb : S z ⊆ Λ := fun _ h => h.1
    have hT : T z = (∑ i : Fin n, W z i.castSucc) + W z (Fin.last n) := Fin.sum_univ_castSucc _
    unfold weightedLhat
    change ℓ _ (infOrMax Λ {x ∈ Λ | _}) ≤ _
    have he : C = {x ∈ Λ | ((∑ i : Fin n, W z i.castSucc * ℓ (z i.castSucc) x) +
        W z (Fin.last n) * B) / ((∑ i : Fin n, W z i.castSucc) + W z (Fin.last n)) ≤ α} := by
      simp only [C,hT]
    rw [← he]
    unfold infOrMax
    split_ifs with hc
    · apply hanti _ hm.1 (closure_minimal (hs.trans sb) hΛ.isClosed
        (csInf_mem_closure hc (hΛ.bddBelow.mono (hs.trans sb))))
      exact le_csInf hc fun x hx => csInf_le (hΛ.bddBelow.mono sb) (hs hx)
    · exact hanti _ hm.1 ht (le_csSup hΛ.bddAbove hm.1)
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
  let Φ (i : I) (z : I → X × Y) : ENNReal := ⨅ q : ℚ,
    if R z (d q) ≤ 0 then ENNReal.ofReal (B - ℓ (z i) (d q))
    else ENNReal.ofReal (B - ℓ (z i) top)
  have mW (i : I) : Measurable (fun z : I → X × Y => W z i) :=
    hw.comp (measurable_fst.comp (measurable_pi_apply i))
  have mL (i : I) (x : Λ) : Measurable fun z : I → X × Y => ℓ (z i) x :=
    (hℓ x x.2).comp (measurable_pi_apply i)
  have mΦ (i : I) : Measurable (Φ i) := by
    refine Measurable.iInf fun q => Measurable.ite ?_ ?_ ?_
    · exact measurableSet_le (Finset.univ.measurable_sum fun j _ =>
        (mW j).mul ((mL j (d q)).sub measurable_const)) measurable_const
    · exact (measurable_const.sub (mL i (d q))).ennreal_ofReal
    · exact (measurable_const.sub (mL i top)).ennreal_ofReal
  have eΦ (z : I → X × Y) (hb : ∀ j, LossBounds Λ B α (ℓ (z j))) (i : I) :
      Φ i z = ENNReal.ofReal (B - ℓ (z i) (a z)) := by
    have hm := hmin z hb
    refine le_antisymm ?_ ?_
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      have hε' : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
      obtain ⟨δ,hδ,H⟩ := Metric.continuousWithinAt_iff.1 (hrc (z i) (a z) hm.1) _ hε'
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (show a z < a z+δ by linarith)
      have hd := hd_sandwich hm.1 hq.le
      have hdist : dist (d q : ℝ) (a z) < δ := by
        rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr hd.1)]
        linarith [hd.2]
      have hv := H ⟨(d q).2,hd.1⟩ hdist
      rw [Real.dist_eq, abs_lt] at hv
      unfold Φ
      refine (iInf_le _ q).trans ?_
      rw [if_pos ((hmono z hm.1 (d q).2 hd.1).trans hm.2)]
      exact (ENNReal.ofReal_le_ofReal (show B - ℓ (z i) (d q) ≤ B - ℓ (z i) (a z) + (ε:ℝ) by linarith [hv.1])).trans (by simpa using ENNReal.ofReal_add_le (p := B - ℓ (z i) (a z)) (q := (ε:ℝ)))
    · apply le_iInf
      intro q
      split_ifs with hf
      · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti _ hm.1 (d q).2
          (csInf_le (hΛ.bddBelow.mono (fun _ h => h.1 : S z ⊆ Λ)) ⟨(d q).2,hf⟩)) B)
      · exact ENNReal.ofReal_le_ofReal (sub_le_sub_left (hanti _ hm.1 ht (le_csSup hΛ.bddAbove hm.1)) B)
  let ρ (u : X × Y) := ENNReal.ofReal (w u.1)
  have mρ : Measurable ρ := (hw.comp measurable_fst).ennreal_ofReal
  have hρ : ∫⁻ u, ρ u ∂Ptr = 1 := by
    have h := measure_univ (μ := Pte)
    rw [hshift, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
    exact h
  have hb : ∀ᵐ z ∂P, ∀ i, LossBounds Λ B α (ℓ (z i)) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval (fun _ : I => Ptr) i).quasiMeasurePreserving.ae (hbd.mono fun _ h => h.1)
  let c := ENNReal.ofReal (B-α)
  let G (i : I) (z : I → X × Y) := ρ (z i) * Φ i z
  let last := Fin.last n
  have mg (i : I) : Measurable (G i) := (mρ.comp (measurable_pi_apply i)).mul (mΦ i)
  have eqG (i : I) : ∫⁻ z, G i z ∂P = ∫⁻ z, G last z ∂P := by
    let σ := Equiv.swap last i
    have mp := measurePreserving_arrowCongr' (fun _ : I => Ptr) (fun _ : I => Ptr)
      σ (MeasurableEquiv.refl (X × Y)) (fun _ => MeasurePreserving.id Ptr)
    rw [← mp.lintegral_comp (mg last)]
    apply lintegral_congr
    intro z
    change G i z = G last (fun j => z (σ.symm j))
    have e : σ.symm last = i := Equiv.swap_apply_left _ _
    simp only [G,Φ,e]
    congr 1
    congr 1
    funext q
    have hr : R (fun j => z (σ.symm j)) (d q) = R z (d q) :=
      σ.symm.sum_comp (fun j => W z j * (ℓ (z j) (d q) - α))
    rw [hr]
  have hsum : ∀ᵐ z ∂P, ∑ i, ρ (z i) * c ≤ ∑ i, G i z := by
    filter_upwards [hb] with z hz
    have hm := hmin z hz
    simp only [G,eΦ z hz,ρ,c,← ENNReal.ofReal_mul (hw0 _)]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw0 _) (sub_nonneg.mpr hαB.le)),
        ← ENNReal.ofReal_sum_of_nonneg (fun i _ => mul_nonneg (hw0 _) (sub_nonneg.mpr ((hz i).1 _ hm.1)))]
    apply ENNReal.ofReal_le_ofReal
    have H : R z (a z) ≤ 0 := hm.2
    simp only [R,W,mul_sub,Finset.sum_sub_distrib] at H ⊢
    linarith
  have Hint := lintegral_mono_ae hsum
  have hnorm (i : I) : ∫⁻ z, ρ (z i) * c ∂P = c := by
    rw [lintegral_mul_const c (f := fun z : I → X × Y => ρ (z i)) (mρ.comp (measurable_pi_apply i)),
      (measurePreserving_eval (fun _ : I => Ptr) i).lintegral_comp mρ,hρ,one_mul]
  rw [lintegral_finsetSum Finset.univ (f := fun (i : I) (z : I → X × Y) => ρ (z i) * c) (fun i _ => (mρ.comp (measurable_pi_apply i)).mul measurable_const),
    lintegral_finsetSum _ (fun i _ => mg i)] at Hint
  simp only [hnorm,eqG,Finset.sum_const,Finset.card_univ,I,Fintype.card_fin,nsmul_eq_mul] at Hint
  have Hlast : c ≤ ∫⁻ z, G last z ∂P :=
    (ENNReal.mul_le_mul_iff_right (a := ((n+1:ℕ):ENNReal)) (by simp) (by simp)).mp Hint
  let Q := Measure.pi fun _ : Fin n => Ptr
  let gap (D : (Fin n → X × Y) × (X × Y)) := ENNReal.ofReal (B - ℓ D.2
    (weightedLhat Λ B α w (fun i => ℓ (D.1 i)) (fun i => (D.1 i).1) D.2.1))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : I => X × Y) last).trans MeasurableEquiv.prodComm
  have mp : MeasurePreserving e P (Q.prod Ptr) :=
    Measure.measurePreserving_swap.comp (measurePreserving_piFinSuccAbove (fun _ : I => Ptr) last)
  have Hfinal : c ≤ ∫⁻ D, gap D ∂Q.prod Pte := by
    rw [hshift, prod_withDensity_right mρ,
      lintegral_withDensity_eq_lintegral_mul_non_measurable (Q.prod Ptr) (f := fun D => ρ D.2) (mρ.comp measurable_snd)
        (ae_of_all _ fun _ => ENNReal.ofReal_lt_top),
      MeasurePreserving.lintegral_map_equiv _ e mp]
    apply Hlast.trans
    apply lintegral_mono_ae
    filter_upwards [hb] with z hz
    change ρ (z last) * Φ last z ≤ ρ (z last) * gap ((fun j => z (last.succAbove j)), z last)
    by_cases hwz : w (z last).1 = 0
    · simp [ρ,hwz]
    · refine mul_le_mul_right ?_ _
      rw [eΦ z hz]
      apply ENNReal.ofReal_le_ofReal
      apply sub_le_sub_left
      have hp : 0 < T z := lt_of_lt_of_le (lt_of_le_of_ne (hw0 _) (Ne.symm hwz))
        (Finset.single_le_sum (f := W z) (fun j _ => hw0 _) (Finset.mem_univ last))
      simpa [last, gap] using hcmp z hz hp
  have HH := EReal.coe_ennreal_le_coe_ennreal_iff.2 Hfinal
  dsimp only [c] at HH
  rw [EReal.coe_ennreal_ofReal,max_eq_left (by exact_mod_cast sub_nonneg.mpr hαB.le)] at HH
  unfold upperExp
  calc
    _ ≤ (B:EReal) - ((B-α:ℝ):EReal) := EReal.sub_le_sub le_rfl HH
    _ = _ := by norm_cast; ring

end ConformalRiskControl
