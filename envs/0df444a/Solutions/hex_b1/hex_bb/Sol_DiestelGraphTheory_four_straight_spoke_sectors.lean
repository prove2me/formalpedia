-- Prove2me | solution 1 for DiestelGraphTheory.four_straight_spoke_sectors
-- status  : ACCEPTED   (prove)
-- author  : @dErrelict
-- created : 2026-12-02T23:33:59.051283+00:00
-- url     : https://prove2.me/submissions/26517de8-b9d8-4792-8a88-7d4819010308

import Definitions.hex_ca.hex_0e.Def_DiestelGraphTheory_PolygonalArc
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fin.Tuple.Sort

open Set Metric DiestelGraphTheory

set_option maxHeartbeats 3000000

private abbrev Pt := ℝ × ℝ

theorem solution (o : Pt) (b : Fin 4 → Pt)
    (hne : ∀ i, b i ≠ o)
    (hMeet : ∀ i j, i ≠ j → segment ℝ o (b i) ∩ segment ℝ o (b j) ⊆ {o}) :
    ∃ σ : Equiv.Perm (Fin 4), ∀ r : ℝ, 0 < r → (∀ i, r ≤ dist (b i) o) →
      ∃ U W : Set Pt, IsOpen U ∧ IsOpen W ∧ IsPreconnected U ∧ IsPreconnected W ∧
        Disjoint U W ∧
        U ∪ W = Metric.ball o r \ (segment ℝ o (b (σ 0)) ∪ segment ℝ o (b (σ 2))) ∧
        (U ∩ segment ℝ o (b (σ 1))).Nonempty ∧
        (W ∩ segment ℝ o (b (σ 3))).Nonempty := by
  classical
  let F := Complex.equivRealProdCLM
  let k := -F.symm (b 0 - o)
  have hk : k ≠ 0 := by
    intro h
    have hz : F.symm (b 0 - o) = 0 := neg_eq_zero.mp h
    exact hne 0 (sub_eq_zero.mp (F.symm.injective (hz.trans (map_zero F.symm).symm)))
  let g (z : Pt) := F.symm (z - o) / k
  have hg : Continuous g := by
    dsimp [g]
    fun_prop
  have gi : Function.Injective g := by
    intro z w h
    have h' := (div_left_inj' hk).mp h
    simpa only [sub_add_cancel] using congrArg (fun z : Pt => z + o) (F.symm.injective h')
  have g0 : g o = 0 := by simp [g]
  have gb (i : Fin 4) : g (b i) ≠ 0 := fun h => hne i (gi (h.trans g0.symm))
  have gscale (z : Pt) (t : ℝ) :
      g (o + t • (z - o)) = (t : ℂ) * g z := by
    change F.symm (o + t • (z - o) - o) / k = _
    rw [add_sub_cancel_left, map_smul]
    change ((t : ℂ) * F.symm (z - o)) / k = _
    rw [mul_div_assoc]
  have gcut : g (b 0) = -1 := by
    change F.symm (b 0 - o) / (-F.symm (b 0 - o)) = -1
    apply (div_eq_iff hk).mpr
    ring
  let angle (z : Pt) := (g z).arg
  have hpi : angle (b 0) = Real.pi := by
    change (g (b 0)).arg = _
    rw [gcut, Complex.arg_neg_one]
  have segPoint (z : Pt) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      o + t • (z - o) ∈ segment ℝ o z := by
    rw [segment_eq_image']
    exact ⟨t, ht, rfl⟩
  have sepDir {i j : Fin 4} (hij : i ≠ j) (t : ℝ) (ht : 0 < t)
      (h : b j = o + t • (b i - o)) : False := by
    by_cases hle : t ≤ 1
    · have hj : b j ∈ segment ℝ o (b i) := h.symm ▸ segPoint _ t ⟨ht.le, hle⟩
      exact hne j (mem_singleton_iff.mp (hMeet i j hij ⟨hj, right_mem_segment ℝ _ _⟩))
    · have hn : t ≠ 0 := ht.ne'
      have hi : b i = o + t⁻¹ • (b j - o) := by
        rw [h, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hn, one_smul, add_sub_cancel]
      have hs := segPoint (b j) t⁻¹ ⟨inv_nonneg.mpr ht.le, inv_le_one_of_one_le₀ (le_of_not_ge hle)⟩
      exact hne i (mem_singleton_iff.mp (hMeet i j hij ⟨right_mem_segment ℝ _ _, hi.symm ▸ hs⟩))
  have angles : Function.Injective (angle ∘ b) := by
    intro i j h
    by_contra hij
    let t := ‖g (b j)‖ / ‖g (b i)‖
    have ht : 0 < t := div_pos (norm_pos_iff.mpr (gb j)) (norm_pos_iff.mpr (gb i))
    have hscale := (Complex.arg_eq_arg_iff (gb i) (gb j)).mp h
    have h' : b j = o + t • (b i - o) := by
      apply gi
      rw [gscale]
      simpa only [t, Complex.ofReal_div] using hscale.symm
    exact sepDir hij t ht h'
  let σ := Tuple.sort (fun i => -angle (b i))
  have hm : StrictMono (fun i => -angle (b (σ i))) :=
    (Tuple.monotone_sort (fun i => -angle (b i))).strictMono_of_injective
      (fun _ _ h => σ.injective (angles (neg_inj.mp h)))
  have hσ0 : σ 0 = 0 := by
    obtain ⟨j, hj⟩ := σ.surjective 0
    by_contra hn
    have hj0 : 0 < j := Fin.pos_iff_ne_zero.mpr (fun h => hn (h ▸ hj))
    have h := hm hj0
    change -angle (b (σ 0)) < -angle (b (σ j)) at h
    rw [hj, hpi] at h
    linarith [Complex.arg_le_pi (g (b (σ 0)))]
  have h12 : angle (b (σ 2)) < angle (b (σ 1)) :=
    neg_lt_neg_iff.mp (hm (by decide : (1 : Fin 4) < 2))
  have h23 : angle (b (σ 3)) < angle (b (σ 2)) :=
    neg_lt_neg_iff.mp (hm (by decide : (2 : Fin 4) < 3))
  have hπ₁ : angle (b (σ 1)) < Real.pi := by
    have h := hm (by decide : (0 : Fin 4) < 1)
    change -angle (b (σ 0)) < -angle (b (σ 1)) at h
    rw [hσ0,hpi] at h
    linarith
  refine ⟨σ, ?_⟩
  intro r hr hRadius
  let θ := angle (b (σ 2))
  let sector (a c : ℝ) := Metric.ball o r ∩ (g ⁻¹' (Complex.slitPlane ∩ Complex.arg ⁻¹' Ioo a c))
  have openSector (a c : ℝ) : IsOpen (sector a c) :=
    Metric.isOpen_ball.inter
      ((Complex.continuousOn_arg.isOpen_inter_preimage Complex.isOpen_slitPlane isOpen_Ioo).preimage hg)
  have distScale (z : Pt) (t : ℝ) (ht : 0 ≤ t) : dist (o + t • (z - o)) o = t * dist z o := by
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, dist_eq_norm]
  have ray (z : Pt) (hz : z ∈ Metric.ball o r) (i : Fin 4) :
      z ∈ segment ℝ o (b i) ↔ z = o ∨ angle z = angle (b i) ∧ z ≠ o := by
    constructor
    · rw [segment_eq_image']
      rintro ⟨t, ht, rfl⟩
      by_cases ht0 : t = 0
      · exact Or.inl (by simp [ht0])
      · have ht' := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        right
        constructor
        · change (g _).arg = _
          rw [gscale, Complex.arg_real_mul _ ht']
        · intro he
          have h' := congrArg g he
          rw [gscale, g0] at h'
          exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr ht0) (gb i)) h'
    · rintro (rfl | ⟨he, hno⟩)
      · exact left_mem_segment ℝ _ _
      · have hgz : g z ≠ 0 := fun h => hno (gi (h.trans g0.symm))
        let t := ‖g z‖ / ‖g (b i)‖
        have ht : 0 < t := div_pos (norm_pos_iff.mpr hgz) (norm_pos_iff.mpr (gb i))
        have hz' : z = o + t • (b i - o) := by
          apply gi
          rw [gscale]
          simpa only [t, Complex.ofReal_div] using ((Complex.arg_eq_arg_iff (gb i) hgz).mp he.symm).symm
        have hh := mem_ball.mp hz
        rw [hz', distScale _ _ ht.le] at hh
        have ht1 : t ≤ 1 := by
          by_contra! h
          have := mul_le_mul_of_nonneg_right h.le (dist_nonneg (x := b i) (y := o))
          linarith [hRadius i]
        exact hz'.symm ▸ segPoint _ t ⟨ht.le, ht1⟩
  let direction (t : ℝ) : Pt := F (k * Complex.exp ((t : ℂ) * Complex.I))
  have hDir (t : ℝ) : direction t ≠ 0 := by
    intro hh
    exact (mul_ne_zero hk (Complex.exp_ne_zero _)) (F.injective (hh.trans (map_zero F).symm))
  have hDirExpanded (z : Pt) :
      z = o + ‖g z‖ • direction (angle z) := by
    apply gi
    have hh : g z * k = F.symm (z - o) := div_mul_cancel₀ _ hk
    change g z = F.symm (o + ‖g z‖ • direction (angle z) - o) / k
    rw [add_sub_cancel_left, map_smul]
    change g z = (‖g z‖ : ℂ) * F.symm (F _) / k
    rw [F.symm_apply_apply]
    apply (eq_div_iff hk).mpr
    change g z * k = (‖g z‖ : ℂ) * (k * Complex.exp (((g z).arg : ℂ) * Complex.I))
    calc
      _ = ((‖g z‖ : ℂ) * Complex.exp (((g z).arg : ℂ) * Complex.I)) * k :=
        congrArg (· * k) (Complex.norm_mul_exp_arg_mul_I (g z)).symm
      _ = _ := by ring
  have distDirection (z : Pt) : dist z o = ‖g z‖ * ‖direction (angle z)‖ := by
    conv_lhs => rw [hDirExpanded z]
    rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
  let chart (t : ℝ × ℝ) := o + (t.1 / ‖direction t.2‖) • direction t.2
  have hChart : Continuous chart := by
    have hD : Continuous direction := by dsimp [direction]; fun_prop
    exact continuous_const.add ((continuous_fst.div (hD.comp continuous_snd).norm
      (fun t => norm_ne_zero_iff.mpr (hDir t.2))).smul (hD.comp continuous_snd))
  have hParam (t : ℝ × ℝ) (ht₀ : 0 < t.1) (htθ : t.2 ∈ Ioo (-Real.pi) Real.pi) :
      dist (chart t) o = t.1 ∧ angle (chart t) = t.2 ∧ g (chart t) ∈ Complex.slitPlane := by
    have hn := norm_pos_iff.mpr (hDir t.2)
    have hv := div_pos ht₀ hn
    have hgc : g (chart t) = ((t.1 / ‖direction t.2‖ : ℝ) : ℂ) * Complex.exp ((t.2 : ℂ) * Complex.I) := by
      change F.symm (o + _ • _ - o) / k = _
      rw [add_sub_cancel_left, map_smul]
      change _ = _
      simp only [direction, F.symm_apply_apply, Complex.real_smul]
      apply (div_eq_iff hk).mpr
      ring
    have ha : angle (chart t) = t.2 := by
      change (g (chart t)).arg = _
      rw [hgc, Complex.arg_real_mul _ hv, Complex.arg_exp_mul_I]
      apply (toIocMod_eq_self Real.two_pi_pos).mpr
      have hEndpoint : -Real.pi + 2 * Real.pi = Real.pi := by ring
      rw [hEndpoint]
      exact ⟨htθ.1, htθ.2.le⟩
    refine ⟨?_, ha, Complex.mem_slitPlane_iff_arg.mpr ⟨?_, ?_⟩⟩
    · change ‖o + (t.1 / ‖direction t.2‖) • direction t.2 - o‖ = t.1
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hv.le, div_mul_cancel₀ _ hn.ne']
    · exact ha.trans_ne htθ.2.ne
    · rw [hgc]
      exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hv.ne') (Complex.exp_ne_zero _)
  have connectedSector (a c : ℝ) (ha : -Real.pi ≤ a) (hc : c ≤ Real.pi) :
      IsPreconnected (sector a c) := by
    have hImage : chart '' (Ioo (0 : ℝ) r ×ˢ Ioo a c) = sector a c := by
      ext z
      constructor
      · rintro ⟨t, ⟨ht, htθ⟩, rfl⟩
        obtain ⟨hDist, hAngle, hSlit⟩ := hParam t ht.1 ⟨ha.trans_lt htθ.1, htθ.2.trans_le hc⟩
        refine ⟨mem_ball.mpr (hDist ▸ ht.2), hSlit, ?_⟩
        change angle (chart t) ∈ Ioo a c
        rw [hAngle]
        exact htθ
      · rintro ⟨hz, hSlit, hAngle⟩
        have hgz := (Complex.mem_slitPlane_iff_arg.mp hSlit).2
        have hzo : z ≠ o := fun h => hgz (h.symm ▸ g0)
        refine ⟨(dist z o, angle z), ⟨⟨dist_pos.mpr hzo, hz⟩, hAngle⟩, ?_⟩
        change o + (dist z o / ‖direction (angle z)‖) • direction (angle z) = z
        rw [distDirection, mul_div_cancel_right₀ _ (norm_ne_zero_iff.mpr (hDir _))]
        exact (hDirExpanded z).symm
    rw [← hImage]
    exact (isPreconnected_Ioo.prod isPreconnected_Ioo).image chart hChart.continuousOn
  let U := sector θ Real.pi
  let W := sector (-Real.pi) θ
  have hθlo : -Real.pi < θ := Complex.neg_pi_lt_arg _
  have hθhi : θ < Real.pi := h12.trans hπ₁
  refine ⟨U, W, openSector _ _, openSector _ _,
    connectedSector _ _ hθlo.le le_rfl, connectedSector _ _ le_rfl hθhi.le, ?_, ?_, ?_, ?_⟩
  · exact Set.disjoint_left.mpr fun z (hz : z ∈ U) (hw : z ∈ W) =>
      (show θ < angle z from hz.2.2.1).not_ge (show angle z < θ from hw.2.2.2).le
  · ext z
    constructor
    · intro hz
      have hball : z ∈ ball o r := hz.elim (fun h : z ∈ U => h.1) (fun h : z ∈ W => h.1)
      have hSlit : g z ∈ Complex.slitPlane := hz.elim (fun h : z ∈ U => h.2.1) (fun h : z ∈ W => h.2.1)
      obtain ⟨hπ, hgz⟩ := Complex.mem_slitPlane_iff_arg.mp hSlit
      have hzo : z ≠ o := fun h => hgz (h ▸ g0)
      have hnθ : angle z ≠ θ := hz.elim (fun h : z ∈ U => h.2.2.1.ne') (fun h : z ∈ W => h.2.2.2.ne)
      refine ⟨hball, ?_⟩
      rintro (h | h)
      · exact ((ray _ hball _).mp h).elim hzo (fun h => hπ (by simpa [hσ0,hpi] using h.1))
      · exact ((ray _ hball _).mp h).elim hzo (fun h => hnθ h.1)
    · rintro ⟨hz, hn⟩
      have hzo : z ≠ o := fun h => hn (Or.inl ((ray _ hz _).mpr (Or.inl h)))
      have hgz : g z ≠ 0 := fun h => hzo (gi (h.trans g0.symm))
      have hπ : angle z ≠ Real.pi := fun h =>
        hn (Or.inl ((ray _ hz _).mpr (Or.inr ⟨by simpa [hσ0,hpi] using h, hzo⟩)))
      have hnθ : angle z ≠ θ := fun h => hn (Or.inr ((ray _ hz _).mpr (Or.inr ⟨h, hzo⟩)))
      have hs := Complex.mem_slitPlane_iff_arg.mpr ⟨hπ, hgz⟩
      rcases lt_or_gt_of_ne hnθ with h | h
      · exact Or.inr ⟨hz, hs, Complex.neg_pi_lt_arg _, h⟩
      · exact Or.inl ⟨hz, hs, h, lt_of_le_of_ne (Complex.arg_le_pi _) hπ⟩
  · let i := σ 1
    let t := r / (2 * dist (b i) o)
    have hd := dist_pos.mpr (hne i)
    have ht : 0 < t := div_pos hr (by positivity)
    have ht1 : t ≤ 1 := (div_le_one (by positivity : 0 < 2 * dist (b i) o)).mpr (by linarith [hRadius i])
    let z := o + t • (b i - o)
    have hz : z ∈ ball o r := by
      apply mem_ball.mpr
      change dist (o + t • (b i - o)) o < r
      rw [distScale _ _ ht.le]
      change r / (2 * dist (b i) o) * dist (b i) o < r
      field_simp
      nlinarith
    have hA : angle z = angle (b i) := by
      change (g (o + t • (b i - o))).arg = _
      rw [gscale, Complex.arg_real_mul _ ht]
    have hs : g z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
      ⟨hA.trans_ne hπ₁.ne, by
        change g (o + t • (b i - o)) ≠ 0
        rw [gscale]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (gb i)⟩
    have hAng : angle z ∈ Ioo θ Real.pi := by rw [hA]; exact ⟨h12, hπ₁⟩
    exact ⟨z, ⟨hz, hs, hAng⟩, segPoint _ _ ⟨ht.le, ht1⟩⟩
  · let i := σ 3
    let t := r / (2 * dist (b i) o)
    have hd := dist_pos.mpr (hne i)
    have ht : 0 < t := div_pos hr (by positivity)
    have ht1 : t ≤ 1 := (div_le_one (by positivity : 0 < 2 * dist (b i) o)).mpr (by linarith [hRadius i])
    let z := o + t • (b i - o)
    have hz : z ∈ ball o r := by
      apply mem_ball.mpr
      change dist (o + t • (b i - o)) o < r
      rw [distScale _ _ ht.le]
      change r / (2 * dist (b i) o) * dist (b i) o < r
      field_simp
      nlinarith
    have hA : angle z = angle (b i) := by
      change (g (o + t • (b i - o))).arg = _
      rw [gscale, Complex.arg_real_mul _ ht]
    have hiπ : angle (b i) < Real.pi := h23.trans hθhi
    have hs : g z ∈ Complex.slitPlane := Complex.mem_slitPlane_iff_arg.mpr
      ⟨hA.trans_ne hiπ.ne, by
        change g (o + t • (b i - o)) ≠ 0
        rw [gscale]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr ht.ne') (gb i)⟩
    have hAng : angle z ∈ Ioo (-Real.pi) θ := by
      rw [hA]
      exact ⟨Complex.neg_pi_lt_arg _, h23⟩
    exact ⟨z, ⟨hz, hs, hAng⟩, segPoint _ _ ⟨ht.le, ht1⟩⟩
