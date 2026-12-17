-- Prove2me | solution 1 for TargetingNoTransfers.mixed_supply_improvement
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:18:52.553283+00:00
-- url     : https://prove2.me/submissions/2e33243f-9ae8-4ad1-ac12-c590963e0a94

import Theorems.hex_e4.hex_e6.Thm_TargetingNoTransfers_boundary_marginal_gain
import Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
open MeasureTheory TargetingNoTransfers

private lemma groups_ae {N R : ℕ} (GP : GroupPrimitives N R) (r : Fin R) :
    ∀ᵐ θ ∂(GP.G r), θ ∈ simplex N := by
  have hmeas : MeasurableSet (simplex N) := by
    change MeasurableSet ({x : Pt N | ∀ i, 0 ≤ x i} ∩ {x | ∑ i, x i = 1})
    apply MeasurableSet.inter
    · simp_rw [Set.ofPred_forall]; exact MeasurableSet.iInter (fun i => measurableSet_le (by fun_prop) (by fun_prop))
    · exact measurableSet_eq_fun (by fun_prop) (by fun_prop)
  exact (ae_restrict_mem hmeas).filter_mono (withDensity_absolutelyContinuous _ _).ae_le

private lemma bounded_welfares {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing)
    (r : Fin R) (cap : Pt N) :
    BddAbove (objective1 (GP.G r) (GP.lam r) '' {x | IsFeasible1 (GP.G r) cap x}) := by
  classical
  obtain ⟨_,_,_,_,_,_,hlam,_⟩ := hGP
  obtain ⟨_, hnon, C, hC⟩ := hlam r
  have hAE := groups_ae GP r
  have hmax (θ : Pt N) (hθ : θ ∈ simplex N) (i : Fin N) : GP.lam r θ * θ i ≤ vGroup GP r i := by
    unfold vGroup
    refine le_csSup ?_ ⟨θ,hθ,rfl⟩
    refine ⟨C, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    have ht1 : t i ≤ 1 := ht.2 ▸ Finset.single_le_sum (fun j _ => ht.1 j) (Finset.mem_univ i)
    exact (mul_le_of_le_one_right (hnon t ht) ht1).trans (hC t ht)
  have hpos (i : Fin N) : 0 ≤ vGroup GP r i := by
    have he : basisVec i ∈ simplex N := by
      constructor
      · intro j; simp [basisVec,mk]; split <;> norm_num
      · simp [basisVec,mk]
    exact (mul_nonneg (hnon _ he) (he.1 i)).trans (hmax _ he i)
  refine ⟨∑ i, vGroup GP r i * cap i, ?_⟩
  rintro _ ⟨x,hx,rfl⟩
  have hint (i : Fin N) := (hx.2.2 i).1.const_mul (vGroup GP r i)
  calc
    _ ≤ ∫ θ, ∑ i, vGroup GP r i * x θ i ∂(GP.G r) := by
      refine integral_mono_of_nonneg ?_ (integrable_finsetSum _ (fun i _ => hint i)) ?_
      · filter_upwards [hAE] with θ ht
        exact mul_nonneg (hnon θ ht) (Finset.sum_nonneg fun i _ => mul_nonneg (ht.1 i) (hx.1 θ ht i))
      · filter_upwards [hAE] with θ ht
        simp only [dot,Finset.mul_sum]
        apply Finset.sum_le_sum
        intro i _
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hmax θ ht i) (hx.1 θ ht i)
    _ = _ := integral_finsetSum _ (fun i _ => hint i)
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hx.2.2 i).2 (hpos i)


private lemma scale_lower {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (r : Fin R)
    (s : Pt N) (hs : ∀ i, 0 ≤ s i) (c : ℝ) (hc : 0 < c) :
    c * groupValue GP r s ≤ groupValue GP r (c • s) := by
  have hp := hGP.2.2.1 r
  unfold groupValue
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [mul_comm, ← le_div_iff₀ hc]
  apply csSup_le
  · refine ⟨_,(fun _ => 0),?_,rfl⟩
    exact ⟨fun _ _ _ => le_rfl, fun _ _ _ _ => le_rfl, fun i => ⟨by simp, by simp [mul_nonneg (inv_nonneg.mpr hp.le) (hs i)]⟩⟩
  rintro _ ⟨x,hx,rfl⟩
  apply (le_div_iff₀ hc).2
  let y := fun θ => c • x θ
  have dot_s (θ v : Pt N) : dot θ (c • v) = c * dot θ v := by
    simp [dot,Finset.mul_sum,mul_left_comm]
  have hy : IsFeasible1 (GP.G r) ((GP.pi r)⁻¹ • c • s) y := by
    refine ⟨fun θ ht i => mul_nonneg hc.le (hx.1 θ ht i),?_,?_⟩
    · intro θ ht τ hτ; simp only [y,dot_s]; exact mul_le_mul_of_nonneg_left (hx.2.1 θ ht τ hτ) hc.le
    · intro i
      refine ⟨(hx.2.2 i).1.const_mul c,?_⟩
      change (∫ θ, c * x θ i ∂(GP.G r)) ≤ (GP.pi r)⁻¹ * (c * s i)
      rw [integral_const_mul,mul_left_comm (GP.pi r)⁻¹]
      exact mul_le_mul_of_nonneg_left (hx.2.2 i).2 hc.le
  apply le_trans _ (le_csSup (bounded_welfares GP hGP r _) ⟨_,hy,rfl⟩)
  simp only [objective1,y,dot_s,mul_left_comm (GP.lam r _), integral_const_mul,mul_comm,le_refl]

theorem solution {N R : ℕ} (GP : GroupPrimitives N R) (hGP : GP.Standing) (sr : Fin R → Pt N)
    (hn : ∀ r i, 0 ≤ sr r i) (hf : ∀ i, ∑ r, sr r i ≤ GP.s i)
    (r : Fin R) (j k : Fin N) (hj : sr r j = 0) (hk : 0 < sr r k) :
    ∃ u : Fin R → Pt N, (∀ l i, 0 ≤ u l i) ∧ (∀ i, ∑ l, u l i ≤ GP.s i) ∧
      ∑ l, groupValue GP l (sr l) < ∑ l, groupValue GP l (u l) := by
  classical
  let T := ∑ l, groupValue GP l (sr l)
  have hs := hGP.2.2.2.2.1
  obtain ⟨t,ht,hgain⟩ := boundary_marginal_gain GP hGP r _ (hn r) j k hj hk (T / GP.s j)
  let c := GP.s j / (GP.s j + t)
  have hden := add_pos (hs j) ht
  have hc : 0 < c := div_pos (hs j) hden
  have hc1 : c ≤ 1 := (div_le_one hden).2 (by linarith)
  let aug (l : Fin R) := sr l + (if l = r then t • basisVec j else 0)
  have hn' (l i) : 0 ≤ aug l i := by
    apply add_nonneg (hn l i)
    by_cases h : l = r <;> simp [h,basisVec,mk,mul_ite,ht.le]
    split <;> positivity
  refine ⟨fun l => c • aug l,fun l i => mul_nonneg hc.le (hn' l i),?_,?_⟩
  · intro i
    have hA : ∑ l, aug l i = ∑ l, sr l i + (t • basisVec j) i := by
      have H (l : Fin R) : aug l i = sr l i + (if l = r then (t • basisVec j) i else 0) := by
        by_cases hl : l = r <;> simp [aug,hl]
      simp_rw [H]; simp [Finset.sum_add_distrib]
    change ∑ l, c * aug l i ≤ _
    rw [← Finset.mul_sum,hA]
    by_cases hi : i = j
    · subst i
      simp only [basisVec,mk,PiLp.smul_apply,WithLp.ofLp_toLp,if_pos rfl,if_true,smul_eq_mul,mul_one]
      calc
        _ ≤ c * (GP.s j + t) := mul_le_mul_of_nonneg_left (add_le_add (hf j) le_rfl) hc.le
        _ = _ := div_mul_cancel₀ _ hden.ne'
    · simp [basisVec,mk,hi]
      exact (mul_le_mul_of_nonneg_right hc1 (Finset.sum_nonneg fun l _ => hn l i)).trans (by simpa using hf i)
  · apply lt_of_lt_of_le _ (Finset.sum_le_sum fun l _ => scale_lower GP hGP l (aug l) (hn' l) c hc)
    rw [← Finset.mul_sum]
    have change_sum : (∑ l, groupValue GP l (aug l)) =
        T + (groupValue GP r (sr r + t • basisVec j) - groupValue GP r (sr r)) := by
      have eq (l : Fin R) : groupValue GP l (aug l) = groupValue GP l (sr l) +
          (if l = r then groupValue GP r (sr r+t • basisVec j)-groupValue GP r (sr r) else 0) := by
        by_cases hl : l = r <;> simp [aug,hl]
      simp_rw [eq]; simp [Finset.sum_add_distrib,T]
    rw [change_sum]
    change T < GP.s j / (GP.s j+t) * _
    rw [div_mul_eq_mul_div,lt_div_iff₀ hden]
    have H := mul_lt_mul_of_pos_left hgain (hs j)
    have e : GP.s j * (T / GP.s j * t) = T*t := by field_simp [(hs j).ne']
    nlinarith
