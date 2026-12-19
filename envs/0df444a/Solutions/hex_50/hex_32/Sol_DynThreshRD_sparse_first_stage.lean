-- Prove2me | solution 1 for DynThreshRD.sparse_first_stage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:15:07.709264+00:00
-- url     : https://prove2.me/submissions/91870915-323f-4126-909d-b5cccb8d5bb5

import Theorems.hex_ea.hex_4b.Thm_DynThreshRD_sparse_running_density
import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
import Theorems.hex_31.hex_df.Thm_DynThreshRD_sparse_density_curvature
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
open Classical
private def L (ω : ℕ → Obs) := ⌊Yt ω 0⌋₊
private lemma mL : Measurable L := (measurable_snd.snd.comp (measurable_pi_apply _)).nat_floor
private def v (j : ℕ) : ℝ := if active (j/2) ∧ j%2=1 then 0 else 1
private lemma ep (k : ℕ) : 0 < epoch k := by cases k <;> simp [epoch]
private lemma sp (j : ℕ) : 0 < slot j := by
  unfold slot
  split_ifs with h
  · obtain ⟨k,hk⟩ := h; rw [←hk]; exact ep k
  · decide
private lemma d0 (t : ℕ) (ω : ℕ → Obs) :
    density t (St ω t) 0 = if t = slot (L ω) then v (L ω) else 0 := by
  cases t with
  | zero => rw [if_neg (sp _).ne]; rfl
  | succ t =>
    have eh : first (St ω (t+1)) = Yt ω 0 := rfl
    have hb : bump 0 = 0 := by unfold bump; rw [Real.smoothTransition.zero_of_nonpos (by norm_num),zero_mul]
    have hf : flat 0 = 1 := indicator_of_mem (by constructor <;> norm_num) _
    change (if t+1=slot (L ω) then flat 0 * (if active ((L ω)/2) ∧ (L ω)%2=1 then bump (0 / width ((L ω)/2)) else 1) else 0) = _
    simp [hf,v,hb]
private def w (j : ℕ) : ℝ := (1/2:ℝ)^(slot j)*v j
private lemma wnn (j : ℕ) : 0 ≤ w j := by unfold w v; split_ifs <;> positivity
private lemma wle (j : ℕ) : w j ≤ 1 := by
  unfold w v; split_ifs
  · simp
  · rw [mul_one]; exact pow_le_one₀ (by norm_num) (by norm_num)
private lemma wpos : 0 < w 0 := by simp [w,v]
private lemma jumps (t : ℕ) (ω : ℕ → Obs) :
    dQ model ⊤ (1/2) 0 .A t (St ω t) * density t (St ω t) 0 = density t (St ω t) 0 := by
  cases t with
  | zero => simp [density]
  | succ t => rw [(sparse_moment_bounds.2.1 t _ true).2.1,one_mul]
private lemma mreal (ω : ℕ → Obs) : dsum ⊤ (1/2) (fun t => dQ model ⊤ (1/2) 0 .A t (St ω t) * density t (St ω t) 0) = w (L ω) := by
  simp_rw [jumps]
  simp only [dsum,d0,le_top,if_true]
  rw [tsum_eq_single (slot (L ω)) (by intro t ht; rw [if_neg ht,mul_zero]),if_pos rfl]
  rfl
private lemma menn (ω : ℕ → Obs) :
    (∑' t : ℕ, if (t : ℕ∞) ≤ ⊤ then ENNReal.ofReal ((1/2:ℝ)^t*density t (St ω t) 0) else 0) =
    ENNReal.ofReal (w (L ω)) := by
  simp only [le_top,if_true,d0]
  rw [tsum_eq_single (slot (L ω)) (by intro t ht; rw [if_neg ht,mul_zero,ENNReal.ofReal_zero]),if_pos rfl]
  rfl
private lemma hi : Integrable w geom := Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
    (.of_forall fun j => by rw [Real.norm_eq_abs,abs_of_nonneg (wnn j)]; exact wle j)
private lemma pos_int : 0 < ∫ j, w j ∂geom := by
  apply (integral_pos_iff_support_of_nonneg wnn hi).2
  apply lt_of_lt_of_le (b := geom {0})
  · unfold geom
    rw [geometricMeasure_singleton (by intro h; have hh := congrArg Subtype.val h; norm_num at hh)]
    norm_num
  · apply measure_mono
    intro j hj
    rw [mem_singleton_iff.mp hj]
    exact wpos.ne'
theorem solution : Assumption3 model ⊤ (1/2) 0 density ∧ Assumption4 model ⊤ (1/2) 0 density := by
  obtain ⟨C,hC,hs⟩ := sparse_density_curvature
  have mlaw : (law model 0).map L = geom := (sparse_label_envelope 0).1
  refine ⟨⟨sparse_running_density,?_,?_⟩,?_,?_⟩
  · intro t _
    exact .of_forall fun ω => ((hs t (St ω t)).1.1.continuousOn.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num)))
  · simp only [menn]
    rw [← lintegral_map' (Measurable.of_discrete.aemeasurable (f := fun j => ENNReal.ofReal (w j))) mL.aemeasurable,mlaw]
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall wnn)]
    exact ENNReal.ofReal_pos.mpr pos_int
  · intro t _
    refine .of_forall fun ω R a => ?_
    have he : (fun z : ℝ => Q model ⊤ (1/2) 0 R t (St ω t) z a) = fun _ : ℝ => Q model ⊤ (1/2) 0 R t (St ω t) 0 a :=
      funext fun z => ((sparse_moment_bounds.1 t _ _ a).1 R).1
    rw [he]; exact continuousAt_const
  · simp_rw [mreal]
    rw [← integral_map mL.aemeasurable (Measurable.of_discrete (f := w)).aestronglyMeasurable,mlaw]
    exact pos_int
