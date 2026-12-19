-- Prove2me | solution 1 for DynThreshRD.sparse_joint_derivatives
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:15:42.128416+00:00
-- url     : https://prove2.me/submissions/fbbcb55c-9bd8-429f-9d2a-dd0b6103c00c

import Theorems.hex_2d.hex_60.Thm_DynThreshRD_sparse_discounted_envelopes
import Theorems.hex_47.hex_c4.Thm_DynThreshRD_sparse_moment_bounds
import Theorems.hex_31.hex_df.Thm_DynThreshRD_sparse_density_curvature
open DynThreshRD DynThreshRD.SparseDesign MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology
noncomputable section
private abbrev I := Icc ((0:ℝ)-1/4) (0+1/4)
private lemma dconst {g : ℝ → ℝ} {v : ℝ} (hf : EqOn g (fun _ => v) I) (x : ℝ) (hx : x ∈ I) :
    d2within 0 (1/4) g x = 0 := by
  have he : EqOn (derivWithin g I) (fun _ => 0) I := fun y hy => by
    rw [derivWithin_congr hf (hf hy),derivWithin_fun_const]; rfl
  unfold d2within
  rw [derivWithin_congr he (he hx),derivWithin_fun_const]; rfl
private lemma scale {g : ℝ → ℝ} (hg : TwiceDiffOn 0 (1/4) g) (v : ℝ) :
    TwiceDiffOn 0 (1/4) (fun x => v*g x) ∧
    ∀ x, d2within 0 (1/4) (fun x => v*g x) x = v * d2within 0 (1/4) g x := by
  have he : derivWithin (fun x => v*g x) I = fun x => v*derivWithin g I x := funext fun _ => derivWithin_const_mul_field _
  refine ⟨⟨(differentiableOn_const v).mul hg.1,?_⟩,?_⟩
  · rw [he]; exact (differentiableOn_const v).mul hg.2
  · intro x; unfold d2within; rw [he,derivWithin_const_mul_field]

theorem solution : JointSecondDerivEnvelope model ⊤ (1/2) 0 density := by
  obtain ⟨C,hC,hf⟩ := sparse_density_curvature
  have h2 : 0 ≤ 2*C := by linarith
  obtain ⟨hE,hS,_⟩ := sparse_discounted_envelopes (2*C) h2
  refine ⟨1/4,by norm_num,fun t s => (2*C)*envelope t s,?_,?_⟩
  · intro t _
    refine ⟨measurable_const.mul (hE t).1,?_⟩
    intro s R a
    let q := Q model ⊤ (1/2) 0 R t s 0 a
    have he : (fun z : ℝ => Q model ⊤ (1/2) 0 R t s z a * density t s z) = fun z => q * density t s z :=
      funext fun z => congrArg (· * density t s z) (((sparse_moment_bounds.1 t s z a).1 R).1)
    rw [he]
    obtain ⟨hd,hder⟩ := scale (hf t s).1 q
    refine ⟨hd,fun z hz => ?_⟩
    rw [hder,abs_mul]
    have hpos := mul_nonneg h2 (zero_le_one.trans ((hE t).2.1 s))
    rcases (hf t s).2.2 with ⟨v,hv⟩ | ⟨ht,hY⟩
    · simpa only [dconst hv z hz,abs_zero,mul_zero] using hpos
    · cases t with
      | zero => omega
      | succ t =>
        cases R with
        | Y =>
          have eq : q = 0 := (sparse_moment_bounds.2.1 t s a).1.trans hY
          simpa only [eq,abs_zero,zero_mul] using hpos
        | A =>
          have ha : |q| ≤ 2 := (sparse_moment_bounds.2.1 t s a).2.2
          calc
            _ ≤ 2 * (C * envelope (t+1) s) := mul_le_mul ha ((hf _ s).2.1 z hz).1 (abs_nonneg _) (by norm_num)
            _ = _ := (mul_assoc _ _ _).symm
  · simpa only [le_top,if_true] using hS
