-- Prove2me | solution 1 for ContrastiveInverts.ce_minimizers_preserve_dot_product
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T19:31:24.617355+00:00
-- url     : https://prove2.me/submissions/ec307169-6d53-4e36-bd08-0158ec2a1ecb

import Mathlib
import Definitions.hex_21.hex_1f.Def_ContrastiveInverts_Basic

open MeasureTheory Filter Topology

namespace ContrastiveInverts

theorem _root_.solution {N : ℕ} (hN : 0 < N) (τ κ : ℝ) (hτ : 0 < τ)
    (hκ : 0 < κ) (H : Set (Vec N → Vec N))
    (hH : ∀ h' ∈ H, (∀ z ∈ Metric.sphere (0 : Vec N) 1,
        h' z ∈ Metric.sphere (0 : Vec N) (Real.sqrt (τ * κ))) ∧
      Measurable (fun z : Sph N => h' z))
    (hflex : ∃ h₀ ∈ H, ∀ z ∈ Metric.sphere (0 : Vec N) 1, ∀ z' ∈ Metric.sphere (0 : Vec N) 1,
      sphModelCond τ h₀ z z' = vmfCond N κ z z')
    (h : Vec N → Vec N) (hh : h ∈ H)
    (hmin : ∀ z ∈ Metric.sphere (0 : Vec N) 1, ∀ h' ∈ H,
      sphCondCrossEntropy κ τ h z ≤ sphCondCrossEntropy κ τ h' z) :
    (∀ z ∈ Metric.sphere (0 : Vec N) 1, ∀ z' ∈ Metric.sphere (0 : Vec N) 1,
      vmfCond N κ z z' = sphModelCond τ h z z') ∧
    (∀ z ∈ Metric.sphere (0 : Vec N) 1, ∀ z' ∈ Metric.sphere (0 : Vec N) 1,
      τ * κ * inner ℝ z z' = inner ℝ (h z) (h z')) := by
  have hn (z : Vec N) (hz : z ∈ Metric.sphere 0 1) :
      ‖h z‖ ^ 2 = τ * κ := by
    have hw : ‖h z‖ = Real.sqrt (τ * κ) := by simpa using (hH h hh).1 z hz
    rw [hw, Real.sq_sqrt (mul_pos hτ hκ).le]
  obtain ⟨h₀,h₀H,he⟩ := hflex
  have opt z hz := hmin z hz h₀ h₀H
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  letI : Nonempty (Sph N) := (NormedSpace.sphere_nonempty.mpr zero_le_one).coe_sort
  let μ := sphereMeasure N
  letI : IsFiniteMeasure μ := by unfold μ sphereMeasure; infer_instance
  letI : μ.IsOpenPosMeasure := by unfold μ sphereMeasure; infer_instance
  have mass := IsOpen.measure_pos (μ := μ) isOpen_univ Set.univ_nonempty
  have unit (x : Sph N) : ‖(x : Vec N)‖ = 1 := by simpa using x.property
  have rad (x : Sph N) : ‖h x‖ = Real.sqrt (τ*κ) := by simpa using (hH h hh).1 x x.property
  have bound (z w : Sph N) : |inner ℝ (h w) (h z)| ≤ τ*κ := by
    simpa [rad, ← sq, Real.sq_sqrt (mul_pos hτ hκ).le] using abs_real_inner_le_norm (h w) (h z)
  have row (z : Sph N) : ∀ᵐ w : Sph N ∂μ,
      inner ℝ (h w) (h z) = τ*κ*inner ℝ (z : Vec N) (w : Vec N) +
        τ*(Real.log (sphModelConst τ h z) - Real.log (vmfConst N κ z)) := by
    let a (w : Sph N) := κ * inner ℝ (z : Vec N) (w : Vec N)
    let b (w : Sph N) := inner ℝ (h w) (h z) / τ
    have ma : Measurable a := by unfold a; fun_prop
    have mb : Measurable b := ((hH h hh).2.inner measurable_const).div_const _
    have ba (w) : a w ∈ Set.Icc (-κ) κ := by
      have ha := abs_real_inner_le_norm (z : Vec N) (w : Vec N)
      rw [unit z, unit w, one_mul] at ha
      exact abs_le.mp (by simpa [a,abs_mul,abs_of_pos hκ] using mul_le_mul_of_nonneg_left ha hκ.le)
    have bb (w) : b w ∈ Set.Icc (-κ) κ := by
      obtain ⟨hl,hu⟩ := abs_le.mp (bound z w)
      exact ⟨(le_div_iff₀ hτ).2 (by linarith),(div_le_iff₀ hτ).2 (by linarith)⟩
    let Z (s : Sph N → ℝ) := ∫ w, Real.exp (s w) ∂μ
    let d (s : Sph N → ℝ) (w : Sph N) := Real.exp (s w) / Z s
    have facts (s : Sph N → ℝ) (ms : Measurable s) (bs : ∀ w, s w ∈ Set.Icc (-κ) κ) :
        0 < Z s ∧ Integrable (d s) μ ∧ (∫ w, d s w ∂μ) = 1 ∧
        MemLp (fun w => -Real.log (d s w)) 2 μ ∧ MemLp (d s) 2 μ := by
      have eb (w) : Real.exp (s w) ∈ Set.Icc (Real.exp (-κ)) (Real.exp κ) :=
        ⟨Real.exp_le_exp.mpr (bs w).1, Real.exp_le_exp.mpr (bs w).2⟩
      have ei := (memLp_of_bounded (ae_of_all μ eb) ms.exp.aestronglyMeasurable 1).integrable (by simp)
      have zp : 0 < Z s := by
        unfold Z
        rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) ei]
        simpa [Function.support,(Real.exp_pos _).ne'] using mass
      refine ⟨zp,ei.div_const _, ?_, ?_, ?_⟩
      · simp [d,integral_div,Z,zp.ne',show (∫ w, Real.exp (s w) ∂μ) ≠ 0 from zp.ne']
      · have lb (w) : -Real.log (d s w) ∈ Set.Icc (-κ + Real.log (Z s)) (κ + Real.log (Z s)) := by
          dsimp only [d]
          rw [Real.log_div (Real.exp_pos _).ne' zp.ne',Real.log_exp]
          obtain ⟨hl,hu⟩ := bs w
          exact ⟨by linarith,by linarith⟩
        exact memLp_of_bounded (ae_of_all μ lb) (ms.exp.div_const _).log.neg.aestronglyMeasurable _
      · exact memLp_of_bounded (ae_of_all μ fun w =>
          (show d s w ∈ Set.Icc (Real.exp (-κ)/Z s) (Real.exp κ/Z s) from
            ⟨div_le_div_of_nonneg_right (eb w).1 zp.le, div_le_div_of_nonneg_right (eb w).2 zp.le⟩))
          (ms.exp.div_const _).aestronglyMeasurable _
    obtain ⟨ap,ai,an,al,ad⟩ := facts a ma ba
    obtain ⟨bp,bi,bn,bl,bd⟩ := facts b mb bb
    let loss (s : Sph N → ℝ) (w : Sph N) := d a w * -Real.log (d s w)
    have ia : Integrable (loss a) μ := ad.integrable_mul al
    have ib : Integrable (loss b) μ := ad.integrable_mul bl
    have le : (∫ w, loss b w ∂μ) ≤ ∫ w, loss a w ∂μ := by
      apply (opt z z.property).trans_eq
      exact integral_congr_ae (ae_of_all μ fun w => by simp [sphCondCrossEntropy,he z z.property w w.property,loss,d,a,Z,vmfCond,vmfConst,μ])
    have posA (w) : 0 < d a w := div_pos (Real.exp_pos _) ap
    have posB (w) : 0 < d b w := div_pos (Real.exp_pos _) bp
    have aux (w) : loss a w - loss b w = d a w * Real.log (d b w / d a w) := by
      rw [Real.log_div (posB w).ne' (posA w).ne']; unfold loss; ring
    have step (w) : loss a w - loss b w ≤ d b w - d a w := by
      rw [aux]
      have hh := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos (posB w) (posA w))) (posA w).le
      rwa [mul_sub,mul_div_cancel₀ _ (posA w).ne',mul_one] at hh
    have eq := (integral_eq_iff_of_ae_le (ia.sub ib) (bi.sub ai) (ae_of_all μ step)).mp (by
      simp only [Pi.sub_apply]
      rw [integral_sub ia ib,integral_sub bi ai,bn,an]
      exact le_antisymm (by have t := integral_mono (ia.sub ib) (bi.sub ai) step; simp only [Pi.sub_apply] at t; rw [integral_sub ia ib,integral_sub bi ai,bn,an] at t; exact t) (by linarith))
    filter_upwards [eq] with w hw
    change loss a w - loss b w = d b w - d a w at hw
    have same : d b w / d a w = 1 := by
      by_contra ne
      have hs := mul_lt_mul_of_pos_left (Real.log_lt_sub_one_of_pos (div_pos (posB w) (posA w)) ne) (posA w)
      rw [← aux,mul_sub,mul_div_cancel₀ _ (posA w).ne',mul_one] at hs
      exact hs.ne hw
    have heq := congrArg Real.log ((div_eq_one_iff_eq (posA w).ne').mp same)
    simp only [d,Real.log_div (Real.exp_pos _).ne' bp.ne',Real.log_div (Real.exp_pos _).ne' ap.ne',Real.log_exp] at heq
    change inner ℝ (h w) (h z) / τ - _ = κ * inner ℝ (z : Vec N) (w : Vec N) - _ at heq
    change _ = _ + τ*(Real.log (Z b) - Real.log (Z a))
    field_simp [hτ.ne'] at heq
    linarith
  have extend (f g : Sph N → ℝ) (cf : Continuous f) (cg : Continuous g)
      (e : ∀ᵐ w ∂μ, f w ≤ g w) (w : Sph N) : f w ≤ g w := by
    have ht := μ.dense_of_ae e w
    rwa [(isClosed_le cf cg).closure_eq] at ht
  have aeGram (z : Sph N) : ∀ᵐ w : Sph N ∂μ,
      inner ℝ (h w) (h z) = τ*κ*inner ℝ (z : Vec N) (w : Vec N) := by
    let c := τ*(Real.log (sphModelConst τ h z) - Real.log (vmfConst N κ z))
    let F (w : Sph N) := τ*κ*inner ℝ (z : Vec N) (w : Vec N) + c
    have cf : Continuous F := by unfold F; fun_prop
    have upper := extend F (fun _ => τ*κ) cf continuous_const (by
      filter_upwards [row z] with w hw
      exact hw.symm.le.trans (abs_le.mp (bound z w)).2) z
    let nz : Sph N := ⟨-(z : Vec N), by simpa [Metric.mem_sphere,dist_zero_right,unit]⟩
    have lower := extend (fun _ => -(τ*κ)) F continuous_const cf (by
      filter_upwards [row z] with w hw
      exact ((abs_le.mp (bound z w)).1).trans hw.le) nz
    simp [F,nz,real_inner_self_eq_norm_sq,unit] at upper lower
    have zero : c = 0 := by linarith
    filter_upwards [row z] with w hw
    exact hw.trans (by change _ + c = _; rw [zero,add_zero])
  have gram (z v : Sph N) : inner ℝ (h v) (h z) = τ*κ*inner ℝ (z : Vec N) (v : Vec N) := by
    let f (w : Sph N) := (τ*κ*inner ℝ (z : Vec N) (w : Vec N) - inner ℝ (h v) (h z))^2
    let g (w : Sph N) := (τ*κ)*(2*(τ*κ)-2*(τ*κ*inner ℝ (v : Vec N) (w : Vec N)))
    have bd := extend f g (by unfold f; fun_prop) (by unfold g; fun_prop) (by
      filter_upwards [aeGram z,aeGram v] with w hw hv
      have cs := abs_real_inner_le_norm (h w - h v) (h z)
      have sqle := pow_le_pow_left₀ (abs_nonneg _) cs 2
      rw [sq_abs,inner_sub_left,mul_pow,norm_sub_sq_real,hn _ w.property,hn _ v.property,hn _ z.property,hv,hw] at sqle
      dsimp [f,g]
      linarith) v
    simp [f,g,real_inner_self_eq_norm_sq,unit] at bd
    nlinarith [sq_nonneg (τ*κ*inner ℝ (z : Vec N) (v : Vec N) - inner ℝ (h v) (h z))]
  have score (z w : Sph N) : inner ℝ (h w) (h z) / τ = κ * inner ℝ (z : Vec N) (w : Vec N) := by
    rw [gram]; field_simp
  constructor
  · intro z hz w hw
    unfold vmfCond sphModelCond vmfConst sphModelConst
    rw [score ⟨z,hz⟩ ⟨w,hw⟩]
    congr 1
    exact integral_congr_ae (ae_of_all μ fun v => congrArg Real.exp (score ⟨z,hz⟩ v).symm)
  · intro z hz w hw
    rw [real_inner_comm (h w) (h z)]
    exact (gram ⟨z,hz⟩ ⟨w,hw⟩).symm

end ContrastiveInverts
