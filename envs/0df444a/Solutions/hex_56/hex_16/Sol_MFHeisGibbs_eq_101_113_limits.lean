-- Prove2me | solution 1 for MFHeisGibbs.eq_101_113_limits
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T02:10:33.268899+00:00
-- url     : https://prove2.me/submissions/43c39a97-2c5b-4440-bce1-37c961baa35a

/- Physical spectral-gap proof of arXiv:2607.21798 (Formal Papers, PaperLib and Tau Ceti, Apache 2.0). The mission model supplies the physical definitions. -/
import Definitions.hex_83.hex_65.Def_DaviesMFHeis_Model
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators

noncomputable section
set_option maxHeartbeats 3200000

/-! phase.ZeroTemperatureLimits -/
section
open Filter Topology Matrix MFHeisGibbs
namespace PhaseDiagram

/-- Detailed balance determines the positive-frequency limit from the negative tail. -/
theorem filter_zero_temperature {f : ℝ → ℂ} {c₀ cm : ℝ} (hf : KMSRel f) (h0 : f 0 = c₀)
    (hm : Tendsto f atBot (𝓝 (cm : ℂ))) (ν : ℝ) :
    Tendsto (fun β : ℝ => f (β * ν)) atTop (𝓝 (fInf c₀ cm ν : ℂ)) := by
  rcases lt_trichotomy ν 0 with hn | rfl | hp
  · simpa [fInf, hn, Function.comp_def] using
      hm.comp ((tendsto_mul_const_atBot_of_neg hn).2 (tendsto_id (α := ℝ)))
  · simp [fInf, h0]
  · have hx : Tendsto (fun β : ℝ => β * ν) atTop atTop :=
      (tendsto_mul_const_atTop_of_pos hp).2 tendsto_id
    have hminus : Tendsto (fun β : ℝ => -(β * ν)) atTop atBot := tendsto_neg_atTop_atBot.comp hx
    have hexp : Tendsto (fun β : ℝ => Real.exp (-(β * ν) / 2)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp ((tendsto_div_const_atBot_of_pos (by norm_num : (0:ℝ) < 2)).2 hminus)
    have hE := (Complex.continuous_ofReal.tendsto 0).comp hexp
    have hF := (continuous_star.tendsto (cm : ℂ)).comp (hm.comp hminus)
    have hlim : Tendsto (fun β : ℝ => f (β*ν)) atTop (𝓝 ((0 : ℂ) * star (cm : ℂ))) :=
      (hE.mul hF).congr' (Eventually.of_forall fun β => (hf.2 (β*ν)).symm)
    simpa [fInf, hp.not_gt, hp.ne'] using hlim

theorem lindblad_tendsto {l : Filter ℝ} {n : ℕ} {T : ℝ → Module.End ℂ (Op n)} {S : Module.End ℂ (Op n)}
    (h : ∀ X, Tendsto (fun β => T β X) l (𝓝 (S X))) (X : Op n) :
    Tendsto (fun β => lindbladOf (T β) X) l (𝓝 (lindbladOf S X)) := by
  change Tendsto (fun β => T β X - (1/2 : ℂ) • (T β 1 * X + X * T β 1)) l
    (𝓝 (S X - (1/2 : ℂ) • (S 1 * X + X * S 1)))
  exact (h X).sub (tendsto_const_nhds.smul (((h 1).mul tendsto_const_nhds).add (tendsto_const_nhds.mul (h 1))))

/-- The mission's Davies generator converges at zero temperature, pointwise on observables. -/
theorem davies_zero_temperature {f : ℝ → ℂ} {c₀ cm : ℝ} (hf : KMSRel f) (h0 : f 0 = c₀)
    (hm : Tendsto f atBot (𝓝 (cm : ℂ))) (n : ℕ) (X : Op n) :
    Tendsto (fun β : ℝ => LD β f n X) atTop (𝓝 (LDinf c₀ cm n X)) := by
  apply lindblad_tendsto _ X
  intro Y
  simp only [transD, LinearMap.sum_apply, LinearMap.smul_apply]
  apply tendsto_finsetSum; intro i _
  apply tendsto_finsetSum; intro a _
  apply tendsto_finsetSum; intro ν _
  apply Filter.Tendsto.smul _ tendsto_const_nhds
  apply Complex.continuous_ofReal.tendsto _ |>.comp
  simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (filter_zero_temperature hf h0 hm ν).norm.pow 2

/-- The same coefficient limit applies before taking each coherent jump's sandwich. -/
theorem coherent_zero_temperature {f : ℝ → ℂ} {c₀ cm : ℝ} (hf : KMSRel f) (h0 : f 0 = c₀)
    (hm : Tendsto f atBot (𝓝 (cm : ℂ))) (n : ℕ) (X : Op n) :
    Tendsto (fun β : ℝ => LC β f n X) atTop (𝓝 (LCinf c₀ cm n X)) := by
  have hj (i : Fin n) (a : Fin 3) : Tendsto (fun β : ℝ => sigFilter (fun ν => f (β*ν)) i a)
      atTop (𝓝 (sigFilter (fun ν => (fInf c₀ cm ν : ℂ)) i a)) := by
    unfold sigFilter bohrFilter
    exact tendsto_finsetSum _ fun ν _ => (filter_zero_temperature hf h0 hm ν).smul tendsto_const_nhds
  apply lindblad_tendsto _ X
  intro Y
  simp only [transC, LinearMap.sum_apply]
  apply tendsto_finsetSum; intro i _
  apply tendsto_finsetSum; intro a _
  have h := hj i a
  exact (((continuous_id.matrix_conjTranspose.tendsto _).comp h).mul tendsto_const_nhds).mul h

end PhaseDiagram
end

/-! phase.GaussianKernelOverlap -/
section
open Real Matrix MFHeisGibbs MeasureTheory ProbabilityTheory
namespace PhaseDiagram

/-- Completing the square separates suppression between different Bohr frequencies
from an expectation over the fixed Gaussian used in `bSigma`. -/
theorem gaussian_kernel_overlap (f : ℝ → ℂ) {β s : ℝ} (hβ : 0 < β) (hs : 0 < s) (ν μ : ℝ) :
    oftKernel β s f ν μ =
      Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2)) *
        ∫ u : ℝ, ‖f (u + β * ((ν + μ)/2))‖ ^ 2 ∂(gaussianReal (s^2/2) (s^2).toNNReal) := by
  let m := (ν + μ)/2
  let c := s^2/2 - β*m
  let E := Real.exp (-(β * (ν - μ)) ^ 2 / (8 * s ^ 2))
  let G := fun u : ℝ => gaussianPDFReal (s^2/2) (s^2).toNNReal u * ‖f (u + β*m)‖^2
  have hv : (s^2).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (sq_pos_of_pos hs)).ne'
  have hco : ((s^2).toNNReal : ℝ) = s^2 := by simp [sq_nonneg]
  have hsqrt : Real.sqrt (2 * Real.pi * s^2) = Real.sqrt (2 * Real.pi) * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hs.le]
  have product (ω : ℝ) : gHat β s (ω-ν) * gHat β s (ω-μ) =
      β * E * gaussianPDFReal (s^2/2) (s^2).toNNReal (β*ω+c) := by
    simp only [gHat, gaussianPDFReal, hco, hsqrt]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (by positivity), ← Real.exp_add]
    dsimp only [E, c, m]
    have hpow : - (β^2 * (ω-ν)^2) / (4*s^2) + - (β^2 * (ω-μ)^2) / (4*s^2) =
        - (β*(ν-μ))^2 / (8*s^2) + - (β*ω+(s^2/2 - β*((ν+μ)/2))-s^2/2)^2 / (2*s^2) := by
      field_simp
      ring
    rw [hpow, Real.exp_add]
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have hshift : (∫ ω : ℝ, G (β*ω+c)) = β⁻¹ * ∫ u, G u := by
    change (∫ ω : ℝ, (fun y => G (y+c)) (β*ω)) = _
    have eq := Measure.integral_comp_mul_left (fun y => G (y+c)) β
    simpa only [integral_add_right_eq_self G c, abs_of_pos (inv_pos.mpr hβ), smul_eq_mul] using eq
  rw [integral_gaussianReal_eq_integral_smul hv]
  change oftKernel β s f ν μ = E * ∫ u, G u
  calc
    _ = ∫ ω : ℝ, (β*E) * G (β*ω+c) := by
      apply integral_congr_ae
      filter_upwards [] with ω
      rw [mul_assoc, product]
      simp only [G, show β*ω+c+β*m=β*ω+s^2/2 by dsimp [c]; ring]
      ring
    _ = _ := by rw [integral_const_mul, hshift]; field_simp

end PhaseDiagram
end

/-! phase.GaussianKernelLimits -/
section
open Filter Topology MeasureTheory ProbabilityTheory MFHeisGibbs
namespace PhaseDiagram

private noncomputable def meanWeight (s : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℝ :=
  ∫ u : ℝ, ‖f (u+x)‖^2 ∂(gaussianReal (s^2/2) (s^2).toNNReal)

private theorem mean_limit {s : ℝ} {f : ℝ → ℂ} (hf : IsKMSFilter f) {l : Filter ℝ}
    [l.IsCountablyGenerated] (shift : ℝ → ℝ) (g : ℝ → ℂ)
    (h : ∀ u, Tendsto (fun β => f (u + shift β)) l (𝓝 (g u))) :
    Tendsto (fun β => meanWeight s f (shift β)) l
      (𝓝 (∫ u : ℝ, ‖g u‖ ^ 2 ∂(gaussianReal (s^2/2) (s^2).toNNReal))) := by
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun β => ((hf.1.1.comp (continuous_id.add continuous_const)).norm.pow 2).aestronglyMeasurable
  · exact Eventually.of_forall fun β => ae_of_all _ fun u => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg ‖f (u+shift β)‖)]
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hf.2.1 (u+shift β)) 2
  · exact integrable_const 1
  · exact ae_of_all _ fun u => (h u).norm.pow 2

private theorem mean_nhds_zero {s m : ℝ} {f : ℝ → ℂ} (hf : IsKMSFilter f) :
    Tendsto (fun β => meanWeight s f (β*m)) (𝓝 0) (𝓝 (bSigma s f)) := by
  apply mean_limit hf (· * m) f
  intro u
  apply (hf.1.1.tendsto u).comp
  have cont : Continuous (fun β : ℝ => u + β*m) := by fun_prop
  simpa using cont.tendsto (0:ℝ)

private theorem mean_at_top {s m : ℝ} {f : ℝ → ℂ} {c₀ cm : ℝ} (hf : IsKMSFilter f)
    (h0 : f 0 = c₀) (hm : Tendsto f atBot (𝓝 (cm : ℂ))) :
    Tendsto (fun β => meanWeight s f (β*m)) atTop
      (𝓝 (if m < 0 then cm^2 else if m=0 then bSigma s f else 0)) := by
  rcases lt_trichotomy m 0 with hn | rfl | hp
  · have h := mean_limit (s := s) hf (· * m) (fun _ => (cm:ℂ)) fun u =>
      hm.comp (tendsto_atBot_add_const_left atTop u ((tendsto_mul_const_atBot_of_neg hn).2 tendsto_id))
    simpa [hn, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  · simpa [meanWeight, bSigma] using (tendsto_const_nhds (x := bSigma s f) (f := (atTop : Filter ℝ)))
  · have hplus : Tendsto f atTop (𝓝 0) := by simpa [fInf, show ¬ (1:ℝ)<0 by norm_num] using filter_zero_temperature hf.1 h0 hm 1
    have h := mean_limit (s := s) hf (· * m) (fun _ => (0:ℂ)) fun u =>
      hplus.comp (tendsto_atTop_add_const_left atTop u ((tendsto_mul_const_atTop_of_pos hp).2 tendsto_id))
    simpa [hp.not_gt, hp.ne'] using h

theorem oft_kernel_cold {f : ℝ → ℂ} {c₀ cm s : ℝ} (hs : 0 < s) (hf : IsKMSFilter f)
    (h0 : f 0 = c₀) (hm : Tendsto f atBot (𝓝 (cm : ℂ))) (ν μ : ℝ) :
    Tendsto (fun β => oftKernel β s f ν μ) atTop
      (𝓝 (if μ = ν then (if ν < 0 then cm^2 else if ν=0 then bSigma s f else 0) else 0)) := by
  let E := fun β : ℝ => Real.exp (-(β * (ν-μ))^2 / (8*s^2))
  have eq : (fun β => E β * meanWeight s f (β*((ν+μ)/2))) =ᶠ[atTop] (fun β => oftKernel β s f ν μ) := by
    filter_upwards [eventually_gt_atTop 0] with β hβ
    exact (gaussian_kernel_overlap f hβ hs ν μ).symm
  apply Tendsto.congr' eq
  have H := mean_at_top (s := s) (m := (ν+μ)/2) hf h0 hm
  by_cases e : μ = ν
  · subst μ
    simpa [E, add_halves, add_div] using H
  · have coef : -((ν-μ)^2 / (8*s^2)) < 0 := neg_neg_of_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr (Ne.symm e))) (by positivity))
    have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_const_mul_pow_atTop (n := 2) (by decide) coef)
    have hE : Tendsto E atTop (𝓝 0) := by
      have heq : E = fun β : ℝ => Real.exp ((-((ν-μ)^2/(8*s^2)))*β^2) := by
        funext β
        dsimp [E]
        congr 1
        ring
      rw [heq]
      exact ht
    simpa [e] using hE.mul H

theorem oft_kernel_hot {f : ℝ → ℂ} {s : ℝ} (hs : 0 < s) (hf : IsKMSFilter f) (ν μ : ℝ) :
    Tendsto (fun β => oftKernel β s f ν μ) (𝓝[>] 0) (𝓝 (bSigma s f)) := by
  have eq : (fun β : ℝ => Real.exp (-(β*(ν-μ))^2/(8*s^2)) * meanWeight s f (β*((ν+μ)/2)))
      =ᶠ[𝓝[>] 0] (fun β => oftKernel β s f ν μ) := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    exact (gaussian_kernel_overlap f hβ hs ν μ).symm
  apply Tendsto.congr' eq
  have he : Continuous (fun β : ℝ => Real.exp (-(β*(ν-μ))^2/(8*s^2))) := by fun_prop
  simpa using ((he.tendsto 0).mul (mean_nhds_zero (s := s) (m := (ν+μ)/2) hf)).mono_left nhdsWithin_le_nhds

end PhaseDiagram
end

/-! variational.KMS -/
section
/-! # Faithfulness of the mission's KMS inner product

At every finite inverse temperature the weight in the KMS inner product is
strictly positive. Its square root embeds the inner product into the
Hilbert–Schmidt inner product by sandwiching observables on both sides. -/

namespace DaviesMissionPort

open Matrix MFHeisGibbs ComplexConjugate
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator

private theorem gibbsExp_posDef (n : ℕ) (t : ℝ) :
    (NormedSpace.exp ((-(t : ℂ)) • Hn n)).PosDef := by
  have h := (Hn_isHermitian n).smul (show IsSelfAdjoint (-(t : ℂ)) by simp [IsSelfAdjoint])
  exact h.isSelfAdjoint.exp_nonneg.posSemidef.posDef_iff_isUnit.mpr (Matrix.isUnit_exp _)

/-- Positive partition function of the mission's concrete Hamiltonian. -/
theorem partition_pos (n : ℕ) (β : ℝ) : 0 < partition β n :=
  (Complex.pos_iff.mp (gibbsExp_posDef n β).trace_pos).1

/-- Every real power of the Gibbs density is positive definite. -/
theorem rhoPow_posDef (n : ℕ) (β a : ℝ) : (rhoPow β a n).PosDef := by
  unfold rhoPow
  have hcoef : 0 < partition β n ^ (-a) := Real.rpow_pos_of_pos (partition_pos n β) _
  exact (gibbsExp_posDef n (a * β)).smul (Complex.pos_iff.mpr ⟨hcoef, by simp⟩)

/-- Core for the KMS inner product using precisely the platform's trace formula. -/
@[instance_reducible] noncomputable def missionKMSCore (n : ℕ) (β : ℝ) : InnerProductSpace.Core ℂ (Op n) := by
  let R := rhoPow β (1 / 2) n
  have hR : R.PosDef := rhoPow_posDef n β _
  have hsquare : ∃ Q : Op n, IsUnit Q ∧ IsSelfAdjoint Q ∧ R = Q * Q :=
    CStarAlgebra.isStrictlyPositive_iff_exists_isUnit_and_isSelfAdjoint_and_eq_mul_self.mp
      hR.isStrictlyPositive
  let Q := hsquare.choose
  have hunit : IsUnit Q := hsquare.choose_spec.1
  have hHerm : IsSelfAdjoint Q := hsquare.choose_spec.2.1
  have hQQ : R = Q * Q := hsquare.choose_spec.2.2
  have hnorm (X : Op n) : kmsInner β X X =
      ((Q * X * Q)ᴴ * (Q * X * Q)).trace := by
    change (R * Xᴴ * R * X).trace = _
    rw [hQQ]
    simp only [conjTranspose_mul, hHerm.isHermitian.eq, mul_assoc]
    rw [Matrix.trace_mul_comm Q]
    simp only [mul_assoc]
  exact {
    inner := kmsInner β
    conj_inner_symm := by
      intro X Y
      change star (R * Yᴴ * R * X).trace = (R * Xᴴ * R * Y).trace
      rw [← Matrix.trace_conjTranspose]
      simp only [conjTranspose_mul, hR.isHermitian.eq, conjTranspose_conjTranspose, mul_assoc]
      rw [Matrix.trace_mul_comm R]
      simp only [mul_assoc]
    re_inner_nonneg := fun X ↦ by
      rw [hnorm]
      exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1
    add_left := fun X Y Z ↦ by simp [kmsInner, Matrix.mul_add, Matrix.add_mul]
    smul_left := fun X Y r ↦ by simp [kmsInner]
    definite := fun X hx ↦ by
      rw [hnorm, Matrix.trace_conjTranspose_mul_self_eq_zero_iff] at hx
      apply hunit.mul_left_cancel
      apply hunit.mul_right_cancel
      simpa using hx
  }

end DaviesMissionPort
end

/-! GeneratorCoordinates -/
section
/-! Coordinate changes between the mission's eigendecomposition and the
spectral-calculus, energy-subtype formula used by the Formal Papers proof. -/

namespace HeisenbergPort
open Matrix
open scoped Matrix
variable {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]

theorem specProj_cfc {H : Matrix d d ℂ} (hH : H.IsHermitian) (E : ℝ) :
    MFHeisGibbs.specProj hH E = cfc (Set.indicator {E} (1 : ℝ → ℝ)) H := by
  classical
  rw [hH.cfc_eq, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply, MFHeisGibbs.specProj]
  have hd : (fun i => if hH.eigenvalues i = E then (1 : ℂ) else 0) =
      RCLike.ofReal ∘ (Set.indicator {E} (1 : ℝ → ℝ)) ∘ hH.eigenvalues := by
    funext i
    by_cases h : hH.eigenvalues i = E <;> simp [h, Function.comp_def]
  rw [hd]
  rfl

theorem bohrFrequencies_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    MFHeisGibbs.bohrFreqs hH =
      Finset.univ.image (fun p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH =>
        (p.1 : ℝ) - (p.2 : ℝ)) := by
  classical
  ext w
  simp only [MFHeisGibbs.bohrFreqs, Finset.mem_image, Finset.mem_product, Finset.mem_univ,
    true_and, Prod.exists, Subtype.exists]
  constructor
  · rintro ⟨a, b, ⟨ha, hb⟩, rfl⟩
    exact ⟨a, ha, b, hb, rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨a, b, ⟨ha, hb⟩, rfl⟩

theorem bohrComponent_subtype {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : Matrix d d ℂ) (w : ℝ) :
    MFHeisGibbs.bohrComp hH A w =
      ∑ p : MFHeisGibbs.specFinset hH × MFHeisGibbs.specFinset hH,
        if (p.1 : ℝ) - (p.2 : ℝ) = w then
          cfc (Set.indicator {(p.1 : ℝ)} (1 : ℝ → ℝ)) H * A *
            cfc (Set.indicator {(p.2 : ℝ)} (1 : ℝ → ℝ)) H else 0 := by
  classical
  let levels := MFHeisGibbs.specFinset hH
  let f (x y : ℝ) : Matrix d d ℂ :=
    if x - y = w then cfc (Set.indicator {x} (1 : ℝ → ℝ)) H * A *
      cfc (Set.indicator {y} (1 : ℝ → ℝ)) H else 0
  simp only [MFHeisGibbs.bohrComp, specProj_cfc, Fintype.sum_prod_type]
  change (∑ x ∈ levels, ∑ y ∈ levels, f x y) = ∑ x : levels, ∑ y : levels, f x y
  rw [Finset.sum_coe_sort levels (fun x : ℝ => ∑ y : levels, f x y)]
  exact Finset.sum_congr rfl fun x _ => (Finset.sum_coe_sort levels (f x)).symm

theorem daviesGen_action {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ)
    (β : ℝ) (X : Matrix d d ℂ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A X =
      ∑ w ∈ MFHeisGibbs.bohrFreqs hH, (min 1 (Real.exp (-β * w)) : ℝ) •
        ∑ j, let B := MFHeisGibbs.bohrComp hH (A j) w
             Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B)) := by
  classical
  simp [DaviesMFHeis.daviesGen, DaviesMFHeis.metropolis, DaviesMFHeis.dissipator,
    LinearMap.sum_apply, mul_assoc, neg_mul, Complex.coe_smul]

end HeisenbergPort
end

/-! Papers.arxiv_2607_21798.EnergyNormalization -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy conventions in the mean-field Heisenberg model

The energies in Appendix A.3.3 refer to the Hamiltonian in Eq. (1.1). Section 2
uses a shifted and rescaled energy. The following identities compare their Gibbs
weights and the Metropolis factors in Definition 2.5 on common spin sectors.
-/

namespace Papers.arxiv_2607_21798

section

/-- Energy in a spin-`s` sector from the last display of Appendix A.3.3. -/
noncomputable def pairEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  3 / 8 - s * (s + 1) / (2 * (n : ℕ))

/-- Shifted and rescaled energy in Proposition 2.3 and Remark 2.4. -/
noncomputable def workingEnergy (n : ℕ+) (s : ℝ) : ℝ :=
  -(s * (s + 1)) / (n : ℕ)

/-- Formula for the working sector energy. -/
theorem workingEnergy_def (n : ℕ+) (s : ℝ) :
    workingEnergy n s = -(s * (s + 1)) / (n : ℕ) := rfl

/-- Working energy gap between adjacent spin sectors. -/
theorem workingEnergy_sub_succ (n : ℕ+) (s : ℝ) :
    workingEnergy n s - workingEnergy n (s + 1) = 2 * (s + 1) / (n : ℕ) := by
  simp only [workingEnergy]
  ring

/-- Exact relation between the sector energy conventions. -/
theorem pairEnergy_eq (n : ℕ+) (s : ℝ) :
    pairEnergy n s = 3 / 8 + workingEnergy n s / 2 := by
  have hn : (n : ℕ) ≠ 0 := n.ne_zero
  unfold pairEnergy workingEnergy
  field_simp
  ring

/-- The additive shift disappears from a Bohr frequency. -/
theorem pairEnergy_sub (n : ℕ+) (s t : ℝ) :
    pairEnergy n s - pairEnergy n t = (workingEnergy n s - workingEnergy n t) / 2 := by
  rw [pairEnergy_eq, pairEnergy_eq]
  ring

/-- The unnormalized Gibbs weights differ by a sector-independent factor at matched temperatures. -/
theorem pairEnergy_boltzmann (n : ℕ+) (β s : ℝ) :
    Real.exp (-β * pairEnergy n s) =
      Real.exp (-β * (3 / 8)) * Real.exp (-(β / 2) * workingEnergy n s) := by
  rw [← Real.exp_add, pairEnergy_eq]
  congr 1
  ring

/-- Equality of each Metropolis coefficient after matching the inverse temperatures. -/
theorem pairEnergy_metropolis (n : ℕ+) (β s t : ℝ) :
    min 1 (Real.exp (-β * (pairEnergy n s - pairEnergy n t))) =
      min 1 (Real.exp (-(β / 2) * (workingEnergy n s - workingEnergy n t))) := by
  rw [pairEnergy_sub]
  ring_nf

/-- For two qubits the spin-zero to spin-one level spacing distinguishes the conventions. -/
theorem two_qubit_level_spacings :
    pairEnergy 2 0 - pairEnergy 2 1 = 1 / 2 ∧ workingEnergy 2 0 - workingEnergy 2 1 = 1 := by
  norm_num [pairEnergy, workingEnergy]

end

end Papers.arxiv_2607_21798
end

/-! Papers.arxiv_2607_21798.SpinBohr -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Bohr components under the two Hamiltonian conventions

The calculations use the same spin-space projectors on both sides, as in Proposition 2.3
and Appendix A.3.3. They apply to any family of matrices assigned to those sectors. In
particular, the regrouping of degenerate Bohr frequencies does not require a simple spectrum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

/-- Distinct differences of sector energies. An ordered pair indexes target then source. -/
noncomputable def sectorFrequencies (energy : ι → ℝ) : Finset ℝ :=
  Finset.univ.image (fun p : ι × ι ↦ energy p.1 - energy p.2)

/-- The component of a jump at a given Bohr frequency in a spin-sector decomposition. -/
noncomputable def sectorComponent (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) : Matrix d d ℂ :=
  ∑ p : ι × ι, if energy p.1 - energy p.2 = ω then P p.1 * J * P p.2 else 0

/-- Definition 2.5 evaluated using sector energies and projectors, including the loss term. -/
noncomputable def sectorDavies (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ ω ∈ sectorFrequencies energy, (min 1 (Real.exp (-β * ω)) : ℝ) •
    ∑ k, let B := sectorComponent energy P (J k) ω
         Bᴴ * X * B - (1 / 2 : ℂ) • (Bᴴ * B * X + X * (Bᴴ * B))

/-- Passing to Eq. (1.1) halves the set of distinct working frequencies bijectively. -/
theorem sectorFrequencies_pair (n : ℕ+) (s : ι → ℝ) :
    sectorFrequencies (pairEnergy n ∘ s) =
      (sectorFrequencies (workingEnergy n ∘ s)).image (· / 2) := by
  unfold sectorFrequencies
  rw [Finset.image_image]
  apply Finset.image_congr
  intro p _
  exact pairEnergy_sub n _ _

/-- The jumps have identical components at corresponding frequencies. -/
theorem sectorComponent_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : Matrix d d ℂ) (ω : ℝ) :
    sectorComponent (pairEnergy n ∘ s) P J (ω / 2) =
      sectorComponent (workingEnergy n ∘ s) P J ω := by
  have half_eq (x y : ℝ) : x / 2 = y / 2 ↔ x = y := by constructor <;> intro h <;> linarith
  simp only [sectorComponent, Function.comp_apply, pairEnergy_sub, half_eq]

/-- With the common spectral projectors, Eq. (1.1) at `β` and the working Hamiltonian at
`β/2` give exactly the same Heisenberg-picture Davies map on each observable. -/
theorem sectorDavies_pair (n : ℕ+) (s : ι → ℝ) (P : ι → Matrix d d ℂ)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    sectorDavies (pairEnergy n ∘ s) P J β X =
      sectorDavies (workingEnergy n ∘ s) P J (β / 2) X := by
  unfold sectorDavies
  rw [sectorFrequencies_pair, Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro ω _
    simp only [sectorComponent_pair, show -β * (ω / 2) = -(β / 2) * ω by ring]
  · intro x _ y _ h
    linarith [show x / 2 = y / 2 from h]

/-- Frequency filtering is complex-linear in the jump operator. -/
theorem sectorComponent_sum_smul (energy : ι → ℝ) (P : ι → Matrix d d ℂ)
    (z : a → ℂ) (J : a → Matrix d d ℂ) (ω : ℝ) :
    sectorComponent energy P (∑ k, z k • J k) ω =
      ∑ k, z k • sectorComponent energy P (J k) ω := by
  classical
  simp only [sectorComponent, Finset.smul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  by_cases hp : energy p.1 - energy p.2 = ω
  · simp [hp, Finset.mul_sum, Finset.sum_mul]
  · simp [hp]

private theorem sandwich_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (J : a → Matrix d d ℂ) (X : Matrix d d ℂ) :
    ∑ k, (∑ b, U k b • J b)ᴴ * X * (∑ b, U k b • J b) = ∑ b, (J b)ᴴ * X * J b := by
  classical
  have hU (b c : a) : ∑ k, U k b * (starRingEnd ℂ) (U k c) = if c = b then 1 else 0 := by
    simpa [Matrix.mul_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose, mul_comm] using
      congrFun (congrFun (Matrix.UnitaryGroup.star_mul_self U) c) b
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Finset.sum_mul,
    Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  calc
    _ = ∑ c, (if c = b then (1 : ℂ) else 0) • ((J c)ᴴ * X * J b) := by
      apply Finset.sum_congr rfl
      intro c _
      exact congrArg (fun z : ℂ ↦ z • ((J c)ᴴ * X * J b)) (hU b c)
    _ = _ := by simp [ite_smul]

/-- Lemma E.1. A unitary rotation of the jump labels preserves the full Davies generator. -/
theorem sectorDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (energy : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    sectorDavies energy P (fun k ↦ ∑ b, U k b • J b) β X = sectorDavies energy P J β X := by
  classical
  unfold sectorDavies
  apply Finset.sum_congr rfl
  intro ω _
  apply congrArg (fun M : Matrix d d ℂ ↦ (min 1 (Real.exp (-β * ω)) : ℝ) • M)
  simp only [sectorComponent_sum_smul, Finset.sum_sub_distrib, ← Finset.smul_sum,
    Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
  let T := fun b ↦ sectorComponent energy P (J b) ω
  have h := sandwich_unitary U T (1 : Matrix d d ℂ)
  simp only [mul_one] at h
  have hx := sandwich_unitary U T X
  exact congrArg₂ (· - ·) hx
    (congrArg (fun M : Matrix d d ℂ ↦ (1 / 2 : ℂ) • (M * X + X * M)) h)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesSymmetry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Covariance of the frequency-resolved Davies generator

Appendix B, Proposition B.2, expands the gain term through the unfiltered jump twirl.
This argument keeps all ordered pairs at a given frequency, including resonances.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {ι d a : Type*} [Fintype ι] [Fintype d] [Fintype a]

private abbrev Papers_arxiv_2607_21798_DaviesSymmetry_Mat (d : Type*) := Matrix d d ℂ

private theorem gain_expansion (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    let D := (Finset.univ : Finset (ι × ι)).filter (fun p ↦ E p.1 - E p.2 = ω)
    ∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω =
      ∑ q ∈ D, ∑ p ∈ D, (P p.2)ᴴ * (∑ k, (J k)ᴴ * ((P p.1)ᴴ * X * P q.1) * J k) * P q.2 := by
  classical
  intro D
  have hc (k : a) : sectorComponent E P (J k) ω = ∑ p ∈ D, P p.1 * J k * P p.2 := by
    simp only [D, Finset.sum_filter, sectorComponent]
  simp only [hc, Matrix.conjTranspose_sum, Matrix.conjTranspose_mul, Finset.sum_mul,
    Finset.mul_sum, mul_assoc]
  conv_lhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  rw [Finset.sum_comm]

private theorem gain_covariant (φ : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d ≃⋆ₐ[ℂ] Papers_arxiv_2607_21798_DaviesSymmetry_Mat d)
    (E : ι → ℝ) (P : ι → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (J : a → Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (ω : ℝ) (X : Papers_arxiv_2607_21798_DaviesSymmetry_Mat d) :
    φ (∑ k, (sectorComponent E P (J k) ω)ᴴ * X * sectorComponent E P (J k) ω) =
      ∑ k, (sectorComponent E P (J k) ω)ᴴ * φ X * sectorComponent E P (J k) ω := by
  have hpstar (i : ι) : φ (P i)ᴴ = (P i)ᴴ := by
    simp only [← Matrix.star_eq_conjTranspose, map_star, hP]
  rw [gain_expansion, gain_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro q _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_mul, hP, hpstar, hT]

/-- Proposition B.2 in a common spectral resolution. If conjugation fixes each sector projector
and commutes with the jump twirl, it commutes with every term of the Davies generator. -/
theorem sectorDavies_covariant (φ : Matrix d d ℂ ≃⋆ₐ[ℂ] Matrix d d ℂ)
    (E : ι → ℝ) (P : ι → Matrix d d ℂ) (J : a → Matrix d d ℂ)
    (hP : ∀ i, φ (P i) = P i)
    (hT : ∀ Y : Matrix d d ℂ, φ (∑ k, (J k)ᴴ * Y * J k) = ∑ k, (J k)ᴴ * φ Y * J k)
    (β : ℝ) (X : Matrix d d ℂ) :
    φ (sectorDavies E P J β X) = sectorDavies E P J β (φ X) := by
  classical
  unfold sectorDavies
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  have hgain := gain_covariant φ E P J hP hT ω X
  have hloss := gain_covariant φ E P J hP hT ω 1
  simp only [map_one, mul_one] at hloss
  simp only [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum]
  rw [← algebraMap_smul ℂ (min 1 (Real.exp (-β * ω))), map_smul]
  simp only [map_sub, map_smul, map_add, map_mul, hgain, hloss, algebraMap_smul]

end Papers.arxiv_2607_21798
end
end

/-! variational.SpectralCalculus -/
section
/-
Includes results of the Tau Ceti contributors, Copyright (c) 2026, and PaperLib.
Released under the Apache 2.0 license.
-/
/-! # Spectral projector facts needed by the finite Davies generator

The trace and functional-calculus multiplication formulas are from TauCeti's
`Analysis.Matrix.FunctionalCalculus`. Projector absorption and resolution of
the identity are from PaperLib's `Analysis.Matrix.MatrixPinching.Pinching`.
-/

section
namespace Matrix
variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

theorem IsHermitian.mul_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    A * cfc f A = cfc (fun x ↦ x * f x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

/-- Multiplying the functional calculus by its Hermitian matrix on the right multiplies the
scalar function by the identity. -/
theorem IsHermitian.cfc_mul (hA : A.IsHermitian) (f : ℝ → ℝ) :
    cfc f A * A = cfc (fun x ↦ f x * x) A := by
  rw [_root_.cfc_mul _ _ _ (A.finite_real_spectrum.continuousOn _)
    (A.finite_real_spectrum.continuousOn _), cfc_id' ℝ A hA.isSelfAdjoint]

theorem IsHermitian.trace_cfc (hA : A.IsHermitian) (f : ℝ → ℝ) :
    (cfc f A).trace = ∑ i, (f (hA.eigenvalues i) : 𝕜) := by
  rw [hA.cfc_eq, IsHermitian.cfc, Unitary.conjStarAlgAut_apply, trace_mul_cycle,
    Unitary.coe_star_mul_self, one_mul, trace_diagonal]
  rfl

end Matrix

namespace PaperLib.Matrix
open _root_.Matrix
variable {d 𝕜 : Type*} [RCLike 𝕜] [Fintype d] [DecidableEq d]

/-- Spectral projector $P_A(\mu) = \mathbf{1}_{\{\mu\}}(A)$ of a square matrix $A$ onto its
$\mu$-eigenspace, defined via the real continuous functional calculus. When $A$ is not Hermitian or
$\mu \notin \mathrm{spec}_{\mathbb{R}}(A)$, this evaluates to $0$. -/
noncomputable def eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) : Matrix d d 𝕜 :=
  cfc (Set.indicator {μ} 1) A

/-- Definitional unfolding of `PaperLib.Matrix.eigenspaceProj` via `cfc`. -/
theorem eigenspaceProj_def (A : Matrix d d 𝕜) (μ : ℝ) :
    eigenspaceProj A μ = cfc (Set.indicator {μ} 1) A := by rfl

/-- Spectral projections are Hermitian. -/
theorem isHermitian_eigenspaceProj (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ).IsHermitian :=
  (cfc_predicate (Set.indicator {μ} (1 : ℝ → ℝ)) A : IsSelfAdjoint _).isHermitian

/-- Conjugate-transpose invariance $(P_A(\mu))^* = P_A(\mu)$ of the spectral projector. -/
@[simp, grind =]
theorem eigenspaceProj_conjTranspose (A : Matrix d d 𝕜) (μ : ℝ) :
    (eigenspaceProj A μ)ᴴ = eigenspaceProj A μ :=
  (isHermitian_eigenspaceProj A μ).eq

/-- If $X$ commutes with $A$, then $X$ commutes with every spectral projector $P_A(\mu)$. -/
theorem commute_eigenspaceProj_of_commute {A X : Matrix d d 𝕜} (hX : Commute A X) (μ : ℝ) :
    Commute (eigenspaceProj A μ) X :=
  hX.cfc_real _

/-- Left eigenvalue absorption $A P_A(\mu) = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.mul_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    A * eigenspaceProj A μ = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.mul_cfc, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Right eigenvalue absorption $P_A(\mu) A = \mu P_A(\mu)$ for a Hermitian matrix $A$. -/
theorem IsHermitian.eigenspaceProj_mul {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    eigenspaceProj A μ * A = (μ : 𝕜) • eigenspaceProj A μ := by
  rw [eigenspaceProj_def, hA.cfc_mul, ← RCLike.algebraMap_eq_ofReal, algebraMap_smul,
    ← cfc_smul μ _ A (A.finite_real_spectrum.continuousOn _)]
  refine cfc_congr fun x _ ↦ ?_
  by_cases hx : x = μ <;> simp [hx]

/-- Every Hermitian matrix $A$ commutes with its spectral projectors $P_A(\mu)$. -/
theorem IsHermitian.commute_eigenspaceProj {A : Matrix d d 𝕜} (hA : A.IsHermitian) (μ : ℝ) :
    Commute A (eigenspaceProj A μ) := by
  rw [commute_iff_eq, IsHermitian.mul_eigenspaceProj hA, IsHermitian.eigenspaceProj_mul hA]

/-- Resolution of the identity over any finite superset $s \supseteq \mathrm{spec}_{\mathbb{R}}(A)$
for a Hermitian matrix $A$. -/
theorem IsHermitian.sum_eigenspaceProj_of_subset_spectrum {A : Matrix d d 𝕜}
    (hA : A.IsHermitian) {s : Finset ℝ} (hs : spectrum ℝ A ⊆ ↑s) :
    ∑ μ ∈ s, eigenspaceProj A μ = 1 := by
  simp only [eigenspaceProj_def]
  rw [← cfc_sum (fun μ ↦ Set.indicator {μ} (1 : ℝ → ℝ)) A s
      (fun μ _ ↦ A.finite_real_spectrum.continuousOn _),
    ← cfc_one ℝ A hA.isSelfAdjoint]
  refine cfc_congr fun x hx ↦ ?_
  rw [Finset.sum_apply, Finset.sum_eq_single x]
  · simp
  · intro μ _ hμx
    exact Set.indicator_of_notMem (by simp [hμx.symm]) 1
  · intro hx'
    exact False.elim (hx' (hs hx))

end PaperLib.Matrix
end
end

/-! Papers.arxiv_2607_21798.DaviesGenerator -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The Davies generator of a Hermitian matrix

The finite set of distinct energies and the canonical spectral projections implement
Definition 2.5 without any choice of basis within a degenerate eigenspace.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- The set of distinct energies of a Hamiltonian. -/
noncomputable def energyLevels (H : Matrix d d ℂ) (hH : H.IsHermitian) : Finset ℝ :=
  Finset.univ.image hH.eigenvalues

/-- The energy labels used in the frequency sum are precisely the real spectrum. -/
theorem energyLevels_eq_spectrum (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    (energyLevels H hH : Set ℝ) = spectrum ℝ H := by
  simp [energyLevels, hH.spectrum_real_eq_range_eigenvalues]

/-- The spectral projections in Definition 2.5 resolve the identity. -/
theorem sum_energyLevel_projectors (H : Matrix d d ℂ) (hH : H.IsHermitian) :
    ∑ μ ∈ energyLevels H hH, PaperLib.Matrix.eigenspaceProj H μ = 1 :=
  PaperLib.Matrix.IsHermitian.sum_eigenspaceProj_of_subset_spectrum hH
    (energyLevels_eq_spectrum H hH).ge

/-- The Heisenberg-picture Davies generator with the Metropolis rates specified in Section 2. -/
noncomputable def hamiltonianDavies (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorDavies (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H (μ : ℝ)) J β X

/-- The Davies generator as a complex-linear operator on observables. -/
noncomputable def daviesLinearMap (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun := hamiltonianDavies H hH J β
  map_add' X Y := by
    unfold hamiltonianDavies sectorDavies
    simp only [mul_add, add_mul, smul_add, add_add_add_comm, add_sub_add_comm,
      Finset.sum_add_distrib]
  map_smul' c X := by
    unfold hamiltonianDavies sectorDavies
    simp only [RingHom.id_apply, Matrix.smul_mul, Matrix.mul_smul, ← smul_add, smul_comm _ c,
      ← smul_sub, Finset.smul_sum]

/-- Evaluation of the linear operator reproduces the frequency sum in Definition 2.5. -/
theorem daviesLinearMap_apply (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    daviesLinearMap H hH J β X = hamiltonianDavies H hH J β X := by
  unfold daviesLinearMap
  rfl

/-- The identity observable is fixed under the time evolution generated by Definition 2.5. -/
theorem hamiltonianDavies_one (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (β : ℝ) : hamiltonianDavies H hH J β 1 = 0 := by
  have h (B : Matrix d d ℂ) :
      Bᴴ * 1 * B - (1 / 2 : ℂ) • (Bᴴ * B * 1 + 1 * (Bᴴ * B)) = 0 := by
    rw [mul_one, mul_one, one_mul, ← two_smul ℂ, smul_smul]
    norm_num
  simp only [hamiltonianDavies, sectorDavies, h, Finset.sum_const_zero, smul_zero]

/-- At a zero Hamiltonian all jumps have the single frequency zero. -/
theorem hamiltonianDavies_zero_hamiltonian [Nonempty d] (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies 0 Matrix.isHermitian_zero J β X =
      ∑ k, ((J k)ᴴ * X * J k - (1 / 2 : ℂ) • ((J k)ᴴ * J k * X + X * ((J k)ᴴ * J k))) := by
  classical
  have hE : energyLevels (0 : Matrix d d ℂ) Matrix.isHermitian_zero = {0} := by
    rw [energyLevels, (Matrix.isHermitian_zero (n := d) (α := ℂ)).eigenvalues_eq_zero_iff.mpr rfl]
    exact Finset.image_const Finset.univ_nonempty 0
  have hP : PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) 0 = 1 := by
    simpa [hE] using sum_energyLevel_projectors (0 : Matrix d d ℂ) Matrix.isHermitian_zero
  unfold hamiltonianDavies sectorDavies
  rw [hE]
  have hz (x : ({0} : Finset ℝ)) : (x : ℝ) = 0 := Finset.mem_singleton.mp x.property
  let _ : Unique ({0} : Finset ℝ) :=
    { default := ⟨0, Finset.mem_singleton_self 0⟩, uniq := fun x ↦ Subtype.ext (hz x) }
  have hf : sectorFrequencies (fun x : ({0} : Finset ℝ) ↦ (x : ℝ)) = {0} := by
    simp only [sectorFrequencies, hz, sub_self, Finset.image_const Finset.univ_nonempty]
  have hc (B : Matrix d d ℂ) : sectorComponent (fun x : ({0} : Finset ℝ) ↦ (x : ℝ))
      (fun x ↦ PaperLib.Matrix.eigenspaceProj (0 : Matrix d d ℂ) x.val) B 0 = B := by
    simp [sectorComponent, hz, hP]
  rw [hf, Finset.sum_singleton]
  simp only [hc, mul_zero, Real.exp_zero, min_self, one_smul]

/-- Lemma E.1 for the actual spectral resolution of an arbitrary Hermitian Hamiltonian. -/
theorem hamiltonianDavies_unitary [DecidableEq a] (U : Matrix.unitaryGroup a ℂ)
    (H : Matrix d d ℂ) (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ)
    (X : Matrix d d ℂ) :
    hamiltonianDavies H hH (fun k ↦ ∑ b, U k b • J b) β X = hamiltonianDavies H hH J β X :=
  sectorDavies_unitary U _ _ _ _ _

/-- Proposition B.2. Each unitary symmetry of the Hamiltonian and the jump twirl intertwines
its Davies map. Applying the statement to each representative gives the group version. -/
theorem hamiltonianDavies_covariant (U : Matrix.unitaryGroup d ℂ) (H : Matrix d d ℂ)
    (hH : H.IsHermitian) (J : a → Matrix d d ℂ) (β : ℝ) (hU : Commute H U.val)
    (hT : ∀ Y : Matrix d d ℂ,
      U.val * (∑ k, (J k)ᴴ * Y * J k) * U.valᴴ = ∑ k, (J k)ᴴ * (U.val * Y * U.valᴴ) * J k)
    (X : Matrix d d ℂ) :
    U.val * hamiltonianDavies H hH J β X * U.valᴴ =
      hamiltonianDavies H hH J β (U.val * X * U.valᴴ) := by
  unfold hamiltonianDavies
  apply sectorDavies_covariant (Unitary.conjStarAlgAut ℂ _ U) _ _ _ _ hT
  intro μ
  change U.val * PaperLib.Matrix.eigenspaceProj H (μ : ℝ) * U.valᴴ = _
  rw [← (PaperLib.Matrix.commute_eigenspaceProj_of_commute hU (μ : ℝ)).eq, mul_assoc]
  have hu : U.val * U.valᴴ = 1 := U.property.2
  rw [hu, mul_one]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.ThermalBohr -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Gibbs weights and Bohr components

The positive exponential of the Hamiltonian weights the KMS pairing. Frequency filtering
preserves the modular commutation law even if several pairs of energies have the same gap.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι]

/-- The unnormalized positive Gibbs weight obtained by real functional calculus. -/
noncomputable def thermalWeight (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  cfc (fun x : ℝ ↦ Real.exp (-β * x)) H

/-- The trace partition function, counting energy multiplicities. -/
noncomputable def thermalPartition (H : Matrix d d ℂ) (β : ℝ) : ℝ :=
  (thermalWeight H β).trace.re

/-- The normalized Gibbs density at inverse temperature β. -/
noncomputable def thermalDensity (H : Matrix d d ℂ) (β : ℝ) : Matrix d d ℂ :=
  (thermalPartition H β)⁻¹ • thermalWeight H β

/-- The KMS pairing with the Gibbs state. The two half weights together supply one
partition function in the denominator. -/
noncomputable def gibbsKMS (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) : ℂ :=
  (thermalWeight H (β / 2) * Xᴴ * thermalWeight H (β / 2) * Y).trace / thermalPartition H β

/-- A positive-size Hilbert space has strictly positive partition function. -/
theorem thermalPartition_pos [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    0 < thermalPartition H β := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change 0 < (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re
  rw [← Complex.ofReal_sum, Complex.ofReal_re]
  exact Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) Finset.univ_nonempty

/-- Hermiticity of the Gibbs weight. -/
theorem thermalWeight_isHermitian (H : Matrix d d ℂ) (β : ℝ) :
    (thermalWeight H β).IsHermitian :=
  (cfc_predicate (fun x : ℝ ↦ Real.exp (-β * x)) H : IsSelfAdjoint _)

/-- Thermal weights add their inverse temperatures under multiplication. -/
theorem thermalWeight_mul (H : Matrix d d ℂ) (β γ : ℝ) :
    thermalWeight H β * thermalWeight H γ = thermalWeight H (β + γ) := by
  unfold thermalWeight
  rw [← cfc_mul _ _ H (H.finite_real_spectrum.continuousOn _)
    (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  dsimp only
  rw [← Real.exp_add]
  congr 1
  ring

private theorem thermalWeight_mul_projector (H : Matrix d d ℂ) (β μ : ℝ) :
    thermalWeight H β * PaperLib.Matrix.eigenspaceProj H μ =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  rw [thermalWeight, PaperLib.Matrix.eigenspaceProj_def, ← cfc_mul _ _ H
    (H.finite_real_spectrum.continuousOn _) (H.finite_real_spectrum.continuousOn _),
    ← cfc_const_mul _ _ H (H.finite_real_spectrum.continuousOn _)]
  apply cfc_congr
  intro x _
  by_cases hx : x = μ <;> simp [hx]

private theorem projector_mul_thermalWeight (H : Matrix d d ℂ) (β μ : ℝ) :
    PaperLib.Matrix.eigenspaceProj H μ * thermalWeight H β =
      Real.exp (-β * μ) • PaperLib.Matrix.eigenspaceProj H μ := by
  have h := congrArg Matrix.conjTranspose (thermalWeight_mul_projector H β μ)
  simpa only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H β).eq,
    PaperLib.Matrix.eigenspaceProj_conjTranspose, Matrix.conjTranspose_smul,
    star_trivial] using h

/-- In a Bohr component the left and right energy differ by exactly ω. -/
theorem thermalWeight_mul_component (H : Matrix d d ℂ) (hH : H.IsHermitian) (β ω : ℝ)
    (J : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    thermalWeight H β * sectorComponent E P J ω =
      Real.exp (-β * ω) • (sectorComponent E P J ω * thermalWeight H β) := by
  intro E P
  unfold sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · change (p.1 : ℝ) - (p.2 : ℝ) = ω at h
    simp only [P, ← mul_assoc, thermalWeight_mul_projector, Matrix.smul_mul]
    rw [mul_assoc _ _ (thermalWeight H β), projector_mul_thermalWeight, Matrix.mul_smul, smul_smul]
    rw [← Real.exp_add, ← h]
    congr 2
    ring
  · simp

/-- Negation preserves the finite set of Bohr frequencies. -/
theorem neg_mem_sectorFrequencies (E : ι → ℝ) (ω : ℝ) :
    -ω ∈ sectorFrequencies E ↔ ω ∈ sectorFrequencies E := by
  classical
  simp only [sectorFrequencies, Finset.mem_image, Finset.mem_univ, true_and]
  constructor <;> rintro ⟨⟨x, y⟩, h⟩ <;> refine ⟨(y, x), ?_⟩ <;> dsimp at * <;> linarith

omit [DecidableEq d] in
/-- Taking an adjoint reverses the energy difference in a filtered jump. -/
theorem sectorComponent_adjoint (E : ι → ℝ) (P : ι → Matrix d d ℂ)
    (hP : ∀ u, (P u).IsHermitian) (J : Matrix d d ℂ) (ω : ℝ) :
    (sectorComponent E P J ω)ᴴ = sectorComponent E P Jᴴ (-ω) := by
  classical
  unfold sectorComponent
  rw [Matrix.conjTranspose_sum]
  refine Fintype.sum_equiv (Equiv.prodComm ι ι) _ _ ?_
  rintro ⟨x, y⟩
  dsimp only [Equiv.prodComm_apply, Prod.swap_prod_mk]
  by_cases h : E x - E y = ω
  · have h' : E y - E x = -ω := by linarith
    simp only [h, h', ite_true, Matrix.conjTranspose_mul, (hP _).eq, mul_assoc]
  · have h' : E y - E x ≠ -ω := by intro he; apply h; linarith
    simp [h, h']

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.BohrOrthogonality -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Orthogonal frequency decomposition

Frequency components add back to the original observable and are mutually orthogonal in
the thermal KMS pairing. These facts refer to the whole component at each distinct frequency.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Frequency projection for an arbitrary observable, using the full Hamiltonian eigenspaces. -/
noncomputable def bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (ω : ℝ)
    (X : Matrix d d ℂ) : Matrix d d ℂ :=
  sectorComponent (fun μ : energyLevels H hH ↦ (μ : ℝ))
    (fun μ ↦ PaperLib.Matrix.eigenspaceProj H μ.val) X ω

/-- All distinct differences between energy levels of a Hermitian Hamiltonian. -/
noncomputable abbrev bohrFrequencies (H : Matrix d d ℂ) (hH : H.IsHermitian) :=
  sectorFrequencies (fun μ : energyLevels H hH ↦ (μ : ℝ))

/-- The sum of all Bohr components is the original operator. -/
theorem sum_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian) (X : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, bohrComponent H hH ω X = X := by
  classical
  let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
  let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
  have hmem (p : energyLevels H hH × energyLevels H hH) :
      E p.1 - E p.2 ∈ sectorFrequencies E :=
    Finset.mem_image.mpr ⟨p, Finset.mem_univ _, rfl⟩
  have hsum : ∑ μ, P μ = 1 := by
    rw [Finset.sum_coe_sort]
    exact sum_energyLevel_projectors H hH
  change ∑ ω ∈ sectorFrequencies E, ∑ p : energyLevels H hH × energyLevels H hH,
    (if E p.1 - E p.2 = ω then P p.1 * X * P p.2 else 0) = X
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, hmem, ite_true, Fintype.sum_prod_type,
    ← Finset.mul_sum, ← Finset.sum_mul, hsum, one_mul, mul_one]

/-- Filtering an observable at frequency ω produces an eigenoperator of the commutator
with H, with eigenvalue ω. -/
theorem hamiltonian_commutator_bohrComponent (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (ω : ℝ) (X : Matrix d d ℂ) :
    H * bohrComponent H hH ω X - bohrComponent H hH ω X * H = ω • bohrComponent H hH ω X := by
  unfold bohrComponent sectorComponent
  rw [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs with h
  · rw [← mul_assoc, ← mul_assoc, PaperLib.Matrix.IsHermitian.mul_eigenspaceProj hH,
      mul_assoc _ _ H, PaperLib.Matrix.IsHermitian.eigenspaceProj_mul hH]
    simp only [Matrix.smul_mul, Matrix.mul_smul, ← sub_smul]
    exact congrArg (· • _) (by exact_mod_cast h : ((p.1 : ℝ) : ℂ) - ((p.2 : ℝ) : ℂ) = (ω : ℂ))
  · simp

private theorem kms_commutator_symm (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    gibbsKMS H β (H * X - X * H) Y = gibbsKMS H β X (H * Y - Y * H) := by
  let R := thermalWeight H (β / 2)
  have hc : Commute R H := by
    unfold R thermalWeight
    exact (Commute.refl H).cfc_real _
  unfold gibbsKMS
  congr 1
  change (R * (H * X - X * H)ᴴ * R * Y).trace = (R * Xᴴ * R * (H * Y - Y * H)).trace
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hH.eq, mul_sub, sub_mul,
    Matrix.trace_sub, mul_assoc]
  congr 1
  · rw [← mul_assoc H R, ← hc.eq, mul_assoc]
  · calc
      _ = (H * (R * (Xᴴ * (R * Y)))).trace := by
        rw [← mul_assoc R H, hc.eq, mul_assoc]
      _ = _ := by rw [Matrix.trace_mul_comm H]; simp only [mul_assoc]

/-- Eigenspaces of the Hamiltonian commutator at distinct frequencies are KMS orthogonal. -/
theorem gibbsKMS_orthogonal_of_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ)
    (hX : H * X - X * H = ω • X) (hY : H * Y - Y * H = ν • Y) :
    gibbsKMS H β X Y = 0 := by
  have h := kms_commutator_symm H hH β X Y
  rw [hX, hY] at h
  let g := gibbsKMS H β X Y
  have hh : (ω : ℂ) * g = (ν : ℂ) * g := by
    simpa only [g, gibbsKMS, Matrix.conjTranspose_smul, star_trivial, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_div_assoc] using h
  exact (mul_eq_zero.mp (show ((ω : ℂ) - ν) * g = 0 by rw [sub_mul, hh, sub_self])).resolve_left
    (sub_ne_zero.mpr (Complex.ofReal_injective.ne hne))

/-- Different Bohr frequencies are perpendicular in the physical KMS inner product. -/
theorem gibbsKMS_bohrComponent_orthogonal (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    {ω ν : ℝ} (hne : ω ≠ ν) (X Y : Matrix d d ℂ) :
    gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ν Y) = 0 :=
  gibbsKMS_orthogonal_of_commutator H hH β hne _ _
    (hamiltonian_commutator_bohrComponent ..) (hamiltonian_commutator_bohrComponent ..)

/-- The weighted sum of square norms with unit weights is the original KMS square norm. -/
theorem gibbsKMS_bohrComponent_sum (H : Matrix d d ℂ) (hH : H.IsHermitian) (β : ℝ)
    (X Y : Matrix d d ℂ) :
    ∑ ω ∈ bohrFrequencies H hH, gibbsKMS H β (bohrComponent H hH ω X) (bohrComponent H hH ω Y) =
      gibbsKMS H β X Y := by
  classical
  conv_rhs => rw [← sum_bohrComponent H hH X, ← sum_bohrComponent H hH Y]
  simp only [gibbsKMS, Matrix.conjTranspose_sum, Finset.mul_sum, Finset.sum_mul,
    Matrix.trace_sum, Finset.sum_div]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω hω
  symm
  apply Finset.sum_eq_single ω
  · intro ν _ hne
    exact gibbsKMS_bohrComponent_orthogonal H hH β hne.symm X Y
  · exact fun h ↦ (h hω).elim

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesDivergence -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The adjoint-pairing condition in Lemma 2.6

Left and right multiplication have different KMS adjoints on a frequency component.
Relabeling the second contribution pairs the jump with its adjoint at the opposite
frequency. This is the step that requires symmetry of the jump data.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d : Type*} [Fintype d]

private abbrev Papers_arxiv_2607_21798_DaviesDivergence_Mat (d : Type*) := Matrix d d ℂ

private def sandwichTrace (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (R * Xᴴ * R * Y).trace

private theorem sandwichTrace_sub_left (R X Y Z : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R (X - Y) Z = sandwichTrace R X Z - sandwichTrace R Y Z := by
  simp only [sandwichTrace, Matrix.conjTranspose_sub, mul_sub, sub_mul, Matrix.trace_sub]

private theorem sandwichTrace_left (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (r : ℝ)
    (h : Bᴴ * R = r • (R * Bᴴ)) :
    sandwichTrace R (B * X) Y = (r : ℂ) * sandwichTrace R X (Bᴴ * Y) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul]
  simp only [mul_assoc]
  rw [← mul_assoc Bᴴ R Y, h, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.trace_smul, Complex.real_smul, mul_assoc]

private theorem sandwichTrace_right (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (t : ℝ)
    (h : R * Bᴴ = t • (Bᴴ * R)) :
    sandwichTrace R (X * B) Y = (t : ℂ) * sandwichTrace R X (Y * Bᴴ) := by
  unfold sandwichTrace
  rw [Matrix.conjTranspose_mul, ← mul_assoc R Bᴴ, h]
  simp only [Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul, mul_assoc]
  rw [Matrix.trace_mul_comm Bᴴ]
  simp only [mul_assoc]

private noncomputable def rate (β ω : ℝ) : ℝ := min 1 (Real.exp (-β * ω))
private noncomputable def evenRate (β ω : ℝ) : ℝ := Real.exp (-β * |ω| / 2)

private theorem rate_factor {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (-β * ω / 2) = rate β ω := by
  unfold evenRate rate
  rcases le_total 0 ω with hω | hω
  · rw [abs_of_nonneg hω, ← Real.exp_add,
      min_eq_right (Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) hω))]
    congr 1
    ring
  · rw [abs_of_nonpos hω, ← Real.exp_add,
      min_eq_left (Real.one_le_exp_iff.mpr
        (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.mpr hβ) hω))]
    convert Real.exp_zero using 2; ring

private theorem rate_factor_reverse {β : ℝ} (hβ : 0 ≤ β) (ω : ℝ) :
    evenRate β ω * Real.exp (β * ω / 2) = rate β (-ω) := by
  simpa [evenRate] using rate_factor hβ (-ω)

private def forwardTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := Bᴴ * (B * Y - Y * B)
private def reverseTerm (B Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) := (Y * B - B * Y) * Bᴴ

private theorem trace_adjoint_pair (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β ω : ℝ} (hβ : 0 ≤ β)
    (hl : Bᴴ * R = Real.exp (-β * ω / 2) • (R * Bᴴ))
    (hr : R * Bᴴ = Real.exp (β * ω / 2) • (Bᴴ * R)) :
    (evenRate β ω : ℂ) * sandwichTrace R (B * X - X * B) (B * Y - Y * B) =
      (rate β ω : ℂ) * sandwichTrace R X (forwardTerm B Y) +
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm B Y) := by
  rw [sandwichTrace_sub_left, sandwichTrace_left _ _ _ _ _ hl,
    sandwichTrace_right _ _ _ _ _ hr, mul_sub, ← mul_assoc, ← mul_assoc,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, rate_factor hβ, rate_factor_reverse hβ]
  unfold forwardTerm reverseTerm sandwichTrace
  rw [show Y * B - B * Y = -(B * Y - Y * B) by abel, neg_mul, mul_neg, Matrix.trace_neg, mul_neg]
  rfl

private theorem trace_forward_add_reverse (R B X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) :
    sandwichTrace R X (forwardTerm B Y) + sandwichTrace R X (reverseTerm Bᴴ Y) =
      -2 * sandwichTrace R X
        (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
  have h : forwardTerm B Y + reverseTerm Bᴴ Y =
      (-2 : ℂ) • (Bᴴ * Y * B - (1 / 2 : ℂ) • (Bᴴ * B * Y + Y * (Bᴴ * B))) := by
    simp only [forwardTerm, reverseTerm, Matrix.conjTranspose_conjTranspose, mul_sub, sub_mul,
      mul_assoc, smul_sub, smul_smul]
    module
  unfold sandwichTrace
  rw [← Matrix.trace_add, ← mul_add, h, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

variable {ι a : Type*} [Fintype ι] [Fintype a]

private theorem sum_reversed_terms (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (β : ℝ) :
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β (-ω) : ℂ) * sandwichTrace R X (reverseTerm (B ω k) Y) =
    ∑ ω ∈ sectorFrequencies E, ∑ k,
      (rate β ω : ℂ) * sandwichTrace R X (reverseTerm (B ω k)ᴴ Y) := by
  apply Finset.sum_equiv (Equiv.neg ℝ) (fun ω ↦ (neg_mem_sectorFrequencies E ω).symm)
  intro ω _
  apply Fintype.sum_equiv q
  intro k
  simp only [Equiv.neg_apply, hq, Matrix.conjTranspose_conjTranspose]

private theorem weighted_commutator_sum (E : ι → ℝ) (B : ℝ → a → Papers_arxiv_2607_21798_DaviesDivergence_Mat d) (q : a ≃ a)
    (hq : ∀ ω k, B (-ω) (q k) = (B ω k)ᴴ) (R X Y : Papers_arxiv_2607_21798_DaviesDivergence_Mat d) {β : ℝ} (hβ : 0 ≤ β)
    (hl : ∀ ω k, (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ))
    (hr : ∀ ω k, R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R)) :
    ∑ ω ∈ sectorFrequencies E, ∑ k, (evenRate β ω : ℂ) *
      sandwichTrace R (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) =
      -2 * sandwichTrace R X (∑ ω ∈ sectorFrequencies E, rate β ω •
        ∑ k, ((B ω k)ᴴ * Y * B ω k -
          (1 / 2 : ℂ) • ((B ω k)ᴴ * B ω k * Y + Y * ((B ω k)ᴴ * B ω k)))) := by
  simp_rw [trace_adjoint_pair R _ X Y hβ (hl _ _) (hr _ _)]
  simp only [Finset.sum_add_distrib]
  rw [sum_reversed_terms E B q hq R X Y β, ← Finset.sum_add_distrib]
  simp only [← Finset.sum_add_distrib, ← mul_add, trace_forward_add_reverse]
  simp only [sandwichTrace, Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul]
  apply Finset.sum_congr rfl
  intro ω _
  apply Finset.sum_congr rfl
  intro k _
  ring

variable [DecidableEq d]

/-- Lemma 2.6 with adjoint pairing of the jump labels. The bilinear identity specializes
to the Dirichlet form by taking the same observable twice. -/
theorem gibbsKMS_davies_divergence (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    let E := fun μ : energyLevels H hH ↦ (μ : ℝ)
    let P := fun μ : energyLevels H hH ↦ PaperLib.Matrix.eigenspaceProj H μ.val
    let B := fun ω k ↦ sectorComponent E P (J k) ω
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
        (Real.exp (-β * |ω| / 2) : ℂ) *
          gibbsKMS H β (B ω k * X - X * B ω k) (B ω k * Y - Y * B ω k) := by
  intro E P B
  let R := thermalWeight H (β / 2)
  have hq (ω : ℝ) (k : a) : B (-ω) (q k) = (B ω k)ᴴ := by
    change sectorComponent E P (J (q k)) (-ω) = _
    rw [hJ]
    exact (sectorComponent_adjoint E P
      (fun μ ↦ PaperLib.Matrix.isHermitian_eigenspaceProj H μ.val) (J k) ω).symm
  have hl (ω : ℝ) (k : a) :
      (B ω k)ᴴ * R = Real.exp (-β * ω / 2) • (R * (B ω k)ᴴ) := by
    have he := congrArg Matrix.conjTranspose (thermalWeight_mul_component H hH (β / 2) ω (J k))
    rw [show -(β / 2) * ω = -β * ω / 2 by ring] at he
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial,
      (thermalWeight_isHermitian H _).eq] using he
  have hr (ω : ℝ) (k : a) :
      R * (B ω k)ᴴ = Real.exp (β * ω / 2) • ((B ω k)ᴴ * R) := by
    rw [hl, smul_smul, ← Real.exp_add]
    rw [show β * ω / 2 + -β * ω / 2 = 0 by ring, Real.exp_zero, one_smul]
  have h := weighted_commutator_sum E B q hq R X Y hβ hl hr
  change (∑ ω ∈ sectorFrequencies E, ∑ k, _ * _) =
    -2 * sandwichTrace R X (hamiltonianDavies H hH J β Y) at h
  unfold gibbsKMS
  change _ / _ = (1 / 2 : ℂ) * ∑ ω ∈ sectorFrequencies E, ∑ k,
    (evenRate β ω : ℂ) * (sandwichTrace R _ _ / _)
  simp_rw [mul_div_assoc', ← Finset.sum_div]
  rw [h, mul_neg, Matrix.trace_neg]
  unfold sandwichTrace
  ring

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.GibbsGeometry -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The geometry of the physical KMS inner product

The half-density trace formula, faithfulness and invariance under Hamiltonian symmetries
are used throughout the paper. All matrix exponentials here are finite-dimensional.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix MatrixOrder ComplexOrder

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The real functional calculus gives a positive Gibbs weight at every inverse temperature. -/
theorem thermalWeight_nonneg (H : Matrix d d ℂ) (β : ℝ) : 0 ≤ thermalWeight H β :=
  cfc_nonneg fun _ _ ↦ Real.exp_nonneg _

/-- The Hermitian Gibbs weight has a real trace equal to the partition function. -/
theorem trace_thermalWeight {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalWeight H β).trace = (thermalPartition H β : ℂ) := by
  rw [thermalPartition, thermalWeight, hH.trace_cfc]
  change (∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)) =
    (((∑ i, ((Real.exp (-β * hH.eigenvalues i) : ℝ) : ℂ)).re : ℝ) : ℂ)
  rw [← Complex.ofReal_sum, Complex.ofReal_re]

/-- Normalization of the Gibbs state on a nonempty Hilbert space. -/
theorem trace_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    (thermalDensity H β).trace = 1 := by
  rw [thermalDensity, Matrix.trace_smul, Complex.real_smul, trace_thermalWeight hH,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (thermalPartition_pos hH β).ne', Complex.ofReal_one]

/-- The positive square root of the Gibbs density includes the square root of the partition
function in the denominator. -/
theorem sqrt_thermalDensity [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    CFC.sqrt (thermalDensity H β) =
      (Real.sqrt (thermalPartition H β))⁻¹ • thermalWeight H (β / 2) := by
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, thermalWeight_mul, add_halves,
      ← mul_inv, Real.mul_self_sqrt (thermalPartition_pos hH β).le]
    rfl
  · exact smul_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)) (thermalWeight_nonneg _ _)

/-- The KMS pairing is exactly the original trace formula with two positive square roots. -/
theorem gibbsKMS_eq_trace_sqrt [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X Y =
      (CFC.sqrt (thermalDensity H β) * Xᴴ * CFC.sqrt (thermalDensity H β) * Y).trace := by
  simp only [sqrt_thermalDensity hH, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (thermalPartition_pos hH β).le]
  simp only [gibbsKMS, Complex.ofReal_inv, div_eq_inv_mul]

/-- The KMS matrix weight is invertible for every finite inverse temperature. -/
theorem thermalWeight_mul_neg {H : Matrix d d ℂ} (hH : H.IsHermitian) (β : ℝ) :
    thermalWeight H β * thermalWeight H (-β) = 1 := by
  rw [thermalWeight_mul, add_neg_cancel, thermalWeight]
  simpa only [neg_zero, zero_mul, Real.exp_zero] using cfc_const_one ℝ H hH.isSelfAdjoint

/-- The square norm for the KMS form is the squared Hilbert–Schmidt norm after
sandwiching by quarter weights, divided by the partition function. -/
theorem gibbsKMS_self_eq_hilbertSchmidt (H : Matrix d d ℂ) (β : ℝ) (X : Matrix d d ℂ) :
    let Q := thermalWeight H (β / 4)
    gibbsKMS H β X X = ((Q * X * Q)ᴴ * (Q * X * Q)).trace / thermalPartition H β := by
  intro Q
  have hQQ : Q * Q = thermalWeight H (β / 2) := by
    rw [thermalWeight_mul, show β / 4 + β / 4 = β / 2 by ring]
  have hQ : Qᴴ = Q := (thermalWeight_isHermitian H _).eq
  rw [gibbsKMS, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hQ, ← hQQ]
  congr 1
  simp only [mul_assoc]
  rw [Matrix.trace_mul_comm Q]
  simp only [mul_assoc]

/-- Nonnegativity of the square KMS norm. -/
theorem gibbsKMS_self_nonneg [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : 0 ≤ (gibbsKMS H β X X).re := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, Complex.div_ofReal_re]
  apply div_nonneg _ (thermalPartition_pos hH β).le
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- Faithfulness of the KMS inner product at finite temperature. -/
theorem gibbsKMS_self_eq_zero_iff [Nonempty d] {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : gibbsKMS H β X X = 0 ↔ X = 0 := by
  rw [gibbsKMS_self_eq_hilbertSchmidt, div_eq_zero_iff, or_iff_left
    (Complex.ofReal_ne_zero.mpr (thermalPartition_pos hH β).ne'),
    Matrix.trace_conjTranspose_mul_self_eq_zero_iff]
  constructor
  · intro h
    let Q := thermalWeight H (β / 4)
    let V := thermalWeight H (-(β / 4))
    have h₁ : Q * V = 1 := thermalWeight_mul_neg hH _
    have h₂ : V * Q = 1 := by simpa only [neg_neg] using thermalWeight_mul_neg hH (-(β / 4))
    have hh := congrArg (fun A : Matrix d d ℂ ↦ V * A * V) h
    change V * (Q * X * Q) * V = V * 0 * V at hh
    simpa only [← mul_assoc, h₂, one_mul, mul_zero, zero_mul, mul_assoc X Q V, h₁,
      mul_one] using hh
  · rintro rfl
    simp

/-- Observation A.5. A unitary commuting with the density preserves its KMS pairing. -/
theorem kmsTrace_unitary_of_commute (ρ : Matrix d d ℂ) (U : Matrix.unitaryGroup d ℂ)
    (h : Commute ρ U.val) (X Y : Matrix d d ℂ) :
    let R := CFC.sqrt ρ
    (R * (U.val * X * U.valᴴ)ᴴ * R * (U.val * Y * U.valᴴ)).trace =
      (R * Xᴴ * R * Y).trace := by
  intro R
  have hR : Commute R U.val := by
    unfold R CFC.sqrt
    exact h.cfcₙ_nnreal _
  have hU : U.valᴴ * U.val = 1 := U.property.1
  have hconj : U.valᴴ * (R * U.val) = R := by rw [hR.eq, ← mul_assoc, hU, one_mul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mul_assoc]
  rw [← mul_assoc R U.val, hR.eq, mul_assoc, Matrix.trace_mul_comm U.val]
  have hh (A : Matrix d d ℂ) : U.valᴴ * (R * (U.val * A)) = R * A := by
    rw [← mul_assoc R U.val, ← mul_assoc, hconj]
  simp only [mul_assoc, hU, mul_one, hh]

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesEnergy -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Energy estimates for a thermal Davies map

Adjoint pairing proves detailed balance and nonnegativity of the Dirichlet form.
For an observable conserved by the Hamiltonian, dropping the bounded Metropolis factor
and using orthogonality removes the frequency sum.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix ComplexConjugate

variable {d a : Type*} [Fintype d] [DecidableEq d] [Fintype a]

/-- Swapping the two arguments of the Gibbs KMS inner product conjugates its value. -/
theorem gibbsKMS_conj (H : Matrix d d ℂ) (β : ℝ) (X Y : Matrix d d ℂ) :
    conj (gibbsKMS H β X Y) = gibbsKMS H β Y X := by
  simp only [gibbsKMS, map_div₀, Complex.conj_ofReal]
  congr 1
  change star _ = _
  rw [← Matrix.trace_conjTranspose]
  simp only [Matrix.conjTranspose_mul, (thermalWeight_isHermitian H _).eq,
    Matrix.conjTranspose_conjTranspose, mul_assoc]
  let R := thermalWeight H (β / 2)
  change (Yᴴ * (R * (X * R))).trace = (R * (Yᴴ * (R * X))).trace
  rw [← mul_assoc R X R, Matrix.trace_mul_cycle']

/-- The real Dirichlet energy is a sum of nonnegative, frequency-resolved KMS norms. -/
theorem daviesEnergy_eq (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re =
      (1 / 2 : ℝ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k,
        let B := bohrComponent H hH ω (J k)
        Real.exp (-β * |ω| / 2) * (gibbsKMS H β (B * X - X * B) (B * X - X * B)).re := by
  have h := congrArg Complex.re (gibbsKMS_davies_divergence H hH J q hJ hβ X X)
  change _ = ((1 / 2 : ℂ) * ∑ ω ∈ bohrFrequencies H hH, ∑ k, _).re at h
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num] at h
  simpa only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, bohrComponent] using h

/-- Nonnegativity of the Dirichlet energy for an adjoint-paired family. -/
theorem daviesEnergy_nonneg [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ) :
    0 ≤ (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ]
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _))

/-- Corrected Lemma 2.6 implies KMS detailed balance for the same finite jump family. -/
theorem daviesKMS_symmetric (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X Y : Matrix d d ℂ) :
    gibbsKMS H β X (-hamiltonianDavies H hH J β Y) =
      gibbsKMS H β (-hamiltonianDavies H hH J β X) Y := by
  rw [← gibbsKMS_conj H β Y, gibbsKMS_davies_divergence H hH J q hJ hβ,
    gibbsKMS_davies_divergence H hH J q hJ hβ]
  simp only [map_mul, map_div₀, map_one, map_ofNat, map_sum, Complex.conj_ofReal, gibbsKMS_conj]

/-- If an observable commutes with the Hamiltonian, its commutator commutes with filtering. -/
theorem bohrComponent_commutator (H : Matrix d d ℂ) (hH : H.IsHermitian) {X : Matrix d d ℂ}
    (hX : Commute H X) (J : Matrix d d ℂ) (ω : ℝ) :
    bohrComponent H hH ω J * X - X * bohrComponent H hH ω J =
      bohrComponent H hH ω (J * X - X * J) := by
  have hc := PaperLib.Matrix.commute_eigenspaceProj_of_commute hX
  unfold bohrComponent sectorComponent
  rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro p _
  split_ifs
  · simp only [mul_sub, sub_mul, mul_assoc]
    rw [(hc (p.2 : ℝ)).eq, ← mul_assoc X, ← (hc (p.1 : ℝ)).eq, mul_assoc]
  · simp

/-- An upper bound for the Dirichlet energy of a conserved observable. This removes the
frequency sum without assuming any absence of resonances. -/
theorem daviesEnergy_le_of_commute [Nonempty d] (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) {X : Matrix d d ℂ} (hX : Commute H X) :
    (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re ≤
      (1 / 2 : ℝ) * ∑ k, (gibbsKMS H β (J k * X - X * J k) (J k * X - X * J k)).re := by
  rw [daviesEnergy_eq H hH J q hJ hβ, Finset.sum_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply Finset.sum_le_sum
  intro k _
  let A := J k * X - X * J k
  have hp := congrArg Complex.re (gibbsKMS_bohrComponent_sum H hH β A A)
  rw [Complex.re_sum] at hp
  refine le_trans (Finset.sum_le_sum fun ω _ ↦ ?_) hp.le
  dsimp only
  rw [bohrComponent_commutator H hH hX]
  apply mul_le_of_le_one_left (gibbsKMS_self_nonneg hH _ _)
  apply Real.exp_le_one_iff.mpr
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ) (abs_nonneg _)) (by norm_num)

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.DaviesKernel -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# Fixed observables and local jumps

Every filtered contribution to zero Dirichlet energy vanishes separately. Summing
the filters then recovers commutation with the original jumps.
-/

section

namespace Papers.arxiv_2607_21798

open scoped Matrix

variable {d a : Type*} [Fintype d] [DecidableEq d] [Nonempty d] [Fintype a]

/-- A zero squared KMS norm forces the original matrix to vanish. -/
theorem gibbsKMS_self_re_eq_zero_iff {H : Matrix d d ℂ} (hH : H.IsHermitian)
    (β : ℝ) (X : Matrix d d ℂ) : (gibbsKMS H β X X).re = 0 ↔ X = 0 := by
  rw [← gibbsKMS_self_eq_zero_iff hH β X, ← Complex.ofReal_eq_zero,
    Complex.conj_eq_iff_re.mp (gibbsKMS_conj H β X X)]

/-- In an adjoint-paired Davies dynamics, zero energy forces commutation with every
frequency component, including degenerate and zero frequencies. -/
theorem commute_bohrComponent_of_zero_energy (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0)
    {ω : ℝ} (hω : ω ∈ bohrFrequencies H hH) (k : a) : Commute (bohrComponent H hH ω (J k)) X := by
  let C (ν : ℝ) (u : a) := bohrComponent H hH ν (J u) * X - X * bohrComponent H hH ν (J u)
  let w (ν : ℝ) (u : a) := Real.exp (-β * |ν| / 2) * (gibbsKMS H β (C ν u) (C ν u)).re
  have hw (ν : ℝ) (u : a) : 0 ≤ w ν u :=
    mul_nonneg (Real.exp_nonneg _) (gibbsKMS_self_nonneg hH _ _)
  rw [daviesEnergy_eq H hH J q hJ hβ] at hX
  change 1 / 2 * ∑ ν ∈ bohrFrequencies H hH, ∑ u, w ν u = 0 at hX
  have hsum := (mul_eq_zero.mp hX).resolve_left (by norm_num)
  have hν := (Finset.sum_eq_zero_iff_of_nonneg
    (fun ν _ ↦ Finset.sum_nonneg (fun u _ ↦ hw ν u))).mp hsum ω hω
  have hk := (Finset.sum_eq_zero_iff_of_nonneg (fun u _ ↦ hw ω u)).mp hν k (Finset.mem_univ _)
  have hC := (mul_eq_zero.mp hk).resolve_left (Real.exp_pos _).ne'
  exact sub_eq_zero.mp ((gibbsKMS_self_re_eq_zero_iff hH β (C ω k)).mp hC)

/-- Every observable fixed by an adjoint-paired thermal generator commutes with the
unfiltered jump operators. -/
theorem commute_jump_of_davies_eq_zero (H : Matrix d d ℂ) (hH : H.IsHermitian)
    (J : a → Matrix d d ℂ) (q : a ≃ a) (hJ : ∀ k, J (q k) = (J k)ᴴ)
    {β : ℝ} (hβ : 0 ≤ β) (X : Matrix d d ℂ)
    (hX : hamiltonianDavies H hH J β X = 0) (k : a) : Commute (J k) X := by
  have hz : (gibbsKMS H β X (-hamiltonianDavies H hH J β X)).re = 0 := by
    simp [hX, gibbsKMS]
  rw [← sum_bohrComponent H hH (J k)]
  exact Commute.sum_left _ _ _ (fun ω hω ↦ commute_bohrComponent_of_zero_energy
    H hH J q hJ hβ X hz hω k)

end Papers.arxiv_2607_21798
end
end

/-! variational.PhysicalEnergy -/
section
/-! # The mission's generator, detailed balance and energy comparison

The formal-papers results apply after identifying the mission's energy
projectors and writing its two normalized half densities as one partition
factor multiplying the two unnormalized Gibbs weights.
-/

namespace DaviesMissionPort

open Matrix MFHeisGibbs DaviesMFHeis Papers.arxiv_2607_21798
open scoped Matrix Matrix.Norms.L2Operator ComplexConjugate

private theorem exp_eq_thermalWeight (n : ℕ) (t : ℝ) :
    NormedSpace.exp ((-(t : ℂ)) • Hn n) = thermalWeight (Hn n) t := by
  unfold thermalWeight
  rw [cfc_comp_const_mul (-t) Real.exp (Hn n) Real.continuous_exp.continuousOn
    (Hn_isHermitian n).isSelfAdjoint]
  rw [CFC.real_exp_eq_normedSpace_exp ((isSelfAdjoint_iff.mpr (star_trivial (-t))).smul
    (Hn_isHermitian n).isSelfAdjoint)]
  congr 1
  rw [← Complex.ofReal_neg, Complex.coe_smul]

/-- The two KMS inner products of the physical Hamiltonian agree exactly. -/
theorem kmsInner_eq_gibbsKMS {n : ℕ} (β : ℝ) (X Y : Op n) :
    kmsInner β X Y = gibbsKMS (Hn n) β X Y := by
  have hZ : partition β n = thermalPartition (Hn n) β := by
    rw [partition, exp_eq_thermalWeight, thermalPartition]
  have he : NormedSpace.exp ((-(((1 / 2 : ℝ) * β : ℝ) : ℂ)) • Hn n) =
      thermalWeight (Hn n) (β / 2) := by rw [exp_eq_thermalWeight, one_div_mul_eq_div]
  simp only [kmsInner, rhoPow, he, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
    smul_eq_mul, ← Complex.ofReal_mul, ← Real.rpow_add (partition_pos n β)]
  rw [show -(1 / 2 : ℝ) + -(1 / 2) = -1 by norm_num, Real.rpow_neg_one, hZ, gibbsKMS,
    Complex.ofReal_inv]
  simp only [div_eq_inv_mul]

/-- The mission's Bohr generator is the formal-papers Davies linear map for every jump family. -/
theorem missionDavies_eq {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (J : k → Matrix d d ℂ) (β : ℝ) :
    daviesGen hH (metropolis β) J = daviesLinearMap H hH J β := by
  apply LinearMap.ext
  intro X
  rw [HeisenbergPort.daviesGen_action, HeisenbergPort.bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, HeisenbergPort.bohrComponent_subtype]

private theorem spinAt_adjoint (n : ℕ) (i : Fin n × Fin 3) :
    spinAt i.1 i.2 = (spinAt i.1 i.2)ᴴ := by
  have h := (pauliAt_isHermitian i.1 i.2).smul
    (show IsSelfAdjoint (1 / 2 : ℂ) by simp [IsSelfAdjoint])
  have hspin : spinAt i.1 i.2 = (1 / 2 : ℂ) • pauliAt i.1 i.2 := by
    ext x y
    simp only [spinAt, siteOp, pauliAt, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hspin]
  exact h.eq.symm

/-- Detailed balance of the actual mission generator at every nonnegative inverse temperature. -/
theorem Lloc_kms_symmetric (n : ℕ) {β : ℝ} (hβ : 0 ≤ β) (X Y : Op n) :
    kmsInner β (-(Lloc β n X)) Y = kmsInner β X (-(Lloc β n Y)) := by
  let J := fun i : Fin n × Fin 3 ↦ spinAt i.1 i.2
  simp only [kmsInner_eq_gibbsKMS, Lloc, missionDavies_eq, daviesLinearMap_apply]
  exact (daviesKMS_symmetric (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ X Y).symm

/-- A stationary observable commutes with every physical jump, since its
Dirichlet energy is zero. -/
theorem spinAt_commutes_stationary {n : ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (A : Op n) (hA : Lloc β n A = 0) (i : Fin n) (a : Fin 3) :
    Commute (spinAt i a) A := by
  let J := fun k : Fin n × Fin 3 ↦ spinAt k.1 k.2
  simp only [Lloc, missionDavies_eq, daviesLinearMap_apply] at hA
  exact commute_jump_of_davies_eq_zero (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ A hA (i, a)

/-- Energy comparison for any observable commuting with the concrete Hamiltonian. -/
theorem physical_energy_le_local {n : ℕ} {β : ℝ} (hβ : 0 ≤ β) (X : Op n)
    (hX : Commute (Hn n) X) :
    dirichlet β (Lloc β n) X ≤
      (1 / 2 : ℝ) * ∑ i : Fin n × Fin 3, let C := spinAt i.1 i.2 * X - X * spinAt i.1 i.2
        (kmsInner β C C).re := by
  let J := fun i : Fin n × Fin 3 ↦ spinAt i.1 i.2
  simp only [dirichlet, kmsInner_eq_gibbsKMS, Lloc, missionDavies_eq, daviesLinearMap_apply]
  exact daviesEnergy_le_of_commute (Hn n) (Hn_isHermitian n) J (Equiv.refl _)
    (spinAt_adjoint n) hβ hX

end DaviesMissionPort
end

/-! phase.FrequencySector -/
section
open Matrix MFHeisGibbs Papers.arxiv_2607_21798 DaviesMissionPort
namespace PhaseDiagram

private def AtFrequency {n : ℕ} (w : ℝ) (A : Op n) : Prop :=
  Hn n * A - A * Hn n = w • A

/-- The two projects use the same Bohr components for arbitrary matrices. -/
theorem mission_bohr_component {n : ℕ} (w : ℝ) (A : Op n) :
    MFHeisGibbs.bohrComp (Hn_isHermitian n) A w =
      bohrComponent (Hn n) (Hn_isHermitian n) w A := by
  have hH := Hn_isHermitian n
  have levels : energyLevels (Hn n) hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  rw [HeisenbergPort.bohrComponent_subtype, bohrComponent, sectorComponent, levels]
  rfl

theorem pauli_frequency {n : ℕ} (i : Fin n) (a : Fin 3) (w : ℝ) :
    Hn n * sig i a w - sig i a w * Hn n = w • sig i a w := by
  rw [sig, mission_bohr_component]
  exact hamiltonian_commutator_bohrComponent .. 

private theorem AtFrequency.mul {n : ℕ} {w v : ℝ} {A B : Op n}
    (ha : AtFrequency w A) (hb : AtFrequency v B) : AtFrequency (w + v) (A * B) := by
  calc
    _ = (Hn n * A - A * Hn n) * B + A * (Hn n * B - B * Hn n) := by noncomm_ring
    _ = _ := by rw [ha, hb, Matrix.smul_mul, Matrix.mul_smul, add_smul]

private theorem AtFrequency.adj {n : ℕ} {w : ℝ} {A : Op n} (ha : AtFrequency w A) :
    AtFrequency (-w) Aᴴ := by
  have h := congrArg Matrix.conjTranspose (show Hn n * A - A * Hn n = w • A from ha)
  simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, (Hn_isHermitian n).eq,
    Matrix.conjTranspose_smul, star_trivial] at h
  change _ - _ = (-w) • Aᴴ
  rw [neg_smul, ← h, neg_sub]

private theorem zero_sector_orthogonal {n : ℕ} (β : ℝ) {w : ℝ} (hw : w ≠ 0)
    {X Y : Op n} (hx : X ∈ commH n) (hy : AtFrequency w Y) : kmsInner β X Y = 0 := by
  have hz : AtFrequency 0 X := by
    change _ - _ = (0 : ℝ) • X
    rw [zero_smul, sub_eq_zero]
    exact (show X * Hn n = Hn n * X from hx).symm
  rw [kmsInner_eq_gibbsKMS]
  exact gibbsKMS_orthogonal_of_commutator _ (Hn_isHermitian n) _ hw.symm _ _ hz hy

/-- Off-diagonal terms in a coherent jump's gain and loss pair to zero
against an observable commuting with the Hamiltonian. -/
theorem offdiagonal_gain_loss {n : ℕ} {w v : ℝ} (β : ℝ) {A B X : Op n}
    (ha : Hn n * A - A * Hn n = w • A)
    (hb : Hn n * B - B * Hn n = v • B)
    (hx : X ∈ commH n) (hne : w ≠ v) :
    kmsInner β X (Aᴴ * X * B) = 0 ∧
    kmsInner β X (Aᴴ * B * X) = 0 ∧ kmsInner β X (X * (Aᴴ * B)) = 0 := by
  have hA := AtFrequency.adj (show AtFrequency w A from ha)
  have hB : AtFrequency v B := hb
  have hz : AtFrequency 0 X := by
    change _ - _ = (0 : ℝ) • X
    rw [zero_smul, sub_eq_zero]
    exact (show X * Hn n = Hn n * X from hx).symm
  refine ⟨zero_sector_orthogonal β (show -w + 0 + v ≠ 0 by intro e; apply hne; linarith) hx ((hA.mul hz).mul hB), ?_, ?_⟩
  · exact zero_sector_orthogonal β (show -w + v + 0 ≠ 0 by intro e; apply hne; linarith) hx ((hA.mul hB).mul hz)
  · exact zero_sector_orthogonal β (show 0 + (-w + v) ≠ 0 by intro e; apply hne; linarith) hx (hz.mul (hA.mul hB))

end PhaseDiagram
end

/-! phase.DaviesNormalization -/
section
open Matrix MFHeisGibbs DaviesMFHeis
namespace PhaseDiagram

theorem squared_filter (x : ℝ) : ‖fM x‖ ^ 2 = min 1 (Real.exp (-x)) := by
  unfold fM
  split_ifs with hx
  · rw [min_eq_left (Real.one_le_exp_iff.mpr (by linarith))]
    simp
  · rw [min_eq_right (Real.exp_le_one_iff.mpr (by linarith)), Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), sq, ← Real.exp_add]
    congr 1
    ring

private theorem pauli_eq_twice {n : ℕ} (i : Fin n) (a : Fin 3) :
    pauliAt i a = (2 : ℂ) • spinAt i a := by
  ext x y
  simp only [pauliAt, spinAt, siteOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp <;> ring

private theorem sig_twice {n : ℕ} (i : Fin n) (a : Fin 3) (ν : ℝ) :
    sig i a ν = (2 : ℂ) • bohrComp (Hn_isHermitian n) (spinAt i a) ν := by
  rw [sig, pauli_eq_twice]
  simp only [bohrComp, Finset.smul_sum, Matrix.mul_smul, Matrix.smul_mul]
  apply Finset.sum_congr rfl
  intro E' _
  apply Finset.sum_congr rfl
  intro E hE
  split_ifs <;> simp

noncomputable def lindbladLinear (n : ℕ) :
    Module.End ℂ (Op n) →ₗ[ℂ] Module.End ℂ (Op n) where
  toFun := lindbladOf
  map_add' T U := by
    ext1 X
    simp [lindbladOf, add_mul, mul_add, smul_add]
    abel
  map_smul' c T := by
    ext1 X
    simp [lindbladOf, smul_sub, smul_add, Matrix.smul_mul, Matrix.mul_smul, smul_comm c]

theorem lindbladLinear_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich A) = dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, mul_assoc]

private theorem lindblad_twice_sandwich {n : ℕ} (A : Op n) :
    lindbladLinear n (sandwich ((2 : ℂ) • A)) = (4 : ℂ) • dissipator A := by
  ext1 X
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, dissipator, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_sub, smul_smul, mul_assoc]
  <;> module

/-- Replacing every half-Pauli jump by its Pauli doubles the jump and
quadruples the generator, at identical inverse temperature and Hamiltonian. -/
theorem LDM_eq_four_smul (β : ℝ) (n : ℕ) : LDM β n = (4 : ℂ) • Lloc β n := by
  classical
  change lindbladLinear n _ = _
  simp only [LD, transD, map_sum, map_smul, sig_twice, lindblad_twice_sandwich,
    squared_filter, Lloc, daviesGen, metropolis, Fintype.sum_prod_type, Finset.smul_sum, bohr]
  conv_lhs =>
    enter [2, i]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w hw
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro a ha
  exact smul_comm _ _ _

end PhaseDiagram
end

/-! PaperLib.LinearAlgebra.QuantumInformation.Defs -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
section NormalizedStates
open scoped InnerProductSpace
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H]
variable [InnerProductSpace ℂ H]
/-- The real quantum expectation value
$\langle A \rangle_\psi = \mathrm{Re}\langle \psi, A\psi \rangle_{\mathbb{C}} \in \mathbb{R}$
of a $\mathbb{C}$-linear operator $A : H \to_{\mathbb{C}} H$ in a state $\psi \in H$. -/
def expectationValue (A : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (⟪ψ, A ψ⟫_ℂ).re
end QuantumInformation
end NormalizedStates
section OperatorCommutators
namespace QuantumInformation
variable {R V : Type*}
/-- Let $R$ be a ring and $V$ an $R$-module. The commutator $[A, B] = A \circ B - B \circ A$ of
two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def commutatorOp [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B - B ∘ₗ A
/-- Definitional expansion of `commutatorOp` in terms of linear map composition:
$[A, B] = A \circ B - B \circ A$. -/
lemma commutatorOp_def [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) :
    commutatorOp A B = A ∘ₗ B - B ∘ₗ A :=
  rfl
/-- Evaluating `commutatorOp A B` on a vector $v \in V$ gives $A(B(v)) - B(A(v))$. -/
@[simp, grind =]
lemma commutatorOp_apply [Ring R] [AddCommGroup V] [Module R V]
    (A B : V →ₗ[R] V) (v : V) :
    commutatorOp A B v = A (B v) - B (A v) :=
  rfl
/-- Let $R$ be a semiring and $V$ an $R$-module. The anticommutator
$\{A, B\} = A \circ B + B \circ A$ of two $R$-linear endomorphisms $A, B : V \to_R V$. -/
def anticommutatorOp [Semiring R] [AddCommMonoid V] [Module R V]
    (A B : V →ₗ[R] V) : V →ₗ[R] V :=
  A ∘ₗ B + B ∘ₗ A
end QuantumInformation
end OperatorCommutators
section QuantumCovarianceDefs
namespace QuantumInformation
variable {H : Type*} [SeminormedAddCommGroup H] [InnerProductSpace ℂ H]
/-- The symmetrized quantum observable covariance
$\mathrm{Cov}_\psi(A, B) = \frac{1}{2}\langle \{A, B\} \rangle_\psi -
\langle A \rangle_\psi \langle B \rangle_\psi$ of two linear operators $A, B : H \to_{\mathbb{C}} H$
in a state $\psi \in H$. -/
noncomputable def covariance (A B : H →ₗ[ℂ] H) (ψ : H) : ℝ :=
  (1 / 2 : ℝ) * expectationValue (anticommutatorOp A B) ψ -
    expectationValue A ψ * expectationValue B ψ
end QuantumInformation
end QuantumCovarianceDefs
section PauliOperators
open scoped InnerProductSpace
namespace QuantumInformation
/-- The single-qubit Pauli-$Z$ matrix $\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 1
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => -1
/-- The single-qubit Pauli-$X$ matrix $\begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => 1
    | 1, 1 => 0
/-- The single-qubit Pauli-$Y$ matrix $\begin{pmatrix} 0 & -i \\ i & 0 \end{pmatrix}$ in
$\mathrm{Mat}_{2 \times 2}(\mathbb{C})$. -/
noncomputable def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun
    | 0, 0 => 0
    | 0, 1 => -Complex.I
    | 1, 0 => Complex.I
    | 1, 1 => 0
/-- The $(0, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_zero : pauliZMat 0 0 = 1 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_zero_one : pauliZMat 0 1 = 0 := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$Z$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_zero : pauliZMat 1 0 = 0 := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$Z$ matrix equals $-1$. -/
@[simp, grind =]
lemma pauliZMat_apply_one_one : pauliZMat 1 1 = -1 := rfl
/-- The $(0, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_zero : pauliXMat 0 0 = 0 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_zero_one : pauliXMat 0 1 = 1 := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$X$ matrix equals $1$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_zero : pauliXMat 1 0 = 1 := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$X$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliXMat_apply_one_one : pauliXMat 1 1 = 0 := rfl
/-- The $(0, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_zero : pauliYMat 0 0 = 0 := rfl
/-- The $(0, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $-i$. -/
@[simp, grind =]
lemma pauliYMat_apply_zero_one : pauliYMat 0 1 = -Complex.I := rfl
/-- The $(1, 0)$ entry of the single-qubit Pauli-$Y$ matrix equals $i$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_zero : pauliYMat 1 0 = Complex.I := rfl
/-- The $(1, 1)$ entry of the single-qubit Pauli-$Y$ matrix equals $0$. -/
@[simp, grind =]
lemma pauliYMat_apply_one_one : pauliYMat 1 1 = 0 := rfl
/-- The $n$-qubit Hilbert space $\ell^2(\mathrm{Fin}\,n \to \mathrm{Bool}, \mathbb{C})$. -/
abbrev QubitSpace (n : ℕ) : Type :=
  EuclideanSpace ℂ (Fin n → Bool)
/-- The spin eigenvalue $\pm 1 \in \mathbb{R}$ associated with a Boolean bit $b \in \mathrm{Bool}$,
sending $\mathrm{false} \mapsto 1$ and $\mathrm{true} \mapsto -1$. -/
def bitSpin (b : Bool) : ℝ :=
  if b then -1 else 1
/-- The spin eigenvalue of `false` equals $+1$. -/
@[simp, grind =]
lemma bitSpin_false : bitSpin false = 1 :=
  rfl
/-- The spin eigenvalue of `true` equals $-1$. -/
@[simp, grind =]
lemma bitSpin_true : bitSpin true = -1 :=
  rfl
/-- The diagonal computational-basis linear operator on $\mathrm{QubitSpace}(n)$ associated with a
real function $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$, acting on $\psi$ by
pointwise multiplication $(\mathrm{diagBasisOp}(f)\psi)(x) = f(x)\psi(x)$. -/
def diagBasisOp {n : ℕ} (f : (Fin n → Bool) → ℝ) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ (f x : ℂ) * ψ.ofLp x)
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
/-- Coordinate evaluation of `diagBasisOp f`. -/
@[simp, grind =]
lemma diagBasisOp_apply {n : ℕ} (f : (Fin n → Bool) → ℝ) (ψ : QubitSpace n)
    (x : Fin n → Bool) :
    (diagBasisOp f ψ).ofLp x = (f x : ℂ) * ψ.ofLp x :=
  rfl
/-- The multi-qubit Pauli-$Z_i$ linear operator on $\mathrm{QubitSpace}(n)$ acting diagonally in
the computational basis by $(\mathrm{pauliZOp}(i)\psi)(x) = \mathrm{bitSpin}(x_i)\psi(x)$. -/
def pauliZOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n :=
  diagBasisOp (fun x ↦ bitSpin (x i))
/-- Coordinate evaluation of `pauliZOp i`. -/
@[simp, grind =]
lemma pauliZOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliZOp i ψ).ofLp x = (bitSpin (x i) : ℂ) * ψ.ofLp x :=
  rfl
/-- Coordinate bit-flip map $\tau_i(x)$ flipping the $i$-th Boolean coordinate of an $n$-bit
string. -/
def bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x i (!x i)
/-- Evaluating `bitFlip i x` unfolds to `Function.update x i (!x i)`. -/
lemma bitFlip_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x = Function.update x i (!x i) :=
  rfl
/-- Flipping bit $i$ negates the $i$-th coordinate. -/
@[simp, grind =]
lemma bitFlip_same {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i x i = !x i := by
  simp [bitFlip_apply]
/-- Flipping bit $i$ leaves coordinate $j \ne i$ unchanged. -/
lemma bitFlip_ne {n : ℕ} {i j : Fin n} (x : Fin n → Bool) (h : j ≠ i) :
    bitFlip i x j = x j := by
  simp [bitFlip_apply, h]
/-- Applying `bitFlip i` twice returns the original bitstring. -/
@[simp, grind =]
lemma bitFlip_bitFlip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlip i (bitFlip i x) = x := by
  simp [bitFlip_apply]
/-- The coordinate bit-flip map `bitFlip i` is an involution on `Fin n → Bool`. -/
lemma bitFlip_involutive {n : ℕ} (i : Fin n) :
    Function.Involutive (bitFlip i) :=
  bitFlip_bitFlip i
/-- The coordinate bit-flip involution `bitFlip i` bundled as a permutation
`Equiv.Perm (Fin n → Bool)`. -/
def bitFlipEquiv {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n → Bool) :=
  (bitFlip_involutive i).toPerm
/-- Evaluating `bitFlipEquiv i` on $x$ yields `bitFlip i x`. -/
@[simp, grind =]
lemma bitFlipEquiv_apply {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    bitFlipEquiv i x = bitFlip i x := by
  simp [bitFlipEquiv]
/-- The multi-qubit Pauli-$X_i$ linear operator on $\mathrm{QubitSpace}(n)$ flipping the $i$-th bit
of the computational basis coordinate. -/
def pauliXOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ ψ.ofLp (bitFlip i x))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
/-- Coordinate evaluation of `pauliXOp i`. -/
@[simp, grind =]
lemma pauliXOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliXOp i ψ).ofLp x = ψ.ofLp (bitFlip i x) :=
  rfl
/-- The multi-qubit Pauli-$Y_i$ linear operator on $\mathrm{QubitSpace}(n)$, acting in the
computational basis by $(Y_i\psi)(x) = -i\,\mathrm{bitSpin}(x_i)\,\psi(\tau_i(x))$. -/
noncomputable def pauliYOp {n : ℕ} (i : Fin n) : QubitSpace n →ₗ[ℂ] QubitSpace n where
  toFun ψ := WithLp.toLp 2 (fun x ↦ -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x))
  map_add' ψ φ := by
    ext x
    simp [mul_add]
  map_smul' c ψ := by
    ext x
    simp [mul_left_comm]
/-- Coordinate evaluation of `pauliYOp i`. -/
@[simp, grind =]
lemma pauliYOp_apply {n : ℕ} (i : Fin n) (ψ : QubitSpace n) (x : Fin n → Bool) :
    (pauliYOp i ψ).ofLp x = -Complex.I * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x) :=
  rfl
end QuantumInformation
end PauliOperators
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.Basic -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
section CommutatorRingAlgebra
namespace QuantumInformation
variable {R V : Type*} [Ring R] [AddCommGroup V] [Module R V]
/-- Every linear operator commutes with itself: $[A, A] = 0$. -/
@[simp]
lemma commutatorOp_self (A : V →ₗ[R] V) : commutatorOp A A = 0 := by
  rw [commutatorOp_def, sub_self]
end QuantumInformation
end CommutatorRingAlgebra
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.PauliGroup -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped InnerProductSpace
namespace QuantumInformation
variable {n : ℕ}
/-- The single-qubit Pauli-$Y$ matrix is Hermitian ($Y^{\dagger} = Y$). -/
lemma pauliYMat_isHermitian : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- Every spin eigenvalue is an involution: $\mathrm{bitSpin}(b) \cdot \mathrm{bitSpin}(b) = 1$. -/
@[simp] lemma bitSpin_mul_self (b : Bool) : bitSpin b * bitSpin b = 1 := by cases b <;> simp
/-- Logical negation of a Boolean bit negates its spin eigenvalue. -/
@[simp] lemma bitSpin_not (b : Bool) : bitSpin (!b) = -bitSpin b := by cases b <;> simp
/-- Every diagonal Ising operator `diagBasisOp f` with real potential $f$ is symmetric. -/
lemma isSymmetric_diagBasisOp (f : (Fin n → Bool) → ℝ) : (diagBasisOp f).IsSymmetric := by
  intro ψ φ
  simp only [PiLp.inner_apply, diagBasisOp_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Composition of diagonal operators corresponds to pointwise multiplication of potentials. -/
lemma diagBasisOp_comp (f g : (Fin n → Bool) → ℝ) :
    diagBasisOp f ∘ₗ diagBasisOp g = diagBasisOp (f * g) := by ext ψ x; simp [mul_assoc]
/-- Any two diagonal computational-basis operators commute: $[H_f, H_g] = 0$. -/
@[simp] lemma commutatorOp_diagBasisOp (f g : (Fin n → Bool) → ℝ) :
    commutatorOp (diagBasisOp f) (diagBasisOp g) = 0 := by
  rw [commutatorOp_def, diagBasisOp_comp, diagBasisOp_comp, mul_comm, sub_self]
/-- Every multi-qubit Pauli-$Z_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliZOp (i : Fin n) : (pauliZOp i).IsSymmetric :=
  isSymmetric_diagBasisOp (fun x ↦ bitSpin (x i))
/-- Every multi-qubit Pauli-$Z_i$ operator is an involution: $Z_i \circ Z_i = \mathrm{id}$. -/
@[simp] lemma pauliZOp_comp_self (i : Fin n) : pauliZOp i ∘ₗ pauliZOp i = LinearMap.id := by
  ext ψ x; simp [← mul_assoc, ← Complex.ofReal_mul]
/-- All multi-qubit Pauli-$Z$ operators pairwise commute: $[Z_i, Z_j] = 0$. -/
@[simp] lemma commutatorOp_pauliZOp (i j : Fin n) : commutatorOp (pauliZOp i) (pauliZOp j) = 0 :=
  commutatorOp_diagBasisOp _ _
/-- Coordinate bit-flips commute across all sites: $\tau_j(\tau_i(x)) = \tau_i(\tau_j(x))$. -/
lemma bitFlip_comm (i j : Fin n) (x : Fin n → Bool) :
    bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := by
  by_cases hij : i = j; · subst hij; rfl
  rw [bitFlip_apply j, bitFlip_ne x (Ne.symm hij), bitFlip_apply i x,
    Function.update_comm hij, ← bitFlip_apply j x, ← bitFlip_ne x hij, ← bitFlip_apply i]
/-- Flipping the $i$-th bit of $x$ produces a bitstring distinct from $x$: $\tau_i(x) \ne x$. -/
lemma bitFlip_ne_self (i : Fin n) (x : Fin n → Bool) : bitFlip i x ≠ x := by
  intro h; have hi := congrFun h i; rw [bitFlip_same] at hi; cases x i <;> simp at hi
/-- Every multi-qubit Pauli-$X_i$ operator is an involution: $X_i \circ X_i = \mathrm{id}$. -/
@[simp] lemma pauliXOp_comp_self (i : Fin n) : pauliXOp i ∘ₗ pauliXOp i = LinearMap.id := by
  ext ψ x; simp [pauliXOp_apply]
/-- Every multi-qubit Pauli-$X_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliXOp (i : Fin n) : (pauliXOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliXOp_apply, RCLike.inner_apply]
  exact Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ by simp
/-- All multi-qubit Pauli-$X$ operators pairwise commute: $[X_i, X_j] = 0$. -/
@[simp] lemma commutatorOp_pauliXOp (i j : Fin n) : commutatorOp (pauliXOp i) (pauliXOp j) = 0 := by
  ext ψ x; simp [commutatorOp_apply, pauliXOp_apply, bitFlip_comm i j x]
/-- Every multi-qubit Pauli-$Y_i$ operator is an involution: $Y_i \circ Y_i = \mathrm{id}$. -/
@[simp] lemma pauliYOp_comp_self (i : Fin n) : pauliYOp i ∘ₗ pauliYOp i = LinearMap.id := by
  ext ψ x; cases h : x i <;> simp [pauliYOp_apply, h, ← mul_assoc]
/-- Every multi-qubit Pauli-$Y_i$ operator is symmetric (Hermitian) on `QubitSpace n`. -/
lemma isSymmetric_pauliYOp (i : Fin n) : (pauliYOp i).IsSymmetric := by
  intro ψ φ; simp only [PiLp.inner_apply, pauliYOp_apply, RCLike.inner_apply, map_mul, map_neg,
    Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_equiv (bitFlipEquiv i) (fun _ ↦ by simp) fun x _ ↦ ?_
  simp only [bitFlipEquiv_apply, bitFlip_same, bitFlip_bitFlip, bitSpin_not, Complex.ofReal_neg]
  ring
/-- All multi-qubit Pauli-$Y$ operators pairwise commute: $[Y_i, Y_j] = 0$. -/
@[simp] lemma commutatorOp_pauliYOp (i j : Fin n) : commutatorOp (pauliYOp i) (pauliYOp j) = 0 := by
  ext ψ x; by_cases hij : i = j; · subst hij; simp
  simp only [commutatorOp_apply, LinearMap.zero_apply, PiLp.sub_apply, WithLp.ofLp_zero,
    Pi.zero_apply, pauliYOp_apply, bitFlip_ne _ (Ne.symm hij), bitFlip_ne _ hij,
    bitFlip_comm i j x]; ring
end QuantumInformation
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.FinitePauliGroup -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped Matrix Pointwise Kronecker MatrixGroups
namespace QuantumInformation
section SingleQubitPauliGroup
private lemma zmod4_cases {P : ZMod 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ k : ZMod 4, P k
  | ⟨0, _⟩ => h0
  | ⟨1, _⟩ => h1
  | ⟨2, _⟩ => h2
  | ⟨3, _⟩ => h3
/-- Phase factor $i^{k.\mathrm{val}} \in \{\pm 1, \pm i\}$ indexed by $k \in \mathrm{ZMod}\,4$. -/
noncomputable def pauliPhase (k : ZMod 4) : ℂ :=
  Complex.I ^ k.val
/-- Definitional equation for `pauliPhase`. -/
lemma pauliPhase_def (k : ZMod 4) : pauliPhase k = Complex.I ^ k.val :=
  rfl
@[simp, grind =]
lemma pauliPhase_zero : pauliPhase 0 = 1 := by
  simp [pauliPhase_def]
@[simp, grind =]
lemma pauliPhase_one : pauliPhase 1 = Complex.I := by
  rw [pauliPhase_def, show (1 : ZMod 4).val = 1 from rfl, pow_one]
@[simp, grind =]
lemma pauliPhase_two : pauliPhase 2 = -1 := by
  rw [pauliPhase_def, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
@[simp, grind =]
lemma pauliPhase_three : pauliPhase 3 = -Complex.I := by
  rw [pauliPhase_def, show (3 : ZMod 4).val = 3 from rfl, show (3 : ℕ) = 2 + 1 from rfl,
    pow_succ, Complex.I_sq, neg_one_mul]
private lemma complex_I_pow_mod_four (n : ℕ) : Complex.I ^ (n % 4) = Complex.I ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]
/-- Additivity of `pauliPhase`: $i^{k+m} = i^k i^m$ for $k, m \in \mathrm{ZMod}\,4$. -/
lemma pauliPhase_add (k m : ZMod 4) : pauliPhase (k + m) = pauliPhase k * pauliPhase m := by
  rw [pauliPhase_def, ZMod.val_add, complex_I_pow_mod_four, pow_add]
  rfl
/-- Product of `pauliPhase` over a finite index set equals `pauliPhase` of the sum in `ZMod 4`. -/
lemma prod_pauliPhase {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ∏ i ∈ s, pauliPhase (f i) = pauliPhase (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s has ih =>
    rw [Finset.prod_insert has, Finset.sum_insert has, pauliPhase_add, ih]
/-- Conjugating `pauliPhase k` negates the exponent in `ZMod 4`. -/
@[simp]
lemma star_pauliPhase (k : ZMod 4) : star (pauliPhase k) = pauliPhase (-k) := by
  induction k using zmod4_cases
  · simp
  · rw [show -(1 : ZMod 4) = 3 from rfl]; simp
  · rw [show -(2 : ZMod 4) = 2 from rfl]; simp
  · rw [show -(3 : ZMod 4) = 1 from rfl]; simp
/-- The complexified single-qubit Pauli-$Z$ matrix `diag(1, -1)`. -/
def pauliZMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliZMat.map Complex.ofReal
/-- Entry evaluation of `pauliZMatC`. -/
@[simp, grind =]
lemma pauliZMatC_apply (i j : Fin 2) : pauliZMatC i j = (pauliZMat i j : ℂ) :=
  rfl
/-- The complexified single-qubit Pauli-$X$ matrix `[[0, 1], [1, 0]]`. -/
def pauliXMatC : Matrix (Fin 2) (Fin 2) ℂ :=
  pauliXMat.map Complex.ofReal
/-- Entry evaluation of `pauliXMatC`. -/
@[simp, grind =]
lemma pauliXMatC_apply (i j : Fin 2) : pauliXMatC i j = (pauliXMat i j : ℂ) :=
  rfl
private lemma pauliZMatC_isHermitian : pauliZMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
private lemma pauliXMatC_isHermitian : pauliXMatC.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp
/-- The four unphased Pauli matrices indexed by $(x, z) \in \mathrm{Bool} \times \mathrm{Bool}$:
$(0,0) \mapsto I$, $(1,0) \mapsto X$, $(0,1) \mapsto Z$, $(1,1) \mapsto Y$. -/
noncomputable def pauliBitMat (x z : Bool) : Matrix (Fin 2) (Fin 2) ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliXMatC
  | false, true => pauliZMatC
  | true, true => pauliYMat
@[simp] lemma pauliBitMat_false_false : pauliBitMat false false = 1 := rfl
@[simp] lemma pauliBitMat_true_false : pauliBitMat true false = pauliXMatC := rfl
@[simp] lemma pauliBitMat_false_true : pauliBitMat false true = pauliZMatC := rfl
@[simp] lemma pauliBitMat_true_true : pauliBitMat true true = pauliYMat := rfl
/-- Every unphased Pauli matrix `pauliBitMat x z` is Hermitian. -/
lemma pauliBitMat_isHermitian (x z : Bool) : (pauliBitMat x z).IsHermitian := by
  cases x <;> cases z
  · exact Matrix.isHermitian_one
  · exact pauliZMatC_isHermitian
  · exact pauliXMatC_isHermitian
  · exact pauliYMat_isHermitian
/-- Phase cocycle `pauliMulPhase x₁ z₁ x₂ z₂ : ZMod 4` governing multiplication of two unphased
single-qubit Pauli matrices: $P_{x_1, z_1} P_{x_2, z_2} = i^{\mathrm{pauliMulPhase}}
P_{x_1 \oplus x_2, z_1 \oplus z_2}$. -/
def pauliMulPhase (x₁ z₁ x₂ z₂ : Bool) : ZMod 4 :=
  match x₁, z₁, x₂, z₂ with
  | false, false, _, _ => 0
  | _, _, false, false => 0
  | true, false, false, true => 3
  | true, false, true, true => 1
  | false, true, true, false => 1
  | false, true, true, true => 3
  | true, true, true, false => 3
  | true, true, false, true => 1
  | true, false, true, false => 0
  | false, true, false, true => 0
  | true, true, true, true => 0
@[simp]
lemma pauliMulPhase_self (x z : Bool) : pauliMulPhase x z x z = 0 := by
  cases x <;> cases z <;> rfl
/-- Product formula for unphased single-qubit Pauli matrices. -/
lemma pauliBitMat_mul (x₁ z₁ x₂ z₂ : Bool) :
    pauliBitMat x₁ z₁ * pauliBitMat x₂ z₂ =
      pauliPhase (pauliMulPhase x₁ z₁ x₂ z₂) • pauliBitMat (xor x₁ x₂) (xor z₁ z₂) := by
  cases x₁ <;> cases z₁ <;> cases x₂ <;> cases z₂ <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauliMulPhase, Matrix.mul_apply,
      Fin.sum_univ_two]
end SingleQubitPauliGroup
end QuantumInformation
end
end

/-! PaperLib.LinearAlgebra.QuantumInformation.MultiQubitPauli -/
section
/- Apache-2.0. Finite-qubit operators used by arXiv:2607.21798, from the Formal Papers library. -/
section
open scoped Matrix MatrixGroups
namespace QuantumInformation
section MultiQubitPauliGroup
/-- Tensor-product $n$-qubit Pauli matrix $i^k \bigotimes_{i=0}^{n-1} P_{x_i, z_i}$ indexed by
computational-basis bitstrings `Fin n → Bool`. -/
noncomputable def pauliNMat {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  Matrix.of fun a b ↦
    pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))
/-- Definitional entry formula for `pauliNMat`. -/
lemma pauliNMat_def {n : ℕ} (k : ZMod 4) (x z a b : Fin n → Bool) :
    pauliNMat k x z a b = pauliPhase k *
      ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) :=
  rfl
@[simp]
lemma pauliNMat_zero_false_false {n : ℕ} :
    pauliNMat (n := n) 0 (fun _ ↦ false) (fun _ ↦ false) = 1 := by
  ext a b
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases hab : a = b
  · subst hab; simp
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hab
    rw [Matrix.one_apply_ne hab]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hne : finTwoEquiv.symm (a i) ≠ finTwoEquiv.symm (b i) :=
      finTwoEquiv.symm.injective.ne hi
    simp [Matrix.one_apply_ne hne]
/-- Product law for $n$-qubit Pauli matrices. -/
lemma pauliNMat_mul {n : ℕ} (k₁ k₂ : ZMod 4) (x₁ z₁ x₂ z₂ : Fin n → Bool) :
    pauliNMat k₁ x₁ z₁ * pauliNMat k₂ x₂ z₂ =
      pauliNMat (k₁ + k₂ + ∑ i : Fin n, pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i))
        (fun i ↦ xor (x₁ i) (x₂ i)) (fun i ↦ xor (z₁ i) (z₂ i)) := by
  classical
  ext a c
  rw [Matrix.mul_apply, pauliNMat_def]
  have hsum :
      (∑ b : Fin n → Bool, pauliNMat k₁ x₁ z₁ a b * pauliNMat k₂ x₂ z₂ b c) =
        (pauliPhase k₁ * pauliPhase k₂) *
          ∑ b : Fin n → Bool, ∏ i : Fin n,
            pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) *
              pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (c i)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [pauliNMat_def, pauliNMat_def, Finset.prod_mul_distrib]
    ring
  rw [hsum, ← Fintype.prod_sum fun i b' ↦
    pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
      pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))]
  have hfactor : ∀ i : Fin n,
      (∑ b' : Bool,
        pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i))) =
        pauliPhase (pauliMulPhase (x₁ i) (z₁ i) (x₂ i) (z₂ i)) *
          pauliBitMat (xor (x₁ i) (x₂ i)) (xor (z₁ i) (z₂ i))
            (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (c i)) := by
    intro i
    rw [Fintype.sum_equiv finTwoEquiv.symm
        (fun b' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm b') *
          pauliBitMat (x₂ i) (z₂ i) (finTwoEquiv.symm b') (finTwoEquiv.symm (c i)))
        (fun b'' ↦ pauliBitMat (x₁ i) (z₁ i) (finTwoEquiv.symm (a i)) b'' *
          pauliBitMat (x₂ i) (z₂ i) b'' (finTwoEquiv.symm (c i)))
        (fun _ ↦ rfl),
      ← Matrix.mul_apply, pauliBitMat_mul]
    rfl
  simp_rw [hfactor]
  rw [Finset.prod_mul_distrib, prod_pauliPhase, pauliPhase_add, pauliPhase_add]
  ring
@[simp]
lemma pauliNMat_conjTranspose {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNMat k x z)ᴴ = pauliNMat (-k) x z := by
  ext b a
  rw [Matrix.conjTranspose_apply, pauliNMat_def, pauliNMat_def, star_mul, star_pauliPhase,
    mul_comm _ (pauliPhase (-k))]
  congr 1
  change (starRingEnd ℂ)
      (∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i))) =
    ∏ i : Fin n, pauliBitMat (x i) (z i) (finTwoEquiv.symm (b i)) (finTwoEquiv.symm (a i))
  rw [map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hH := congrFun (congrFun (pauliBitMat_isHermitian (x i) (z i)).eq
    (finTwoEquiv.symm (b i))) (finTwoEquiv.symm (a i))
  simpa [Matrix.conjTranspose_apply] using hH
/-- Every `pauliNMat k x z` lies in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
lemma pauliNMat_mem_unitaryGroup {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    pauliNMat k x z ∈ Matrix.unitaryGroup (Fin n → Bool) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, pauliNMat_conjTranspose,
    pauliNMat_mul]
  have hz : ∀ i : Fin n, pauliMulPhase (x i) (z i) (x i) (z i) = 0 := fun i ↦ pauliMulPhase_self _ _
  simp_rw [hz, Finset.sum_const_zero, add_neg_cancel, add_zero, Bool.xor_self,
    pauliNMat_zero_false_false]
/-- $n$-qubit Pauli matrix packaged in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  ⟨pauliNMat k x z, pauliNMat_mem_unitaryGroup k x z⟩
@[simp, grind =]
lemma coe_pauliNUnitary {n : ℕ} (k : ZMod 4) (x z : Fin n → Bool) :
    (pauliNUnitary k x z : Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliNMat k x z :=
  rfl
/-- Site-$i$ Pauli-$X$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteX {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false)
lemma pauliSiteX_def {n : ℕ} (i : Fin n) :
    pauliSiteX i = pauliNUnitary 0 (Function.update (fun _ ↦ false) i true) (fun _ ↦ false) :=
  rfl
/-- Site-$i$ Pauli-$Y$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteY {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
    (Function.update (fun _ ↦ false) i true)
lemma pauliSiteY_def {n : ℕ} (i : Fin n) :
    pauliSiteY i =
      pauliNUnitary 0 (Function.update (fun _ ↦ false) i true)
        (Function.update (fun _ ↦ false) i true) :=
  rfl
/-- Site-$i$ Pauli-$Z$ unitary generator in `Matrix.unitaryGroup (Fin n → Bool) ℂ`. -/
noncomputable def pauliSiteZ {n : ℕ} (i : Fin n) : Matrix.unitaryGroup (Fin n → Bool) ℂ :=
  pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true)
lemma pauliSiteZ_def {n : ℕ} (i : Fin n) :
    pauliSiteZ i = pauliNUnitary 0 (fun _ ↦ false) (Function.update (fun _ ↦ false) i true) :=
  rfl
private lemma pauliBitMat_mul_eq_apply {n : ℕ} (i : Fin n) (x z : Fin n → Bool)
    (hother : ∀ j ≠ i, x j = false ∧ z j = false) (ψ : QubitSpace n) (a : Fin n → Bool) :
    (Matrix.toEuclideanLin (pauliNMat (n := n) 0 x z) ψ).ofLp a =
      (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (a i)) * ψ.ofLp a) +
        (pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (!(a i))) *
          ψ.ofLp (bitFlip i a)) := by
  classical
  change (pauliNMat (n := n) 0 x z *ᵥ ψ.ofLp) a = _
  rw [Matrix.mulVec]
  simp only [dotProduct, pauliNMat_def, pauliPhase_zero, one_mul]
  have hprod_vanish : ∀ b : Fin n → Bool, (∃ j ≠ i, b j ≠ a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        0 := by
    intro b ⟨j, hji, hba⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    obtain ⟨hxj, hzj⟩ := hother j hji
    rw [hxj, hzj, pauliBitMat_false_false,
      Matrix.one_apply_ne (finTwoEquiv.symm.injective.ne hba.symm)]
  have hrest_one : ∀ b : Fin n → Bool, (∀ j ≠ i, b j = a j) →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) =
        pauliBitMat (x i) (z i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) := by
    intro b hb
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    have h1 : (∏ j ∈ Finset.univ.erase i,
        pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) = 1 := by
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hji := (Finset.mem_erase.mp hj).1
      obtain ⟨hxj, hzj⟩ := hother j hji
      rw [hxj, hzj, hb j hji, pauliBitMat_false_false, Matrix.one_apply_eq]
    rw [h1, mul_one]
  have hsub : ∀ b : Fin n → Bool, b ≠ a → b ≠ bitFlip i a →
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b = 0 := by
    intro b hba hbfa
    suffices h : ∃ j ≠ i, b j ≠ a j by rw [hprod_vanish b h, zero_mul]
    by_contra hnone
    push Not at hnone
    by_cases hbi : b i = a i
    · exact hba (funext fun j ↦ if hj : j = i then hj ▸ hbi else hnone j hj)
    · have hbni : b i = !(a i) := by cases hb' : b i <;> cases ha' : a i <;> simp_all
      exact hbfa (funext fun j ↦ if hj : j = i then by simp [hj, hbni]
        else by simp [bitFlip_ne a hj, hnone j hj])
  have hmem : bitFlip i a ∈ Finset.univ.erase a :=
    Finset.mem_erase.mpr ⟨bitFlip_ne_self i a, Finset.mem_univ _⟩
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ a),
    ← Finset.add_sum_erase (Finset.univ.erase a) _ hmem]
  have hzero : (∑ b ∈ (Finset.univ.erase a).erase (bitFlip i a),
      (∏ j : Fin n, pauliBitMat (x j) (z j) (finTwoEquiv.symm (a j)) (finTwoEquiv.symm (b j))) *
        ψ.ofLp b) = 0 :=
    Finset.sum_eq_zero fun b hb ↦ hsub b (Finset.mem_erase.mp (Finset.mem_erase.mp hb).2).1
      (Finset.mem_erase.mp hb).1
  rw [hzero, add_zero, hrest_one a (fun _ _ ↦ rfl),
    hrest_one (bitFlip i a) (fun j hji ↦ bitFlip_ne a hji), bitFlip_same]
/-- Bridge identifying `pauliSiteZ i` via `Matrix.toEuclideanLin` with `pauliZOp i`. -/
theorem toEuclideanLin_pauliSiteZ {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteZ i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliZOp i := by
  ext ψ a
  rw [pauliSiteZ_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliZOp_apply]
  cases a i <;> simp [finTwoEquiv]
/-- Bridge identifying `pauliSiteX i` via `Matrix.toEuclideanLin` with `pauliXOp i`. -/
theorem toEuclideanLin_pauliSiteX {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteX i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliXOp i := by
  ext ψ a
  rw [pauliSiteX_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliXOp_apply]
  cases a i <;> simp [finTwoEquiv]
/-- Bridge identifying `pauliSiteY i` via `Matrix.toEuclideanLin` with `pauliYOp i`. -/
theorem toEuclideanLin_pauliSiteY {n : ℕ} (i : Fin n) :
    Matrix.toEuclideanLin ((pauliSiteY i : Matrix.unitaryGroup (Fin n → Bool) ℂ) :
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ) = pauliYOp i := by
  ext ψ a
  rw [pauliSiteY_def, coe_pauliNUnitary, pauliBitMat_mul_eq_apply i _ _ (fun j hj ↦ by simp [hj]),
    pauliYOp_apply]
  cases a i <;> simp [finTwoEquiv]
end MultiQubitPauliGroup
end QuantumInformation
end
end

/-! Papers.arxiv_2607_21798.TensorHamiltonian -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The complete-graph spin Hamiltonian

The site matrices act on the computational basis of all bit strings. Cartesian axes are
numbered X, Y, Z, in that order. We distinguish the pair Hamiltonian of (1.1) from the
rescaled operator of (2.8).
-/

section

namespace Papers.arxiv_2607_21798

open QuantumInformation Matrix

/-- The usual Pauli matrix at site `i`, with eigenvalues ±1. -/
noncomputable def sitePauli {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ![(pauliSiteX i).val, (pauliSiteY i).val, (pauliSiteZ i).val] axis

/-- The axis indexed by 0 is the Pauli X matrix. -/
@[simp] theorem sitePauli_x {n : ℕ} (i : Fin n) :
    sitePauli 0 i = (pauliSiteX i).val := rfl

/-- The axis indexed by 1 is the Pauli Y matrix. -/
@[simp] theorem sitePauli_y {n : ℕ} (i : Fin n) :
    sitePauli 1 i = (pauliSiteY i).val := rfl

/-- The axis indexed by 2 is the Pauli Z matrix. -/
@[simp] theorem sitePauli_z {n : ℕ} (i : Fin n) :
    sitePauli 2 i = (pauliSiteZ i).val := rfl

/-- Spin one half along a Cartesian axis at one site. -/
noncomputable def siteSpin {n : ℕ} (axis : Fin 3) (i : Fin n) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (1 / 2 : ℂ) • sitePauli axis i

/-- The sum of local spins along a single axis. -/
noncomputable def collectiveSpin (n : ℕ) (axis : Fin 3) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ i, siteSpin axis i

/-- The sum of the three squared collective Cartesian spin operators. -/
noncomputable def totalSpinSquared (n : ℕ) :
    Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis, (collectiveSpin n axis) ^ 2

/-- Isotropic spin coupling summed over the unordered pairs of distinct sites. -/
noncomputable def pairInteraction (n : ℕ) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  ∑ axis : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
    if i < j then siteSpin axis i * siteSpin axis j else 0

/-- The unordered pair interaction in computational coordinates. -/
theorem pairInteraction_def (n : ℕ) :
    pairInteraction n = ∑ a : Fin 3, ∑ i : Fin n, ∑ j : Fin n,
      if i < j then siteSpin a i * siteSpin a j else 0 := by simp [pairInteraction]

/-- The ferromagnetic pair Hamiltonian in (1.1). -/
noncomputable def pairHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • pairInteraction n

/-- The shifted and doubled Casimir normalization used in (2.8). -/
noncomputable def workingHamiltonian (n : ℕ+) : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
  (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n

/-- The working Hamiltonian acts as minus the total-spin Casimir divided by the number of sites. -/
theorem workingHamiltonian_def (n : ℕ+) :
    workingHamiltonian n = (-(1 / (n : ℕ)) : ℂ) • totalSpinSquared n := by
  simp [workingHamiltonian]

private theorem sitePauli_mul_self {n : ℕ} (a : Fin 3) (i : Fin n) :
    sitePauli a i * sitePauli a i = 1 := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_one]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using pauliXOp_comp_self i
  · rw [sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using pauliYOp_comp_self i
  · rw [sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using pauliZOp_comp_self i

private theorem sitePauli_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (sitePauli a i) (sitePauli a j) := by
  change sitePauli a i * sitePauli a j = sitePauli a j * sitePauli a i
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same]
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, sitePauli_x]
    simpa only [← toEuclideanLin_pauliSiteX] using sub_eq_zero.mp (commutatorOp_pauliXOp i j)
  · rw [sitePauli_y, sitePauli_y]
    simpa only [← toEuclideanLin_pauliSiteY] using sub_eq_zero.mp (commutatorOp_pauliYOp i j)
  · rw [sitePauli_z, sitePauli_z]
    simpa only [← toEuclideanLin_pauliSiteZ] using sub_eq_zero.mp (commutatorOp_pauliZOp i j)

/-- The three Pauli jumps, with the spin normalization, are Hermitian. -/
theorem siteSpin_isHermitian {n : ℕ} (a : Fin 3) (i : Fin n) : (siteSpin a i).IsHermitian := by
  apply Matrix.IsHermitian.smul _ (by norm_num [IsSelfAdjoint] : IsSelfAdjoint (1 / 2 : ℂ))
  apply Matrix.isSymmetric_toEuclideanLin_iff.mp
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
  · rw [sitePauli_x, toEuclideanLin_pauliSiteX]
    exact isSymmetric_pauliXOp i
  · rw [sitePauli_y, toEuclideanLin_pauliSiteY]
    exact isSymmetric_pauliYOp i
  · rw [sitePauli_z, toEuclideanLin_pauliSiteZ]
    exact isSymmetric_pauliZOp i

/-- The collective spin along a fixed Cartesian axis is an observable. -/
theorem collectiveSpin_isHermitian (n : ℕ) (a : Fin 3) : (collectiveSpin n a).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun i _ ↦ siteSpin_isHermitian a i

/-- The squared total spin is Hermitian. -/
theorem totalSpinSquared_isHermitian (n : ℕ) : (totalSpinSquared n).IsHermitian :=
  isSelfAdjoint_sum Finset.univ fun a _ ↦ (collectiveSpin_isHermitian n a).pow 2

/-- The local spin components along a fixed axis commute. -/
theorem siteSpin_commute {n : ℕ} (a : Fin 3) (i j : Fin n) :
    Commute (siteSpin a i) (siteSpin a j) := by
  change siteSpin a i * siteSpin a j = siteSpin a j * siteSpin a i
  simp only [siteSpin, Matrix.smul_mul, Matrix.mul_smul, (sitePauli_commute a i j).eq]

/-- Each local Cartesian spin squares to one quarter times the identity. -/
theorem siteSpin_sq {n : ℕ} (a : Fin 3) (i : Fin n) :
    (siteSpin a i)^2 = (1 / 4 : ℂ) • 1 := by
  rw [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, sitePauli_mul_self, smul_smul]
  norm_num

/-- The one-site Casimir in Appendix A.3.1, embedded in an arbitrary number of sites. -/
theorem site_casimir {n : ℕ} (i : Fin n) :
    (∑ a, (siteSpin a i)^2) = (3 / 4 : ℂ) • 1 := by
  simp only [siteSpin_sq, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  module

private theorem sum_sq_expand {n : ℕ} {R : Type*} [Ring R]
    (f : Fin n → R) (hc : ∀ i j, Commute (f i) (f j)) :
    (∑ i, f i)^2 = (∑ i, f i ^ 2) +
      ((∑ i, ∑ j, if i < j then f i * f j else 0) +
       (∑ i, ∑ j, if i < j then f i * f j else 0)) := by
  classical
  let g (i j : Fin n) := if i < j then f i * f j else 0
  have h (i j : Fin n) :
      f i * f j = (if i = j then f i ^ 2 else 0) + (g i j + g j i) := by
    rcases lt_trichotomy i j with hij | rfl | hji
    · simp [g, hij, ne_of_lt hij, not_lt_of_gt hij]
    · simp [g, pow_two]
    · simp [g, hji, ne_of_gt hji, not_lt_of_gt hji, (hc i j).eq]
  rw [pow_two, Fintype.sum_mul_sum]
  have hsum :
      (∑ i, ∑ j, f i * f j) =
        ∑ i, ∑ j, ((if i = j then f i ^ 2 else 0) + (g i j + g j i)) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ h i j
  rw [hsum]
  simp_rw [Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j ↦ g j i)]
  simp [g]

/-- Expansion of total spin into the on-site Casimirs and unordered pair interactions. -/
theorem totalSpinSquared_eq (n : ℕ) :
    totalSpinSquared n = (3 * n / 4 : ℂ) • 1 + (2 : ℂ) • pairInteraction n := by
  unfold totalSpinSquared collectiveSpin pairInteraction
  have hex (a : Fin 3) := sum_sq_expand (siteSpin (n := n) a) (siteSpin_commute a)
  simp_rw [hex, siteSpin_sq, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ]
  module

/-- The two-site total spin consists of the two on-site Casimirs and twice the spin coupling. -/
theorem two_site_casimir :
    totalSpinSquared 2 = (3 / 2 : ℂ) • 1 +
      (2 : ℂ) • (∑ a : Fin 3, siteSpin a (0 : Fin 2) * siteSpin a (1 : Fin 2)) := by
  rw [totalSpinSquared_eq]
  norm_num [pairInteraction, Fin.sum_univ_two]

/-- Appendix A.3.3 as an equality of the matrices in the computational basis. -/
theorem pairHamiltonian_eq_casimir (n : ℕ+) :
    pairHamiltonian n =
      (3 / 8 : ℂ) • 1 - (1 / (2 * (n : ℕ)) : ℂ) • totalSpinSquared n := by
  rw [pairHamiltonian, totalSpinSquared_eq]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp
  ring

/-- Exact affine relation between the two Hamiltonians at the operator level. -/
theorem pairHamiltonian_eq_working (n : ℕ+) :
    pairHamiltonian n = (3 / 8 : ℂ) • 1 + (1 / 2 : ℂ) • workingHamiltonian n := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have hn : ((n : ℕ) : ℂ) ≠ 0 := by exact_mod_cast n.ne_zero
  match_scalars <;> field_simp

/-- Both normalizations in (1.1) and (2.8) define Hermitian Hamiltonians. -/
theorem hamiltonians_isHermitian (n : ℕ+) :
    (pairHamiltonian n).IsHermitian ∧ (workingHamiltonian n).IsHermitian := by
  rw [pairHamiltonian_eq_casimir, workingHamiltonian]
  have h := totalSpinSquared_isHermitian (n : ℕ)
  exact ⟨(Matrix.isHermitian_one.smul (by simp [IsSelfAdjoint])).sub
      (h.smul (by simp [IsSelfAdjoint])), h.smul (by simp [IsSelfAdjoint])⟩

end Papers.arxiv_2607_21798
end
end

/-! Papers.arxiv_2607_21798.Main -/
section
/-
Released under Apache 2.0 license as described in the file LICENSE.
-/
/-!
# The spectral-gap statements

The proof target is `WorkingGapStatement`, with Hamiltonian `−S_tot²/n` and inverse temperature
β in the Gibbs weight `exp(−β H)`. The pair Hamiltonian of Eq. (1.1) uses inverse temperature
`2 * β` for the same dynamics, as proved in `HamiltonianRescaling`.
The minimal positive eigenvalue is characterized by attainment and minimality. The inverse
system size is only evaluated at positive system sizes, and every asymptotic bound is taken
at fixed inverse temperature along the full positive-integer sequence.
-/

section

namespace Papers.arxiv_2607_21798

open Filter Asymptotics

/-- The Heisenberg-picture generator of Eq. (1.1) with all `3n` local spin jumps. -/
noncomputable def pairDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (pairHamiltonian n) (hamiltonians_isHermitian n).1
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β

/-- The generator for the rescaled Hamiltonian in Section 2, with identical local jumps. -/
noncomputable def workingDavies (n : ℕ+) (β : ℝ) :=
  daviesLinearMap (workingHamiltonian n) (hamiltonians_isHermitian n).2
    (fun j : Fin 3 × Fin (n : ℕ) ↦ siteSpin j.1 j.2) β

/-- The spectral gap is the least strictly positive eigenvalue of the dissipative operator `−L`. -/
def IsDaviesGap {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g

/-- Characterization of the spectral gap as the least positive eigenvalue of the dissipation. -/
theorem isDaviesGap_iff {M : Type*} [AddCommGroup M] [Module ℂ M] (L : M →ₗ[ℂ] M) (g : ℝ) :
    IsDaviesGap L g ↔ IsLeast {r : ℝ | 0 < r ∧ Module.End.HasEigenvalue (-L) (r : ℂ)} g := Iff.rfl

/-- A gap satisfying the definition is positive and is an actual eigenvalue. -/
theorem IsDaviesGap.eigenvalue {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g : ℝ} (h : IsDaviesGap L g) :
    0 < g ∧ Module.End.HasEigenvalue (-L) (g : ℂ) := h.1

/-- The minimum characterization determines at most one gap. -/
theorem IsDaviesGap.unique {M : Type*} [AddCommGroup M] [Module ℂ M]
    {L : M →ₗ[ℂ] M} {g h : ℝ} (hg : IsDaviesGap L g) (hh : IsDaviesGap L h) : g = h :=
  IsLeast.unique hg hh

/-- The three size-asymptotic clauses of Theorem 1.1 for the specified sequence of gaps. -/
def GapRegimes (β : ℝ) (gap : ℕ+ → ℝ) : Prop :=
  (β < 2 → gap =Θ[atTop] (fun _ ↦ (1 : ℝ))) ∧
  (2 < β → gap =Θ[atTop] (fun n ↦ (((n : ℕ) : ℝ))⁻¹)) ∧
  (β = 2 → (fun n : ℕ+ ↦ (((n : ℕ) : ℝ))⁻¹) =O[atTop] gap ∧
    gap =O[atTop] (fun n ↦ (Real.sqrt (n : ℕ))⁻¹))

/-- Literal reading of Theorem 1.1 in Eq. (1.1) units, recorded for the source audit. -/
def PrintedGapStatement : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ gap : ℕ+ → ℝ, (∀ n, IsDaviesGap (pairDavies n β) (gap n)) ∧
    GapRegimes β gap

/-- The main proof target. Here β is measured in the units of the Hamiltonian `−S_tot²/n`. -/
def WorkingGapStatement : Prop :=
  ∀ β : ℝ, 0 ≤ β → ∃ gap : ℕ+ → ℝ, (∀ n, IsDaviesGap (workingDavies n β) (gap n)) ∧
    GapRegimes β gap

end Papers.arxiv_2607_21798
end
end

/-! PhysicalGenerator -/
section
namespace HeisenbergPort
open Matrix QuantumInformation Papers.arxiv_2607_21798
open scoped Matrix

private theorem pauli_single_entry {n : ℕ} (i : Fin n) (u v : Fin n → Bool)
    (huv : ∀ j ≠ i, u j = false ∧ v j = false) (a b : Fin n → Bool) :
    pauliNMat 0 u v a b =
      if ∀ j ≠ i, a j = b j then
        pauliBitMat (u i) (v i) (finTwoEquiv.symm (a i)) (finTwoEquiv.symm (b i)) else 0 := by
  classical
  rw [pauliNMat_def, pauliPhase_zero, one_mul]
  by_cases h : ∀ j ≠ i, a j = b j
  · rw [if_pos h]
    apply Finset.prod_eq_single i
    · intro j _ hji
      simp [huv j hji, h j hji]
    · simp
  · rw [if_neg h]
    push Not at h
    obtain ⟨j, hji, hab⟩ := h
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [huv j hji, hab]

theorem pauliAt_eq_sitePauli {n : ℕ} (i : Fin n) (a : Fin 3) :
    MFHeisGibbs.pauliAt i a = sitePauli a i := by
  ext x y
  rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl <;>
    simp only [sitePauli_x, sitePauli_y, sitePauli_z, pauliSiteX_def, pauliSiteY_def,
      pauliSiteZ_def, coe_pauliNUnitary, MFHeisGibbs.pauliAt, Matrix.of_apply] <;>
    rw [pauli_single_entry i _ _ (by intro j hj; simp [hj])] <;>
    split_ifs <;> first | rfl | (cases hx : x i <;> cases hy : y i <;> simp [MFHeisGibbs.pauli, finTwoEquiv])

theorem spinAt_eq_siteSpin {n : ℕ} (i : Fin n) (a : Fin 3) :
    DaviesMFHeis.spinAt i a = siteSpin a i := by
  rw [siteSpin, ← pauliAt_eq_sitePauli]
  ext x y
  simp only [DaviesMFHeis.spinAt, DaviesMFHeis.siteOp, MFHeisGibbs.pauliAt, Matrix.of_apply,
    Matrix.smul_apply]
  split_ifs <;> simp

theorem Stot_eq_collectiveSpin (n : ℕ) (a : Fin 3) :
    MFHeisGibbs.Stot n a = collectiveSpin n a := by
  simp [MFHeisGibbs.Stot, collectiveSpin, siteSpin, Finset.smul_sum, pauliAt_eq_sitePauli]

theorem Hn_eq_workingHamiltonian (n : ℕ+) :
    MFHeisGibbs.Hn n = workingHamiltonian n := by
  simp [MFHeisGibbs.Hn, workingHamiltonian_def, totalSpinSquared, Stot_eq_collectiveSpin, pow_two]

theorem daviesGen_eq_daviesLinearMap {d k : Type} [Fintype d] [DecidableEq d] [Fintype k]
    {H : Matrix d d ℂ} (hH : H.IsHermitian) (A : k → Matrix d d ℂ) (β : ℝ) :
    DaviesMFHeis.daviesGen hH (DaviesMFHeis.metropolis β) A = daviesLinearMap H hH A β := by
  apply LinearMap.ext
  intro X
  rw [daviesGen_action, bohrFrequencies_subtype, daviesLinearMap_apply]
  have levels : energyLevels H hH = MFHeisGibbs.specFinset hH := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, hH.spectrum_real_eq_range_eigenvalues]
    simp [MFHeisGibbs.specFinset]
  unfold hamiltonianDavies
  rw [levels]
  simp only [sectorDavies, sectorFrequencies, sectorComponent,
    PaperLib.Matrix.eigenspaceProj_def, bohrComponent_subtype]

theorem Lloc_eq_workingDavies (β : ℝ) (n : ℕ+) :
    DaviesMFHeis.Lloc β n = workingDavies n β := by
  unfold DaviesMFHeis.Lloc
  rw [daviesGen_eq_daviesLinearMap]
  simp_rw [spinAt_eq_siteSpin]
  have congH {H K : MFHeisGibbs.Op n} (h : H = K) (hH : H.IsHermitian)
      (hK : K.IsHermitian) (J : Fin (n : ℕ) × Fin 3 → MFHeisGibbs.Op n) :
      daviesLinearMap H hH J β = daviesLinearMap K hK J β := by subst K; rfl
  rw [congH (Hn_eq_workingHamiltonian n) _ (hamiltonians_isHermitian n).2]
  apply LinearMap.ext
  intro X
  simp only [workingDavies, daviesLinearMap_apply, hamiltonianDavies, sectorDavies,
    Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro w _
  congr 1
  rw [Finset.sum_comm]

end HeisenbergPort
end

/-! phase.GaussianGeneratorLimits -/
section
open Filter Topology Matrix MFHeisGibbs Papers.arxiv_2607_21798
namespace PhaseDiagram

private noncomputable def kernelTransition (n : ℕ) (k : ℝ → ℝ → ℝ) : Module.End ℂ (Op n) :=
  ∑ i : Fin n, ∑ a : Fin 3, ∑ ν ∈ bohr n, ∑ μ ∈ bohr n,
    (k ν μ : ℂ) • conjMap (sig i a ν)ᴴ (sig i a μ)

private theorem paired_limit {f : ℝ → ℂ} {s : ℝ} {n : ℕ} {l : Filter ℝ} {k : ℝ → ℝ → ℝ}
    (h : ∀ ν μ, Tendsto (fun β => oftKernel β s f ν μ) l (𝓝 (k ν μ))) (X : Op n) :
    Tendsto (fun β => LF β s f n X) l (𝓝 (lindbladOf (kernelTransition n k) X)) := by
  apply lindblad_tendsto _ X
  intro Y
  simp only [transF, kernelTransition, LinearMap.sum_apply, LinearMap.smul_apply]
  apply tendsto_finsetSum; intro i _
  apply tendsto_finsetSum; intro a _
  apply tendsto_finsetSum; intro ν _
  apply tendsto_finsetSum; intro μ _
  exact ((Complex.continuous_ofReal.tendsto _).comp (h ν μ)).smul tendsto_const_nhds

private theorem diagonal_kernel (n : ℕ) (d : ℝ → ℝ) :
    kernelTransition n (fun ν μ => if μ = ν then d ν else 0) = transD d n := by
  classical
  unfold kernelTransition transD
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  apply Finset.sum_congr rfl; intro ν hν
  rw [Finset.sum_eq_single ν]
  · simp [sandwich]
  · intro μ _ hμ; simp [hμ]
  · exact fun h => (h hν).elim

theorem oft_zero_temperature {f : ℝ → ℂ} {c₀ cm s : ℝ} (hs : 0 < s) (hf : IsKMSFilter f)
    (h0 : f 0 = c₀) (hm : Tendsto f atBot (𝓝 (cm : ℂ))) (n : ℕ) (X : Op n) :
    Tendsto (fun β => LF β s f n X) atTop (𝓝 (LFinf cm (bSigma s f) n X)) := by
  simpa only [diagonal_kernel, LFinf] using paired_limit (oft_kernel_cold hs hf h0 hm) X

private theorem sum_components {n : ℕ} (i : Fin n) (a : Fin 3) : ∑ ν ∈ bohr n, sig i a ν = pauliAt i a := by
  have lev : energyLevels (Hn n) (Hn_isHermitian n) = specFinset (Hn_isHermitian n) := by
    apply Finset.coe_injective
    rw [energyLevels_eq_spectrum, (Hn_isHermitian n).spectrum_real_eq_range_eigenvalues]
    simp [specFinset]
  have freq : bohrFrequencies (Hn n) (Hn_isHermitian n) = bohr n := by
    change Finset.univ.image (fun p : energyLevels (Hn n) (Hn_isHermitian n) × energyLevels (Hn n) (Hn_isHermitian n) => (p.1 : ℝ) - (p.2 : ℝ)) = _
    rw [lev]
    exact (HeisenbergPort.bohrFrequencies_subtype _).symm
  have h := sum_bohrComponent (Hn n) (Hn_isHermitian n) (pauliAt i a)
  rw [freq] at h
  simpa only [sig, mission_bohr_component] using h

private theorem constant_kernel (n : ℕ) (b : ℝ) : kernelTransition n (fun _ _ => b) =
    (b : ℂ) • ∑ i : Fin n, ∑ a : Fin 3, sandwich (pauliAt i a) := by
  ext1 Y
  simp only [kernelTransition, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro a _
  simp only [← Finset.smul_sum]
  apply congrArg (_ • ·)
  change (∑ ν ∈ bohr n, ∑ μ ∈ bohr n, (sig i a ν)ᴴ * Y * sig i a μ) = (pauliAt i a)ᴴ * Y * pauliAt i a
  simp only [← Finset.mul_sum, sum_components, ← Finset.sum_mul, ← Matrix.conjTranspose_sum]

private theorem local_pauli_sq {n : ℕ} (i : Fin n) (a : Fin 3) : pauliAt i a * pauliAt i a = 1 := by
  have h := congrArg ((4:ℂ) • ·) (siteSpin_sq a i)
  rw [HeisenbergPort.pauliAt_eq_sitePauli]
  norm_num [siteSpin, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul] at h
  exact h

private theorem pauli_dissipator {n : ℕ} (i : Fin n) (a : Fin 3) : lindbladLinear n (sandwich (pauliAt i a)) =
    conjMap (pauliAt i a) (pauliAt i a) - LinearMap.id := by
  ext1 Y
  simp [lindbladLinear, lindbladOf, sandwich, conjMap, (pauliAt_isHermitian i a).eq, local_pauli_sq,
    ← two_smul ℂ, smul_smul]

theorem oft_infinite_temperature {f : ℝ → ℂ} {s : ℝ} (hs : 0 < s) (hf : IsKMSFilter f)
    (n : ℕ) (X : Op n) : Tendsto (fun β => LF β s f n X) (𝓝[>] 0) (𝓝 (LF0 s f n X)) := by
  have h := paired_limit (oft_kernel_hot hs hf) X
  rw [constant_kernel] at h
  change Tendsto _ _ (𝓝 (lindbladLinear n _ X)) at h
  simpa only [map_smul, map_sum, pauli_dissipator, LF0] using h

end PhaseDiagram
end

open Filter Topology MFHeisGibbs

theorem solution :
    (∀ (f : ℝ → ℂ) (c₀ cm : ℝ), IsKMSFilter f → f 0 = c₀ → Tendsto f atBot (𝓝 (cm : ℂ)) →
      0 < c₀ → c₀ ≤ cm → cm ≤ 1 → ∀ s : ℝ, 0 < s → ∀ (n : ℕ), 2 ≤ n → ∀ X : Op n,
        Tendsto (fun β : ℝ => LC β f n X) atTop (𝓝 (LCinf c₀ cm n X)) ∧
        Tendsto (fun β : ℝ => LD β f n X) atTop (𝓝 (LDinf c₀ cm n X)) ∧
        Tendsto (fun β : ℝ => LF β s f n X) atTop (𝓝 (LFinf cm (bSigma s f) n X))) ∧
    (∀ f : ℝ → ℂ, IsKMSFilter f → ∀ s : ℝ, 0 < s → ∀ (n : ℕ), 2 ≤ n → ∀ X : Op n,
        Tendsto (fun β : ℝ => LF β s f n X) (𝓝[>] 0) (𝓝 (LF0 s f n X))) := by
  constructor
  · intro f c₀ cm hf h0 hm _ _ _ s hs n _ X
    exact ⟨PhaseDiagram.coherent_zero_temperature hf.1 h0 hm n X,
      PhaseDiagram.davies_zero_temperature hf.1 h0 hm n X,
      PhaseDiagram.oft_zero_temperature hs hf h0 hm n X⟩
  · intro f hf s hs n _ X
    exact PhaseDiagram.oft_infinite_temperature hs hf n X

