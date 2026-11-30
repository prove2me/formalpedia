-- Prove2me | solution 1 for GlobalTheory.SuperconnDiff.superconn_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:29:12.428771+00:00
-- url     : https://prove2.me/submissions/b54296ea-dc8e-4563-b122-72bc2b05bc4f

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_c2.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormClosedOnCover
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Theorems.hex_f4.hex_1a.Thm_GlobalTheory_SuperconnDiff_wedge_at
import Theorems.hex_4d.hex_da.Thm_GlobalTheory_SuperconnDiff_contr_at
import Theorems.hex_81.hex_1b.Thm_GlobalTheory_SuperconnDiff_fderiv_at
import Theorems.hex_ea.hex_0e.Thm_GlobalTheory_SuperconnDiff_differentiableAt_d01_comp_of_differentiableAt
import Theorems.hex_a5.hex_55.Thm_GlobalTheory_SuperconnDiff_differentiableAt_d10_comp_of_differentiableAt
import Theorems.hex_8e.hex_77.Thm_GlobalTheory_SuperconnDiff_inv_at
import Theorems.hex_b2.hex_54.Thm_GlobalTheory_SuperconnDiff_fderiv_per_apply
import Theorems.hex_e2.hex_18.Thm_GlobalTheory_SuperconnDiff_comp_fst
import Theorems.hex_f2.hex_d1.Thm_GlobalTheory_FlatClosed_contDiffAt_flat
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SCV_contDiffAt_of_differentiableOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SuperconnDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ}
variable [FiniteDimensional ℂ E] {m : ℕ}
namespace GlobalTheory.SuperconnDiff
theorem _root_.solution {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ} {M : Submodule ℤ (Fl g)}
    {j : Fl g → Pt E g → ℂ} {h : Pt E g → ℝ} (hD : IsDatum B τ M j h) (β : Fin m → E) {b : E}
    (hb : b ∈ B) (s : Pt E g → Ext (m + m + g)) (hs : ContDiff ℝ ∞ s) (u : ℝ)
    (z : Fin g → ℂ) : DifferentiableAt ℝ (superconn τ h β u s) (b, z) := by
  obtain ⟨hτ, -, -, hh⟩ := hD
  have hP : ((b, z) : Pt E g) ∈ cov B g := ⟨hb, trivial⟩
  have hcov : cov B g ∈ 𝓝 ((b, z) : Pt E g) := (hτ.1.prod isOpen_univ).mem_nhds hP
  have hBn : B ∈ 𝓝 b := hτ.1.mem_nhds hb
  have hsd : DifferentiableAt ℝ s (b, z) := (hs.differentiable (by simp)).differentiableAt
  have hds : DifferentiableAt ℝ (fderiv ℝ s) (b, z) := fderiv_at hs.contDiffAt
  have hlog : ContDiffAt ℝ ∞ (fun Q : Pt E g => (Real.log (h Q) : ℂ)) (b, z) :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp (b, z)
      ((hh.1.contDiffAt hcov).log (hh.2.1 _ hP).ne')
  have hdlog := fderiv_at hlog
  have hτc : ∀ k l, ContDiffAt ℂ ∞ (fun b' => τ b' k l) b := fun k l =>
    GlobalTheory.SCV.contDiffAt_of_differentiableOn (hτ.2.1 k l) hBn ∞
  have him : ∀ k l, ContDiffAt ℝ ∞ (fun b' => imPart τ b' k l) b := fun k l =>
    (Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff).contDiffAt.comp b
      ((hτc k l).restrict_scalars ℝ)
  have hdet : (imPart τ b).det ≠ 0 := by
    have e : imPart τ b = Complex.ofRealHom.mapMatrix ((τ b).map Complex.im) := by
      ext k l
      simp [imPart]
    rw [e, ← RingHom.map_det]
    exact Complex.ofReal_ne_zero.2 (hτ.2.2 b hb).2.det_pos.ne'
  have hinvP : ∀ k l, DifferentiableAt ℝ (fun Q : Pt E g => (imPart τ Q.1)⁻¹ k l) (b, z) :=
    fun k l => by
      exact comp_fst ((inv_at him hdet k l).differentiableAt (by simp))
  have himP : ∀ k l, DifferentiableAt ℝ (fun Q : Pt E g => imPart τ Q.1 k l) (b, z) :=
    fun k l => by
      exact comp_fst ((him k l).differentiableAt (by simp))
  have hflat : DifferentiableAt ℝ (flat τ) (b, z) :=
    (GlobalTheory.FlatClosed.contDiffAt_flat hτ hP).differentiableAt (by simp)
  have hhor : ∀ v : E, DifferentiableAt ℝ (fun Q : Pt E g => hor τ Q v) (b, z) := by
    intro v
    have key : (fun Q : Pt E g => hor τ Q v) =ᶠ[𝓝 (b, z)] fun Q => (v, fun k =>
        ∑ l, ((flat τ Q (Sum.inl l) : ℝ) : ℂ) * fderiv ℂ (fun b' => τ b' l k) Q.1 v) := by
      filter_upwards [hcov] with Q hQ
      simp only [hor]
      rw [fderiv_per_apply (fun k l => (hτ.2.1 k l).differentiableAt (hτ.1.mem_nhds hQ.1))]
    refine DifferentiableAt.congr_of_eventuallyEq ?_ key
    refine DifferentiableAt.prodMk (differentiableAt_const v) (differentiableAt_pi.2 fun k => ?_)
    refine DifferentiableAt.fun_sum fun l _ => DifferentiableAt.fun_mul ?_ ?_
    · exact Complex.ofRealCLM.differentiableAt.comp (b, z) (differentiableAt_pi.1 hflat (Sum.inl l))
    · have h1 : DifferentiableAt ℂ (fderiv ℂ (fun b' => τ b' l k)) b :=
        ((hτc l k).fderiv_right (m := 1) (by norm_cast)).differentiableAt one_ne_zero
      exact comp_fst ((h1.clm_apply (differentiableAt_const v)).restrictScalars ℝ)
  have hnab : ∀ v : Pt E g → Pt E g, DifferentiableAt ℝ v (b, z) →
      DifferentiableAt ℝ (fun Q => pointDifference h s Q (v Q)) (b, z) := fun v hv =>
    (differentiableAt_d10_comp_of_differentiableAt (p := fun Q => Q) hds differentiableAt_id hv).fun_add
      ((differentiableAt_d10_comp_of_differentiableAt (p := fun Q => Q) hdlog differentiableAt_id hv).fun_smul hsd)
  have hconn : ∀ v : E, DifferentiableAt ℝ (fun Q : Pt E g => connForm τ Q.1 v (s Q)) (b, z) := by
    intro v
    simp only [connForm]
    refine DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun c _ =>
      DifferentiableAt.fun_smul ?_ (wedge_at _ (contr_at _ hsd))
    simp only [Matrix.mul_apply, Matrix.of_apply]
    exact DifferentiableAt.fun_sum fun k _ =>
      (differentiableAt_d01_comp_of_differentiableAt (p := fun Q : Pt E g => Q.1) (fderiv_at (him a k)) (comp_fst differentiableAt_id)
        (differentiableAt_const v)).fun_mul (hinvP k c)
  show DifferentiableAt ℝ (fun P => nablaE τ h β s P +
    (Real.sqrt u : ℂ) • (dbarV s P + dbarAdj τ h s P)) (b, z)
  simp only [nablaE, dbarV, dbarAdj]
  refine DifferentiableAt.fun_add ?_ ((DifferentiableAt.fun_add ?_ ?_).fun_const_smul _)
  · exact DifferentiableAt.fun_sum fun i _ => (wedge_at _ (hnab _ (hhor (β i)))).fun_add
      (wedge_at _ ((differentiableAt_d01_comp_of_differentiableAt (p := fun Q => Q) hds differentiableAt_id (hhor (β i))).fun_add
        (hconn (β i))))
  · exact DifferentiableAt.fun_sum fun a _ => wedge_at _
      (differentiableAt_d01_comp_of_differentiableAt (p := fun Q => Q) hds differentiableAt_id (differentiableAt_const _))
  · exact (DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun c _ =>
      ((himP a c).const_mul 2).fun_smul (contr_at _ (hnab _ (differentiableAt_const _)))).fun_neg
end GlobalTheory.SuperconnDiff
