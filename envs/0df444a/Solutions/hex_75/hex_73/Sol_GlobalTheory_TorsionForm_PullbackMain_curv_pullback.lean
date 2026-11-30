-- Prove2me | solution 1 for GlobalTheory.TorsionForm.PullbackMain.curv_pullback
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:57:14.484317+00:00
-- url     : https://prove2.me/submissions/642cddbb-1f01-45dc-b294-b1cd0ae62a4a

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_70.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiableStatement
import Definitions.hex_fd.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NablaPieceSmoothStatement
import Definitions.hex_97.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarPlusAdjointSmoothStatement
import Definitions.hex_45.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialPullbackDifferentiableStatement
import Definitions.hex_0b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorialFormPullbackSplitStatement
import Definitions.hex_74.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondDerivativeHolomorphicSymmStatement
import Definitions.hex_c5.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SliceContDiff
import Theorems.hex_bb.hex_b4.Thm_GlobalTheory_T_connection_pullback_differentiable
import Theorems.hex_f5.hex_13.Thm_GlobalTheory_T_dbar_plus_adjoint_smooth
import Theorems.hex_3a.hex_39.Thm_GlobalTheory_T_nabla_piece_smooth
import Theorems.hex_38.hex_a9.Thm_GlobalTheory_T_second_derivative_holomorphic_symm
import Theorems.hex_52.hex_ae.Thm_GlobalTheory_T_tensorial_form_pullback_split
import Theorems.hex_cb.hex_66.Thm_GlobalTheory_T_tensorial_pullback_differentiable
import Theorems.hex_29.hex_7f.Thm_GlobalTheory_TorsionForm_Pullback_isLinearMap_nabPiece
import Theorems.hex_27.hex_f8.Thm_GlobalTheory_TorsionForm_Pullback_nabAnti_I
import Theorems.hex_9f.hex_c2.Thm_GlobalTheory_TorsionForm_Pullback_nabAnti_add
import Theorems.hex_40.hex_54.Thm_GlobalTheory_TorsionForm_Pullback_nabHol_I
import Theorems.hex_38.hex_10.Thm_GlobalTheory_TorsionForm_Pullback_nabHol_add
import Theorems.hex_f0.hex_d4.Thm_GlobalTheory_TorsionForm_Pullback_nabPiece_zero
import Theorems.hex_89.hex_c4.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add
import Theorems.hex_71.hex_51.Thm_GlobalTheory_TorsionForm_Pullback_superconn_add_vec
import Theorems.hex_0d.hex_32.Thm_GlobalTheory_TorsionForm_Pullback_superconn_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.PullbackMain
namespace GlobalTheory.TorsionForm.PullbackMain
theorem _root_.solution {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup E'] [NormedSpace ℂ E'] [FiniteDimensional ℂ E'] {g n : ℕ} {B : Set E}
    {τ : E → Matrix (Fin g) (Fin g) ℂ} {h : Pt E g → ℝ}
    (hτ : IsPeriodMap B τ) (hh : ContDiffOn ℝ ∞ h (cov B g)) (hpos : ∀ P ∈ cov B g, 0 < h P)
    {B' : Set E'} {φ : E' → E} (hB' : IsOpen B') (hφ : DifferentiableOn ℂ φ B') (hmap : MapsTo φ B' B)
    (β : Fin n → E') {b : E'} (hb : b ∈ B') (u : ℝ) {f : (Fin g → ℂ) → Ext (n + n + g)}
    (hf : ContDiff ℝ ∞ f) (z : Fin g → ℂ) :
    curv (τ ∘ φ) (fun P => h (φ P.1, P.2)) β b u f z =
      curv τ h (fun i => fderiv ℂ φ b (β i)) (φ b) u f z := by
  classical
  set β'' : Fin n → E := fun i => fderiv ℂ φ b (β i) with hβ''
  set s0 : Pt E g → Ext (n + n + g) := fun Q => f Q.2 with hs0def
  set s1 := superconn τ h β'' u s0 with hs1def
  set R : Pt E' g → Ext (n + n + g) := fun P =>
    ∑ i, nabPiece τ h s0 (φ P.1, P.2) i (fderiv ℂ φ P.1 (β i) - fderiv ℂ φ b (β i)) with hRdef
  have hopen : IsOpen (cov B g) := hτ.1.prod isOpen_univ
  have hmem : ∀ P : Pt E' g, P.1 ∈ B' → ((φ P.1, P.2) : Pt E g) ∈ cov B g :=
    fun P hP => ⟨hmap hP, trivial⟩
  have hτd : ∀ c ∈ B, ∀ i j, DifferentiableAt ℂ (fun b => τ b i j) c :=
    fun c hc i j => (hτ.2.1 i j).differentiableAt (hτ.1.mem_nhds hc)
  have hφd : ∀ c ∈ B', DifferentiableAt ℂ φ c := fun c hc => hφ.differentiableAt (hB'.mem_nhds hc)
  have hdiff : ∀ {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {F : Pt E g → W},
      ContDiffOn ℝ ∞ F (cov B g) → ∀ Q ∈ cov B g, DifferentiableAt ℝ F Q :=
    fun hF Q hQ => (hF.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hQ)
  have hs0 : ContDiffOn ℝ ∞ s0 (cov B g) := (hf.comp contDiff_snd).contDiffOn
  have hs1 : ContDiffOn ℝ ∞ s1 (cov B g) := by
    have e : s1 = fun Q => ∑ i, nabPiece τ h s0 Q i (β'' i) +
        (Real.sqrt u : ℂ) • (dbarV s0 Q + dbarAdj τ h s0 Q) := rfl
    rw [e]
    exact (ContDiffOn.sum fun i _ => GlobalTheory.T.nabla_piece_smooth B τ h s0 hτ hh hpos hs0 i (β'' i)).add
      ((GlobalTheory.T.dbar_plus_adjoint_smooth B τ h s0 hτ hh hpos hs0).const_smul _)
  have step1 : ∀ P : Pt E' g, P.1 ∈ B' →
      superconn (τ ∘ φ) (fun P => h (φ P.1, P.2)) β u (fun P => f P.2) P = s1 (φ P.1, P.2) + R P := by
    intro P hP
    have := GlobalTheory.T.connection_pullback_differentiable τ h φ β u s0 P (hφd _ hP) (hτd _ (hmap hP)) (hdiff hh _ (hmem P hP))
      (hpos _ (hmem P hP)).ne' (hdiff hs0 _ (hmem P hP))
    rw [show (fun P : Pt E' g => f P.2) = fun Q => s0 (φ Q.1, Q.2) from rfl, this]
    have e : (fun i => fderiv ℂ φ P.1 (β i)) =
        fun i => β'' i + (fderiv ℂ φ P.1 (β i) - fderiv ℂ φ b (β i)) := by
      funext i; simp [β'']
    rw [e, superconn_add_vec]
  have hev : superconn (τ ∘ φ) (fun P => h (φ P.1, P.2)) β u (fun P => f P.2) =ᶠ[𝓝 (b, z)]
      fun P => s1 (φ P.1, P.2) + R P := by
    filter_upwards [(hB'.prod isOpen_univ).mem_nhds
      (show (b, z) ∈ B' ×ˢ (univ : Set (Fin g → ℂ)) from ⟨hb, trivial⟩)] with P hP using step1 P hP.1
  have hφev : ∀ᶠ c in 𝓝 b, DifferentiableAt ℂ φ c := by
    filter_upwards [hB'.mem_nhds hb] with c hc using hφd c hc
  have hC1 := GlobalTheory.T.tensorial_pullback_differentiable (fun i Q v => nabPiece τ h s0 Q i v) φ β b z
    (fun i Q => isLinearMap_nabPiece τ h s0 Q i)
    (fun i v => hdiff (GlobalTheory.T.nabla_piece_smooth B τ h s0 hτ hh hpos hs0 i v) _ (hmem (b, z) hb)) hφev
  have hRd : DifferentiableAt ℝ R (b, z) := hC1.1
  have hRf : ∀ w : Pt E' g, fderiv ℝ R (b, z) w = ∑ i, (wedge (dt g i)
      (nabHol τ h s0 (φ b, z) (fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b w.1)) +
      wedge (dtb g i) (nabAnti τ s0 (φ b, z) (fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b w.1))) :=
    hC1.2
  have hR0 : R (b, z) = 0 := by simp [R, nabPiece_zero]
  have hΦ : DifferentiableAt ℝ (fun P : Pt E' g => ((φ P.1, P.2) : Pt E g)) (b, z) :=
    (((hφd b hb).restrictScalars ℝ).comp _ differentiableAt_fst).prodMk differentiableAt_snd
  have hs1Φ : DifferentiableAt ℝ (fun P : Pt E' g => s1 (φ P.1, P.2)) (b, z) :=
    DifferentiableAt.comp (g := s1) (f := fun P : Pt E' g => ((φ P.1, P.2) : Pt E g)) (b, z)
      (hdiff hs1 _ (hmem (b, z) hb)) hΦ
  have hψ : ∀ i k, fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b (β k) =
      fderiv ℂ (fun c => fderiv ℂ φ c (β k)) b (β i) := fun i k => GlobalTheory.T.second_derivative_holomorphic_symm φ b (β i) (β k) hφev
  unfold curv
  rw [superconn_congr _ _ _ _ hev, superconn_add _ _ _ _ hs1Φ hRd,
    GlobalTheory.T.connection_pullback_differentiable τ h φ β u s1 (b, z) (hφd _ hb) (hτd _ (hmap hb)) (hdiff hh _ (hmem _ hb))
      (hpos _ (hmem _ hb)).ne' (hdiff hs1 _ (hmem _ hb)),
    GlobalTheory.T.tensorial_form_pullback_split (τ ∘ φ) (fun P => h (φ P.1, P.2)) β u R (b, z) (nabHol τ h s0 (φ b, z))
      (nabAnti τ s0 (φ b, z)) (fun i => fderiv ℂ (fun c => fderiv ℂ φ c (β i)) b)
      (nabHol_add τ h s0 _) (nabHol_I τ h s0 _) (nabAnti_add τ s0 _) (nabAnti_I τ s0 _) hψ hR0 hRf,
    add_zero]
end GlobalTheory.TorsionForm.PullbackMain
