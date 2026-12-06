-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.fibre_step
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:36:26.886018+00:00
-- url     : https://prove2.me/submissions/82c2883f-fbeb-4832-9b49-999ab808e080

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d6.hex_e8.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermTopC
import Definitions.hex_02.hex_fa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutGermLowFibre
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_3b.hex_f7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutFpmDecay
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_87.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopForm
import Theorems.hex_4a.hex_75.Thm_Formalism_FourierDecayAlt_P_CutBP_GT_top_level_fibre
import Theorems.hex_35.hex_e3.Thm_Formalism_FourierDecayAlt_P_CutBP_glFibre
import Theorems.hex_c0.hex_cb.Thm_Formalism_FourierDecayAlt_P_CutBP_isLocPt_ptJ
import Theorems.hex_d3.hex_5e.Thm_Formalism_FourierDecayAlt_P_CutBP_ptJ_snoc
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants Filter Topology MeasureTheory
noncomputable section
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
theorem solution (hA : P5.ThmPActual) (p : KB.Pl P Wp Wq) (X : B.Mat P.k P.r → (Wq →L[ℂ] Wp)) (Y : Finset ℝ)
    (w : List C.Letter) (Cb : ℝ) (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) (hX : KB.CptCoef p.T.base X)
    (hw : TBB.AdmW P p.l0 Y w) (j : ℕ) (hj : j ≤ P.r) (c : Fin j → ℂ) (hc : ∀ l, c l ≠ 0) :
    Integrable (fun t : ℂ => EE p X w (j + 1) (Fin.snoc (α := fun _ => ℂ) c t)) ∧
      EE p X w j c = ∫ t : ℂ, EE p X w (j + 1) (Fin.snoc (α := fun _ => ℂ) c t) := by
  have hl := isLocPt_ptJ c hc
  have key : Integrable (fun t : ℂ => TBB.NP p (fun _ => 1) X (j + 1) w (ptJ c ++ [((1 : ℕ), t)])
      (ptJ c ++ [((1 : ℕ), t)])) ∧
      ∫ t : ℂ, TBB.NP p (fun _ => 1) X (j + 1) w (ptJ c ++ [((1 : ℕ), t)]) (ptJ c ++ [((1 : ℕ), t)]) =
        TBB.NP p (fun _ => 1) X j w (ptJ c) (ptJ c) := by
    rcases Nat.lt_or_ge j P.r with hjr | hjr
    · exact glFibre hA Wp Wq P p (fun _ => 1) X Y w.length Cb hCb hX (fun _ => one_pos) j hjr w hw le_rfl
        (ptJ c) (ptJ c) hl hl
    · have hje : j = P.r := le_antisymm hj hjr
      subst hje
      obtain ⟨h1, h2⟩ := GT.top_level_fibre hA Wp Wq P p (fun _ => 1) X w Cb hCb hX hw.1 (ptJ c) (ptJ c) hl hl
      exact ⟨h1, h2.symm⟩
  obtain ⟨hint, heq⟩ := key
  have e : ∀ t : ℂ, EE p X w (j + 1) (Fin.snoc (α := fun _ => ℂ) c t) =
      (TBB.NP p (fun _ => 1) X (j + 1) w (ptJ c ++ [((1 : ℕ), t)]) (ptJ c ++ [((1 : ℕ), t)])).re := by
    intro t
    unfold EE TBB.Ew
    rw [ptJ_snoc]
  simp_rw [e]
  refine ⟨hint.re, ?_⟩
  unfold EE TBB.Ew
  rw [← heq]
  exact (integral_re hint).symm
