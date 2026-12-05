-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.limEvT_of_cut
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:59:38.921473+00:00
-- url     : https://prove2.me/submissions/11023670-e92d-47aa-9345-2ce269a9ca80

import Definitions.hex_f6.hex_15.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimET
import Definitions.hex_73.hex_e4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimEvT
import Theorems.hex_9a.hex_b0.Thm_Formalism_FourierDecayAlt_P_CutBP_residual_pairing_eq_integral
import Theorems.hex_f9.hex_da.Thm_Formalism_FourierDecayAlt_P_JCTx6_Link2_ckOn_cutF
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
theorem solution (p : KB.Pl P Wp Wq) {χ : ℝ → ℝ} (hχ : C6.IsCut0 χ) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)}
    (hF : B.CkOn ⊤ (B.GV P.k P.r) F) (Y : Finset ℝ) (N : ℕ)
    (hP : ∀ w, TBB.AdmW P p.l0 Y w → w.length ≤ N → PtwCut p χ F w)
    (hD : ∀ w, TBB.AdmW P p.l0 Y w → w.length ≤ N → DomCut p χ F w) : LimEvT p χ F Y N := by
  intro w hw hN
  have e : (fun ε : ℝ => (p.RR (D.cutF p.T.base χ F ε) 0 w [] []).re) =
      fun ε => (∫ q, levelZeroRadialIntegral p w (D.cutF p.T.base χ F ε) q).re :=
    funext fun ε => by rw [residual_pairing_eq_integral p (Formalism.FourierDecayAlt.P.JCTx6.Link2.ckOn_cutF p.T.base hχ hF ε) hw.1]
  rw [e, residual_pairing_eq_integral p hF hw.1]
  obtain ⟨hmeas, h, hint, hb⟩ := hD w hw hN
  have hlim : ∀ᵐ q : (Fin P.r → ℂ) × ℂ, Tendsto (fun ε : ℝ => levelZeroRadialIntegral p w (D.cutF p.T.base χ F ε) q) (𝓝[>] 0)
      (𝓝 (levelZeroRadialIntegral p w F q)) := by
    filter_upwards [hP w hw hN] with q hq
    exact tendsto_const_nhds.congr' (hq.mono fun ε h => h.symm)
  exact (Complex.continuous_re.tendsto _).comp
    (tendsto_integral_filter_of_dominated_convergence h hmeas hb hint hlim)
