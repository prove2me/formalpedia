-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutBP.nFTopPtw_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:51:44.006732+00:00
-- url     : https://prove2.me/submissions/367806a1-415f-4ee1-a0c4-d85a77409e38

import Definitions.hex_3f.hex_22.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimENF
import Definitions.hex_d4.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutDec
import Definitions.hex_eb.hex_2b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LimitOfModuleForms
import Definitions.hex_7e.hex_b3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutERCap
import Definitions.hex_ed.hex_79.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFTopPtw
import Theorems.hex_90.hex_dc.Thm_Formalism_FourierDecayAlt_P_CutBP_rrTop_cutF_eq
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base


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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {P : M.Par} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
namespace Formalism.FourierDecayAlt.P.CutBP
theorem _root_.solution (p : KB.Pl P Wp Wq) {Cb : ℝ} (hCb : KB.InDDplus2 P p.l0 p.T.base Cb p.Θ) {χ : ℝ → ℝ}
    (hχ : C6.IsCut0 χ) {F : B.Mat P.k P.r → (Wq →L[ℂ] Wp)} (hF : B.CkOn ⊤ (B.GV P.k P.r) F)
    {w : List C.Letter} (hw : KB.CutWord P p.l0 w) :
    ∀ c : Fin (P.r + 1) → ℂ, ∀ᶠ ε in 𝓝[>] (0 : ℝ), topD p (D.cutF p.T.base χ F ε) w c = topD p F w c := by
  intro c
  set γ := TBB.bigPt P.r c
  set Gγ := D.ptG (Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z') P.r γ with hGγ
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ (¬ (0 < Gγ) ∨ ε < Gγ) := by
    by_cases hG : 0 < Gγ
    · filter_upwards [Ioo_mem_nhdsGT hG] with ε hε
      exact ⟨hε.1, Or.inr hε.2⟩
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact ⟨hε, Or.inl hG⟩
  filter_upwards [hev] with ε hε
  unfold topD TBB.Ew TBB.NP
  rw [rrTop_cutF_eq p hCb hχ hF hε.1 hw γ hε.2]
end Formalism.FourierDecayAlt.P.CutBP
