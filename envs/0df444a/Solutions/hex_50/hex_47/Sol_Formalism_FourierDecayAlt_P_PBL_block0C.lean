-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.block0C
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:01:53.387298+00:00
-- url     : https://prove2.me/submissions/e110dc80-a443-405c-b57f-ef8fa06f83b8

import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Definitions.hex_c3.hex_98.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GNPsdC
import Theorems.hex_d5.hex_b3.Thm_Formalism_FourierDecayAlt_P_B4_cv_add
import Theorems.hex_20.hex_2a.Thm_Formalism_FourierDecayAlt_P_B4_cv_zero
import Theorems.hex_1b.hex_73.Thm_Formalism_FourierDecayAlt_P_MAx1_form
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_5a.hex_62.Thm_Formalism_FourierDecayAlt_P_PBA_sizeAt_nonneg
import Theorems.hex_b1.hex_db.Thm_Formalism_FourierDecayAlt_P_PBB_sizeAt_nonneg
import Theorems.hex_a5.hex_1e.Thm_Formalism_FourierDecayAlt_P_PBD_gamLev_pos
import Theorems.hex_ba.hex_6c.Thm_Formalism_FourierDecayAlt_P_PBL_block_iso
import Theorems.hex_7c.hex_89.Thm_Formalism_FourierDecayAlt_P_PBL_cv_add
import Theorems.hex_88.hex_18.Thm_Formalism_FourierDecayAlt_P_PBL_cv_smul
import Theorems.hex_2e.hex_90.Thm_Formalism_FourierDecayAlt_P_PBL_cv_zero
import Theorems.hex_bd.hex_6b.Thm_Formalism_FourierDecayAlt_P_PBL_form_slC
import Theorems.hex_36.hex_a2.Thm_Formalism_FourierDecayAlt_P_PBL_form_srC
import Theorems.hex_9a.hex_38.Thm_Formalism_FourierDecayAlt_P_PBL_gN_uB
import Theorems.hex_28.hex_94.Thm_Formalism_FourierDecayAlt_P_PBL_g_pos_of_built
import Theorems.hex_fb.hex_7c.Thm_Formalism_FourierDecayAlt_P_PBL_hatB_uB_C
import Theorems.hex_ed.hex_70.Thm_Formalism_FourierDecayAlt_P_PBL_sizeAt_nonneg
import Theorems.hex_f3.hex_62.Thm_Formalism_FourierDecayAlt_P_PBL_uY_cv
import Theorems.hex_7c.hex_85.Thm_Formalism_FourierDecayAlt_P_PBL_uY_mem
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_bd.hex_c4.Thm_P2M_Formalism_FourierDecayAlt_P_Jx5_rd_pos__157dd2cb063d
import Theorems.hex_64.hex_f7.Thm_P2M_Formalism_FourierDecayAlt_P_PBD_rd_pos__cb5bba46fb5e


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]
  {Cb Cc : ℝ} {S : C.HidaSetting E Wp Wq} {p : ∀ v, KB.Pl (D.parOf S v) (Wp (S.pl v)) (Wq (S.pl v))}
  {f : ∀ v : Fin S.f, B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v))} {χ : ℝ → ℝ} {A₀ : ℝ}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution (hA : P5.ThmPActualCpt) (hPSC : StandardPairingDecay.PStdC) (hVI : KB.VIsoCpt) (hFP : FormPosCpt)
    (hB : KB.IsLeadingFormSetting Cb Cc S p f χ A₀)
    (F : ∀ v : Fin S.f, ℝ → B.Mat S.G.k S.G.r → (Wq (S.pl v) →L[ℂ] Wp (S.pl v)))
    (hF : ∀ v ε, 0 < ε → KB.CptCoef (p v).T.base (F v ε)) (v : Fin S.f) (ε : ℝ) (hε : 0 < ε) (j : ℕ)
    (hj : j ≤ S.G.r) (w : List C.Letter) (hw : KB.CutWord (D.parOf S v) (S.l + 1) w) (l : ℂ) (Y : Finset C.LPt)
    (hY : ∀ h ∈ Y, D.ptSize h = j) :
    KB.BlockPSD Y Y (KB.gN (setC S p F) v ε j w) (KB.hatB (setC S p F) v ε (j + 1) 1 w l)
      (KB.gN (setC S p F) v ε j w) := by
  have hB' := hB
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hv⟩ := hB'
  obtain ⟨hl0, -, -, -, -⟩ := hv v
  have hw' : KB.CutWord (D.parOf S v) (p v).l0 w := by rw [hl0]; exact hw
  set Dv := CV ((p v).T.bs j) (S := Fin w.length) with hDv
  refine block_iso Dv ((p v).form j hj w) cv_zero (fun x y hx hy => cv_add hx hy) (fun c x hx => cv_smul c hx)
    (fun x₁ x₂ y c h₁ h₂ hy => form_slC (p v) j hj w x₁ x₂ y c h₁ h₂ hy)
    (fun x y₁ y₂ c hx h₁ h₂ => form_srC (p v) j hj w x y₁ y₂ c hx h₁ h₂)
    (fun x hx => hFP hA _ _ (D.parOf S v) (p v) j hj w hw' x hx)
    (KB.waveG ((p v).T.bs j) (sW S j l) w) (fun x hx => (hVI hA _ _ (D.parOf S v) (p v) j hj w hw' (sW S j l) x x hx hx).1)
    (fun x y hx hy => (hVI hA _ _ (D.parOf S v) (p v) j hj w hw' (sW S j l) x y hx hy).2)
    Y (uY S p F v ε j hj w Y) (fun h => uY_cv hB F hF v ε hε j hj w Y h)
    (1 / (ΓS S j * S.sizeAt v w)) ?_ _ _ ?_ ?_
  · have : 0 ≤ ΓS S j * S.sizeAt v w := by
      refine mul_nonneg ?_ (sizeAt_nonneg S v w)
      unfold ΓS
      have hgpos := g_pos_of_built hB
      have hrd := PBD.rd_pos' E
      exact (PBD.gamLev_pos _ _ _ _ (by unfold D.kapG; positivity) (by unfold D.deG; positivity) _).le
    positivity
  · intro h hh h' hh'
    rw [uY_mem S p F v ε j hj w Y h hh, uY_mem S p F v ε j hj w Y h' hh']
    exact gN_uB hB F hF v ε hε j hj w h h'
  · intro h hh h' hh'
    rw [uY_mem S p F v ε j hj w Y h hh, uY_mem S p F v ε j hj w Y h' hh']
    exact hatB_uB_C hPSC hB F hF v ε hε j hj w hw l h h' (hY h hh) (hY h' hh')
end Formalism.FourierDecayAlt.P.PBL
