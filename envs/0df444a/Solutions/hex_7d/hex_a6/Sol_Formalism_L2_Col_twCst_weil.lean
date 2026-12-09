-- Prove2me | solution 1 for Formalism.L2.Col.twCst_weil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T00:01:30.910958+00:00
-- url     : https://prove2.me/submissions/4127ffc6-9621-474e-ade0-d86c509ad052

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Theorems.hex_af.hex_a5.Thm_Formalism_L2_Col_twCst_D_g
import Theorems.hex_56.hex_20.Thm_Formalism_L2_Col_twCst_D_Q
import Theorems.hex_75.hex_da.Thm_Formalism_L2_Col_twCst_psi_g
import Theorems.hex_ae.hex_8d.Thm_Formalism_L2_Col_twCst_psi_Q
import Theorems.hex_1c.hex_23.Thm_Formalism_L2_Col_ciCst_weil
import Theorems.hex_ea.hex_6d.Thm_Formalism_L2_Col_ookXiUnit
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
  {mu : Tup X.F X.E X.K S} {G : ChGlob X R.m}
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (hW : Ch.WeilTied G.σ₀ G.xi0) (hK : TwCstQ (Pr := Pr) sel mu G) :
    (twCst Ch sel mu G).WeilTied G.σ₀ G.xi0 := by
  intro P a b ha hab
  by_cases hP : P.1 ∈ Pr.vGs
  · have hw := ciCst_weil Ch hX hPr (SB := Pr.vGs) (fun _ h => h) (fun _ _ => 1) hW (fun P hP => (ookXiUnit hCh hW P hP).1)
    rw [twCst_D_g hP] at ha hab ⊢
    rw [twCst_psi_g hP]
    exact hw ⟨P.1, hP⟩ a b ha hab
  · rw [twCst_D_Q hP] at ha hab ⊢
    rw [twCst_psi_Q hP]
    exact hK.weil P hP a b ha hab
end Formalism.L2.Col
