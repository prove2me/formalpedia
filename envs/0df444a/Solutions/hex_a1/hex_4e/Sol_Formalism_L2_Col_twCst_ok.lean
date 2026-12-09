-- Prove2me | solution 1 for Formalism.L2.Col.twCst_ok
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T00:02:43.26753+00:00
-- url     : https://prove2.me/submissions/b931c04b-a696-45e1-b4b3-d803d53fc070

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Theorems.hex_af.hex_a5.Thm_Formalism_L2_Col_twCst_D_g
import Theorems.hex_56.hex_20.Thm_Formalism_L2_Col_twCst_D_Q
import Theorems.hex_75.hex_da.Thm_Formalism_L2_Col_twCst_psi_g
import Theorems.hex_ae.hex_8d.Thm_Formalism_L2_Col_twCst_psi_Q
import Theorems.hex_5e.hex_30.Thm_Formalism_L2_Col_twCst_sq_g
import Theorems.hex_17.hex_82.Thm_Formalism_L2_Col_twCst_sq_Q
import Theorems.hex_81.hex_0b.Thm_Formalism_L2_Col_ciCst_ok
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
theorem _root_.solution (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (hK : TwCstQ (Pr := Pr) sel mu G) :
    (twCst Ch sel mu G).Ok := by
  have hc := ciCst_ok (Ch := Ch) hPr hCh (SB := Pr.vGs) (fun _ h => h) h4 (mq := fun _ _ => 1)
  have h2 := R.two_le_m
  exact
    { psi_add := fun P x y hx hy => by
        by_cases hP : P.1 ∈ Pr.vGs
        · rw [twCst_D_g hP] at hx hy
          rw [twCst_psi_g hP]
          exact hc.psi_add ⟨P.1, hP⟩ x y hx hy
        · rw [twCst_D_Q hP] at hx hy
          rw [twCst_psi_Q hP]
          exact hK.psi_add P hP x y hx hy
      psi_int := fun P x hx => by
        by_cases hP : P.1 ∈ Pr.vGs
        · rw [twCst_psi_g hP]
          exact hc.psi_int ⟨P.1, hP⟩ x hx
        · rw [twCst_psi_Q hP]
          exact hK.psi_int P hP x hx
      psi_ne := fun P => by
        by_cases hP : P.1 ∈ Pr.vGs
        · rw [twCst_psi_g hP]
          exact hc.psi_ne ⟨P.1, hP⟩
        · rw [twCst_psi_Q hP]
          exact hK.psi_ne P hP
      D_pos := fun P => by
        by_cases hP : P.1 ∈ Pr.vGs
        · rw [twCst_D_g hP]
        · rw [twCst_D_Q hP]; omega
      sq_sq := fun P => by
        by_cases hP : P.1 ∈ Pr.vGs
        · rw [twCst_sq_g hP]
          exact hc.sq_sq ⟨P.1, hP⟩
        · rw [twCst_sq_Q hP]
          exact hK.sq_sq P hP
      M_pos := by show 1 ≤ R.m; omega
      M_le_A := by show R.m ≤ R.m + 1; omega
      M_le_B := by show R.m ≤ R.m + 1; omega
      B_pos := by show 1 ≤ R.m + 1; omega }
end Formalism.L2.Col
