-- Prove2me | solution 1 for Formalism.L2.Col.twCst_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T17:38:29.135044+00:00
-- url     : https://prove2.me/submissions/7a872361-2c2e-4174-a11b-8b49bb0bae24

import Definitions.hex_97.hex_e2.Def_Formalism_LocalToGlobal_Columns_ChainTwOk
import Definitions.hex_20.hex_a7.Def_Formalism_LocalToGlobal_Columns_ChainTwCst
import Theorems.hex_af.hex_a5.Thm_Formalism_L2_Col_twCst_D_g
import Theorems.hex_a1.hex_4e.Thm_Formalism_L2_Col_twCst_ok
import Theorems.hex_41.hex_3a.Thm_Formalism_L2_Col_localConstants_psi_depth_one
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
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
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hCh : Ch.Ok) (h4 : ∀ w ∈ Pr.vGs, qOf w % 4 = 1) (hK : TwCstQ (Pr := Pr) sel mu G) {m2 : ℕ}
    (hm : R.m = m2 + 2) : OcbBase Ch sel mu (twCst Ch sel mu G) m2 where
  hX := hX
  hPr := hPr
  hCh := hCh
  hm := hm
  cst_ok := twCst_ok hPr hCh h4 hK
  sharp := rfl
  psi0 P a hP ha := localConstants_psi_depth_one hPr P hP a ha
  depthG _ hP := twCst_D_g hP
end Formalism.L2.Col
