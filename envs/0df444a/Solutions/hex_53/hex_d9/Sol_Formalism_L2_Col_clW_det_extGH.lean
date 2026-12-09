-- Prove2me | solution 1 for Formalism.L2.Col.clW_det_extGH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:37:48.889989+00:00
-- url     : https://prove2.me/submissions/128dde38-ad2a-4dad-81f0-244a77a8e1a6

import Definitions.hex_11.hex_13.Def_Formalism_LocalToGlobal_Columns_ChainLawPsi
import Definitions.hex_9f.hex_ff.Def_Formalism_LocalToGlobal_Columns_ChainLawXiF
import Definitions.hex_9e.hex_51.Def_Formalism_LocalToGlobal_Columns_ChainTwMain
import Definitions.hex_b1.hex_66.Def_Formalism_LocalToGlobal_Columns_ChainTopLawB
import Definitions.hex_ad.hex_77.Def_Formalism_LocalToGlobal_Columns_RowFormsSym
import Definitions.hex_af.hex_58.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_MemGoodPrimesOfNoExceptional
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_40.hex_d2.Def_Formalism_LocalToGlobal_Columns_ChainTwTop
import Definitions.hex_71.hex_25.Def_Formalism_LocalToGlobal_Columns_ChainLawTw
import Theorems.hex_37.hex_de.Thm_Formalism_L2_Col_clW_det_padM
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {E : Type} [Field E] [NumberField E] [StarRing E] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution {n N : ℕ} (hN : N = n + 1) {SG : Finset (HeightOneSpectrum (𝓞 E))} (h : GLG E n SG) (w : SG) :
    ((extGH hN h w : GL (Fin N) (𝓞 E ⧸ w.1.asIdeal)) : Matrix (Fin N) (Fin N) (𝓞 E ⧸ w.1.asIdeal)).det =
      ((h w : GL (Fin n) (𝓞 E ⧸ w.1.asIdeal)) : Matrix (Fin n) (Fin n) (𝓞 E ⧸ w.1.asIdeal)).det := by
  subst hN
  exact clW_det_padM _
end Formalism.L2.Col
