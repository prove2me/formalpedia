-- Prove2me | solution 1 for Formalism.L2.Col.clXQ_xiLawQ_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-09T20:38:02.261534+00:00
-- url     : https://prove2.me/submissions/0d7675de-d332-40db-9110-597e3c36e34d

import Definitions.hex_f8.hex_86.Def_Formalism_LocalToGlobal_Columns_ChainLawXi
import Definitions.hex_48.hex_11.Def_Formalism_LocalToGlobal_Columns_ChainTw
import Definitions.hex_e2.hex_c1.Def_Formalism_LocalToGlobal_Columns_ChainTwZero
import Definitions.hex_1a.hex_8e.Def_Formalism_LocalToGlobal_KernelLattices_KerHypAll
import Definitions.hex_41.hex_d3.Def_Formalism_LocalToGlobal_Columns_ChainLawXiQ
import Theorems.hex_37.hex_5a.Thm_Formalism_L2_Col_clXQ_xiLawQ
import Theorems.hex_50.hex_c6.Thm_Formalism_L2_Col_clXQ_tgt_of_ev
import Theorems.hex_9c.hex_49.Thm_Formalism_L2_Col_clXQ_src_of_ev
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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Ker
variable {X : Fields} {Pr : Primes X} {R : Ranks} {Ch : Chars X Pr R.m}
  {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ} {mu : Tup X.F X.E X.K S}
  {cst : LocCst X (rowSG Pr sel mu)} {L : ChIdx X Pr R (QE sel (mu : Chr X.F X.E X.K))} {G : ChGlob X R.m} {m2 : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hok : L.Ok Ch sel mu cst G m2) {i : ℕ} (hi : i < m2) (al : L.β i) (be : L.β (i + 1))
    (hT : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → TargetEquivarianceLargeDepths Ch sel mu cst i w (L.h i al w) (L.h (i + 1) be w))
    (hS : ∀ w : rowSG Pr sel mu, w.1 ∉ Pr.vGs → SourceEquivarianceLargeDepths Ch sel mu cst i w (L.h i al w) (L.h (i + 1) be w)) :
    XiLawQ Ch sel mu cst L i al be :=
  clXQ_xiLawQ hok al be
    (fun w hw => clXQ_tgt_of_ev (fun A' B' hA hB => hok.deep A' B' hA hB i hi al be w) (hT w hw))
    (fun w hw => clXQ_src_of_ev (fun A' B' hA hB => hok.deep A' B' hA hB i hi al be w) (hS w hw))
end Formalism.L2.Col
