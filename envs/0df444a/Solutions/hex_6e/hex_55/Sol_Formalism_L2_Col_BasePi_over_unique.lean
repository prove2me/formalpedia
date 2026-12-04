-- Prove2me | solution 1 for Formalism.L2.Col.BasePi.over_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T22:57:10.831599+00:00
-- url     : https://prove2.me/submissions/58abb29b-bba8-4c44-acfc-326200a86ab2

import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Theorems.hex_3c.hex_37.Thm_Formalism_L2_Col_rll_over_cases
import Theorems.hex_ae.hex_cb.Thm_Formalism_L2_Col_BasePi_conj_notMem
import Theorems.hex_23.hex_af.Thm_Formalism_L2_Col_BasePi_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV (Pl kP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
variable (hc : Formalism.BasicNotions.CMData F E)
include hc
namespace Formalism.L2.Col
namespace BasePi
theorem _root_.solution {ST : Finset (Pl E)} {π : 𝓞 E} (h : BasePi ST π) {v : HeightOneSpectrum (𝓞 F)} {P : Pl E}
    (hP : P ∈ ST) (hov : IsOver v P) : ∀ Q ∈ ST, IsOver v Q → Q = P := by
  intro Q hQ hQv
  rcases rll_over_cases hc hov hQv with e | e
  · exact e
  · exfalso
    have h1 : π ∈ (conjPrime₂ P).asIdeal := e ▸ h.mem hQ
    exact h.conj_notMem hP ((mem_conjP P π).1 h1)
end BasePi
end Formalism.L2.Col
