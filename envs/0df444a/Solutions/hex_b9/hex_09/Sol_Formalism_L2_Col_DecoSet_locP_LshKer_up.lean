-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.locP_LshKer_up
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T11:28:13.152999+00:00
-- url     : https://prove2.me/submissions/13b695e0-9457-49ce-afd2-cf2a562e6617

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Theorems.hex_87.hex_c2.Thm_Formalism_L2_Col_Deco_Ok_locP_Lsh
import Theorems.hex_09.hex_99.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_self
import Theorems.hex_d4.hex_88.Thm_Formalism_L2_Col_Deco_Ok_locP_LshKer_ne
import Theorems.hex_5f.hex_0d.Thm_Formalism_L2_Col_Deco_Ok_dnN_up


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
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.LogVandermondeBounds
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
variable {d : Deco E n ST SG} {a : 𝓞 E}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution {d d' : DecoSet E n ST SG} {P : ST} {q : 𝓞 E} (hP : MoveHyp ST SG P)
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) (ha : SepElt ST a) (h : d' ∈ d.upSet P q) (Q : ST) :
    localization₂ Q.1.asIdeal (d'.1.LshKer P) = localization₂ Q.1.asIdeal d.1.Lsh := by
  obtain ⟨y, hy, hfy, e⟩ := h
  by_cases hQ : Q = P
  · subst hQ
    rw [d'.2.locP_LshKer_self ha Q, ← (d'.2.dnN_spec Q hP.ne).2.2.2, e, d.2.dnN_up Q hP hq hq2 hy hfy,
      d.2.locP_Lsh ha Q]
  · rw [d'.2.locP_LshKer_ne ha hQ, d'.2.locP_Lsh ha Q, d.2.locP_Lsh ha Q, e]
    exact ((upN_spec d.2.lat d.2.uni P.1 hP.ne hy).2.2.1 Q.1 (fun h => hQ (Subtype.ext h)) (hP.st Q)).localization_eq
end DecoSet
end Formalism.L2.Col
