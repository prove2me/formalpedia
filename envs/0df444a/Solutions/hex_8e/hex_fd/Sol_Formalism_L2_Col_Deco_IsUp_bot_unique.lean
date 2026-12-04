-- Prove2me | solution 1 for Formalism.L2.Col.Deco.IsUp.bot_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:24:07.817834+00:00
-- url     : https://prove2.me/submissions/7b5113d4-8de8-401c-8c1a-e75da02f4b92

import Mathlib
import Definitions.hex_0f.hex_28.Def_Formalism_LocalToGlobal_Columns_AtTOwedU
import Definitions.hex_23.hex_33.Def_Formalism_LocalToGlobal_Columns_AtTOwedV
import Theorems.hex_b3.hex_b3.Thm_Formalism_L2_Col_Deco_IsUp_f_ne
import Theorems.hex_e4.hex_9a.Thm_Formalism_L2_Col_Deco_IsUp_isDn
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm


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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace Deco.IsUp
theorem _root_.solution {d d₂ d₀ e₀ : Deco E n ST SG} (hd₀ : d₀.Ok) (he₀ : e₀.Ok) {P P' : ST}
    (hP' : MoveHyp ST SG P') (hne : P ≠ P') {q q' : 𝓞 E} (hq' : q' ∈ P'.1.asIdeal)
    (hq2' : q' ∉ P'.1.asIdeal ^ 2) (h1 : Deco.IsUp P' q' d₀ d) (h2 : Deco.IsUp P q d₀ d₂)
    (k1 : Deco.IsUp P' q' e₀ d) (k2 : Deco.IsUp P q e₀ d₂) : d₀ = e₀ := by
  have a1 := (h1.isDn hd₀ hP' hq' hq2').1
  have a2 := (k1.isDn he₀ hP' hq' hq2').1
  rw [a1, a2, ← h2.f_ne hne.symm, ← k2.f_ne hne.symm]
end Deco.IsUp
end Formalism.L2.Col
