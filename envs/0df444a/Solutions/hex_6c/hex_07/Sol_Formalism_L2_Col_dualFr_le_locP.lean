-- Prove2me | solution 1 for Formalism.L2.Col.dualFr_le_locP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:55:02.239164+00:00
-- url     : https://prove2.me/submissions/2d3fa9bd-47c4-40c7-af54-e47d8a9dc01a

import Mathlib
import Definitions.hex_24.hex_d0.Def_Formalism_LocalToGlobal_Columns_AdjointFrobeniusPreservesRamified
import Definitions.hex_59.hex_71.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP
import Definitions.hex_2f.hex_9e.Def_Formalism_LocalToGlobal_Columns_AtTOwedS
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Theorems.hex_20.hex_6f.Thm_Formalism_L2_Col_bt_exists_smul_le_of_fg
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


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
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K)
namespace Formalism.L2.Col
theorem _root_.solution (w : HeightOneSpectrum (𝓞 K)) {A A' : Submodule (𝓞 K) (Fin n → K)} (hfg : A'.FG)
    (h : A' ≤ localization₂ w.asIdeal A) : dualFr A ≤ localization₂ w.asIdeal (dualFr A') := by
  obtain ⟨s, hs, hsA⟩ := bt_exists_smul_le_of_fg w hfg h
  intro φ hφ
  refine ⟨s, hs, fun x hx => ?_⟩
  have := hφ (s • x) (hsA x hx)
  rwa [dotProduct_smul, ← smul_dotProduct] at this
end Formalism.L2.Col
