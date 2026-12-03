-- Prove2me | solution 1 for Formalism.L2.Col.roundPk_nab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T09:21:35.685361+00:00
-- url     : https://prove2.me/submissions/2e2fb4a7-e7d2-4ac2-bb73-ce825d7047ba

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_68.hex_8d.Thm_Formalism_L2_Col_nabAtr_gmap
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
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable (X : Fields) {n : ℕ} (lam : X.Tau → DomWeight n) {D : Type} (L : D → Submodule (𝓞 X.E) (Sp X.E n))
namespace Formalism.L2.Col
theorem _root_.solution {ga : UF X.E n} {d d' : D} (h : L d' = gmap ga.1 (L d)) :
    (roundPk X lam L).Nab d' = ((roundPk X lam L).Nab d).map (((roundPk X lam L).rho ga).restrictScalars (𝓞 X.K)) := by
  show nabAtr X.emb lam (L d') = _
  rw [h, nabAtr_gmap]
  rfl
end Formalism.L2.Col
