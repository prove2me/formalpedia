-- Prove2me | solution 1 for Formalism.L2.Col.delAtr_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:06:05.625026+00:00
-- url     : https://prove2.me/submissions/d48f9c6b-074b-4f01-b30d-436493b12562

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_b0.hex_4b.Thm_Formalism_L2_Col_dualFr_gLat
import Theorems.hex_d7.hex_4d.Thm_Formalism_L2_Col_delK_gLat
import Theorems.hex_8c.hex_17.Thm_Formalism_L2_Col_tauLat_gmap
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
variable {E K : Type} [Field E] [NumberField E] [Field K] [NumberField K] {ι : Type} [Fintype ι] {n : ℕ}
  (emb : ι → E →+* K)
namespace Formalism.L2.Col
theorem _root_.solution (lam : ι → DomWeight n) (ga : Sp E n ≃ₗ[E] Sp E n) (L : Submodule (𝓞 E) (Sp E n)) :
    delAtr emb lam (gmap ga L) = (delAtr emb lam L).map ((rhoVr emb lam (toGLm E n ga)).restrictScalars (𝓞 K)) := by
  unfold delAtr
  simp_rw [tauLat_gmap, dualFr_gLat]
  exact delK_gLat lam _ (invTrK (embGL emb (toGLm E n ga)))
end Formalism.L2.Col
