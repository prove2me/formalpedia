-- Prove2me | solution 1 for Formalism.L2.Col.nabAt_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T08:58:07.79568+00:00
-- url     : https://prove2.me/submissions/015915ac-0a0a-4228-9f0f-c2bc02e93560

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_3a.hex_ad.Thm_Formalism_L2_Col_nabK_gLat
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
    nabAt emb lam (gmap ga L) = (nabAt emb lam L).map ((rhoV emb lam (toGLm E n ga)).restrictScalars (𝓞 K)) := by
  unfold nabAt
  simp_rw [tauLat_gmap]
  exact nabK_gLat lam _ _
end Formalism.L2.Col
