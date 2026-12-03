-- Prove2me | solution 1 for Formalism.L2.Col.toGLm_mem_UJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:07:00.584504+00:00
-- url     : https://prove2.me/submissions/f4a01da0-01cd-40ea-8302-c5e867fcff2d

import Mathlib
import Definitions.hex_2b.hex_8a.Def_Formalism_LocalToGlobal_Columns_CoefCol
import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_83.hex_16.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Bridge
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_b8.hex_35.Def_Formalism_LocalToGlobal_Columns_CoefColLemmas
import Theorems.hex_64.hex_d7.Thm_Formalism_L2_Col_glEquiv_toGLm
import Theorems.hex_d6.hex_f9.Thm_Formalism_L2_Col_gram_hStd
import Theorems.hex_33.hex_ec.Thm_Formalism_UG_P_hermitian_lattice_correspondence_holds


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
variable {E : Type} [Field E] [StarRing E] {n : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (ga : UF E n) : toGLm E n ga.1 ∈ Formalism.UG.UJ (starRingEnd E) (1 : Matrix (Fin n) (Fin n) E) := by
  have h := (Formalism.UG.P.hermitian_lattice_correspondence_holds E (Fin n) (hStd E n) (toGLm E n ga.1)).2
  rw [gram_hStd, glEquiv_toGLm] at h
  exact h ga.2
end Formalism.L2.Col
