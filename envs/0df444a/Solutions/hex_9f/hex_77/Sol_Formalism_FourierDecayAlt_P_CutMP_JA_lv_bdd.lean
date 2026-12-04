-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutMP.JA.lv_bdd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:28:35.853878+00:00
-- url     : https://prove2.me/submissions/9e775c27-48f3-43fa-ae03-797ee8a1d832

import Definitions.hex_63.hex_d9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJA
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_0b.hex_0b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJAIsAdj
import Theorems.hex_43.hex_da.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_star_memMS
import Theorems.hex_20.hex_b8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_zeta_mem_self_adjoint
import Theorems.hex_c7.hex_6b.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_zi
import Theorems.hex_38.hex_c5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_zb
import Theorems.hex_0e.hex_d9.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_zbi
import Theorems.hex_43.hex_d8.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_Dr
import Theorems.hex_30.hex_38.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_Drb
import Theorems.hex_40.hex_e5.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_Dri
import Theorems.hex_8e.hex_5c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_Drbi
import Theorems.hex_64.hex_18.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_SS
import Theorems.hex_33.hex_2c.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_lv_kap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA
noncomputable section
variable (P : M.Par)
variable {P}
variable (hτ : 0 ≤ P.TT) {L : LevelData (A P (DQ P)) P.r} (hL : IsModelLevel P (DQ P) L)
include hτ hL
namespace Formalism.FourierDecayAlt.P.CutMP.JA
theorem _root_.solution {b : A P (DQ P)} (hb : b ∈ bddSet P L) : b ∈ MSa P := by
  have hD : L.D ∈ MSa P := mul_mem (lv_Dr hτ hL) (zeta_mem_self_adjoint hτ hL)
  have hDi : L.Di ∈ MSa P := mul_mem (lv_zi hτ hL) (lv_Dri hτ hL)
  have hDb : L.Db ∈ MSa P := mul_mem (lv_Drb hτ hL) (lv_zb hτ hL)
  have hDbi : L.Dbi ∈ MSa P := mul_mem (lv_zbi hτ hL) (lv_Drbi hτ hL)
  have hS : ∀ i, L.Drb * L.Dri * SS P (DQ P) i ∈ MSa P := fun i =>
    mul_mem (mul_mem (lv_Drb hτ hL) (lv_Dri hτ hL)) (lv_SS hτ hL i)
  rcases hb with ((h4 | ⟨g, rfl⟩) | ⟨i, -, rfl⟩) | ⟨i, -, rfl⟩
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h4
    rcases h4 with rfl | rfl | rfl | rfl
    · exact lv_zi hτ hL
    · exact lv_zbi hτ hL
    · exact mul_mem hD hDbi
    · exact mul_mem hDb hDi
  · exact lv_kap hτ hL g
  · exact hS i
  · exact star_memMS P (hS i)
end Formalism.FourierDecayAlt.P.CutMP.JA
