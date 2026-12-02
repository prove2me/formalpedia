-- Prove2me | solution 1 for Formalism.L2.DIV.tauLatDual_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:35:32.343395+00:00
-- url     : https://prove2.me/submissions/584e4195-4618-4fc3-aa82-c160bb40a24c

import Definitions.hex_eb.hex_bc.Def_Formalism_LocalToGlobal_Divisibility_CoefModLemmas
import Definitions.hex_ff.hex_ee.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_LatticeBasisExistsHolds
import Definitions.hex_c2.hex_9d.Def_Formalism_LocalToGlobal_Columns_CoefficientsModP_TauLatticeLatticeHolds
import Theorems.hex_64.hex_80.Thm_Formalism_L2_DIV_du_tauLat_eq
import Theorems.hex_2d.hex_d1.Thm_Formalism_L2_DIV_du_tl_lattice
import Theorems.hex_5e.hex_eb.Thm_Formalism_L2_DIV_du_dualFr_tl
import Theorems.hex_f5.hex_e4.Thm_Formalism_L2_DIV_du_mem_gLat
import Theorems.hex_64.hex_79.Thm_Formalism_L2_DIV_du_mem_hdualFr
import Theorems.hex_8a.hex_48.Thm_Formalism_L2_DIV_du_tl_comp
import Theorems.hex_7e.hex_5c.Thm_Formalism_L2_DIV_du_Lprime
import Theorems.hex_ce.hex_2e.Thm_Formalism_L2_DIV_du_tl_gLat
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_9e.hex_ed.Thm_Formalism_L2_DIV_embGL_coe
import Theorems.hex_53.hex_6e.Thm_Formalism_L2_DIV_embGL_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial NumberField IsDedekindDomain
open scoped Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.BasicNotions
namespace Formalism.L2.DIV
theorem _root_.solution (hBA : BasisAtEx) : TauLatDual := by
  intro E K _ _ _ _ _ ι n emb cE τ hstar J L L' hJ hL hL'
  have hu : IsUnit J := (Matrix.isUnit_iff_isUnit_det J).2 hJ
  have hJg : (hu.unit : Matrix (Fin n) (Fin n) E) = J := IsUnit.unit_spec hu
  rw [← hJg] at hL'
  have e1 := du_Lprime cE hu.unit L L' hL'
  have e2 : (starRingEnd K).comp (emb τ) = (emb τ).comp cE := RingHom.ext fun x => hstar x
  rw [e1, du_tauLat_eq, du_tauLat_eq, du_tl_gLat]
  ext x
  rw [du_mem_hdualFr, du_mem_gLat, du_tl_comp, e2, ← du_tl_comp, du_dualFr_tl hBA _ _ (du_tl_lattice cE L hL),
    embGL_inv, inv_inv, embGL_coe, hJg]
  rfl
end Formalism.L2.DIV
