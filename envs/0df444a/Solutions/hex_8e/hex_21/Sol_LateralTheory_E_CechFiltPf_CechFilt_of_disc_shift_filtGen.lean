-- Prove2me | solution 1 for LateralTheory.E.CechFiltPf.CechFilt_of_disc_shift_filtGen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:05:32.320749+00:00
-- url     : https://prove2.me/submissions/f6559471-fa54-4e63-9b2c-c22ea15917b9

import Definitions.hex_c1.hex_a5.Def_Development_EtaleCohomology_EtaleSheaves_CechLevel
import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Theorems.hex_9e.hex_df.Thm_LateralTheory_E_CechFiltPf_CechFilt_of
import Theorems.hex_e1.hex_cd.Thm_LateralTheory_E_CechFiltPf_Filt_of
import Theorems.hex_8c.hex_43.Thm_LateralTheory_E_CechFiltPf_Piece_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.CechFiltPf
universe u v
namespace LateralTheory.E.CechFiltPf
theorem _root_.solution (hD : DiscLvl) (hS : ShiftLvl) (hG : FiltGen.{2, 1}) : LateralTheory.E.SSPf.CechFilt :=
  CechFilt_of (Piece_of hD hS) (Filt_of hG)
end LateralTheory.E.CechFiltPf
