-- Prove2me | solution 1 for LateralTheory.E.BinPfChains.bin_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:12:09.05071+00:00
-- url     : https://prove2.me/submissions/6ff274b2-6680-4d2f-9b4e-59b59f918dec

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_30.hex_63.Def_Development_EtaleCohomology_EtaleSheaves_BinPfChains
import Theorems.hex_dc.hex_10.Thm_LateralTheory_E_BinPfChains_chainsCoprod
import Theorems.hex_17.hex_93.Thm_LateralTheory_E_ProdAcycPf_Bin_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.BinPfChains
variable (R : Type) [CommRing R]
namespace LateralTheory.E.BinPfChains
theorem _root_.solution (hD : LateralTheory.E.BinPf.DescEqv) : LateralTheory.E.ProdAcycPf.Bin :=
  LateralTheory.E.ProdAcycPf.Bin_of hD chainsCoprod
end LateralTheory.E.BinPfChains
