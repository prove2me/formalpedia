-- Prove2me | solution 1 for PositivityTheory.KB.sHecke_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:48:29.835384+00:00
-- url     : https://prove2.me/submissions/17e4104e-2aef-48eb-9cce-196aa86dfa6d

import Definitions.hex_26.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_PKey
import Definitions.hex_bc.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_TkFcPzTop
import Definitions.hex_33.hex_15.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_Transfer
import Definitions.hex_6a.hex_fe.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeckeDoubleCosets_SHeckeOf
import Theorems.hex_30.hex_a5.Thm_PositivityTheory_KB_AffineStabilizerVanishing_assemble
import Theorems.hex_ab.hex_12.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pCobSub
import Theorems.hex_a7.hex_c8.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pEvDC
import Theorems.hex_f2.hex_12.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pHeckeFormal
import Theorems.hex_52.hex_e9.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pHeckeKer
import Theorems.hex_c0.hex_e6.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pIndex
import Theorems.hex_84.hex_35.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pKey
import Theorems.hex_b4.hex_73.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pStabK
import Theorems.hex_2c.hex_94.Thm_PositivityTheory_KB_AffineStabilizerVanishing_pTransfer


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.KB
open AffineStabilizerVanishing
namespace PositivityTheory.KB
theorem _root_.solution (_hCh : SChain) (_hEv : SEv) (_hSep : SSep) (_hSt : SStab) (_hFin : SFin) (_hAff : SAff) :
    SHecke :=
  assemble _hCh _hEv _hSt _hFin _hAff (pKey (pTransfer pCobSub pEvDC)) pHeckeFormal
    (pHeckeKer (pTransfer pCobSub pEvDC) pEvDC) pIndex pStabK
end PositivityTheory.KB
