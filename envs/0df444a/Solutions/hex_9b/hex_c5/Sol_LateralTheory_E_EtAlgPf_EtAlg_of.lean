-- Prove2me | solution 1 for LateralTheory.E.EtAlgPf.EtAlg_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T15:46:53.489144+00:00
-- url     : https://prove2.me/submissions/ca0981eb-dfa1-42b4-980f-331a8415c873

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_c8.hex_fb.Def_Development_EtaleCohomology_EtaleSheaves_EtAlgPf
import Theorems.hex_64.hex_51.Thm_LateralTheory_E_EtAlgPf_key

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory LateralTheory.E.t_E3Cut
open LateralTheory LateralTheory.E LateralTheory.E.EtAlgPf
namespace LateralTheory.E.EtAlgPf
theorem _root_.solution : LateralTheory.E.AlgResPropsPf.EtAlg := by
  intro A B f hf
  let _ := f.hom.toAlgebra
  have : Algebra.Etale A B := hf
  intro Q hQ c
  exact key A B Q c
end LateralTheory.E.EtAlgPf
