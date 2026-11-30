-- Prove2me | solution 1 for LateralTheory.CohomologicalPurity.Hz.sup_good
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:06.857957+00:00
-- url     : https://prove2.me/submissions/7ebf25cb-2891-44f5-bceb-f42f0473f60e

import Definitions.hex_32.hex_49.Def_Development_EtaleCohomology_CohomologicalPurity_LeafHensCutDef
import Definitions.hex_ce.hex_96.Def_Development_EtaleCohomology_CohomologicalPurity_LeafSupPf
import Theorems.hex_41.hex_d6.Thm_LateralTheory_CohomologicalPurity_Hz_sup_etale
import Theorems.hex_e8.hex_ab.Thm_LateralTheory_CohomologicalPurity_Hz_sup_retr
import Theorems.hex_df.hex_0c.Thm_LateralTheory_CohomologicalPurity_Hz_sup_surj
import Theorems.hex_2d.hex_52.Thm_LateralTheory_CohomologicalPurity_Hz_sup_univ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Hz
variable {A S S' : Type} [CommRing A] [CommRing S] [CommRing S'] [Algebra A S] [Algebra A S'] (I : Ideal A)
namespace LateralTheory.CohomologicalPurity.Hz
theorem _root_.solution (h : Good (algebraMap A S) I) (h' : Good (algebraMap A S') I) :
    Good (algebraMap A (S ⊗[A] S')) I :=
  ⟨sup_etale h.etale h'.etale, sup_retr I h.retr h'.retr, sup_surj I h.surj h'.surj, sup_univ I h.univ h'.univ⟩
end LateralTheory.CohomologicalPurity.Hz
