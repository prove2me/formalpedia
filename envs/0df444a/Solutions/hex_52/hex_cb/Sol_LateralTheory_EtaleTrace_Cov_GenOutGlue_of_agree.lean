-- Prove2me | solution 1 for LateralTheory.EtaleTrace.Cov.GenOutGlue_of_agree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:44:46.727134+00:00
-- url     : https://prove2.me/submissions/7d49610b-c219-4680-8b40-e71736f5d020

import Definitions.hex_19.hex_06.Def_Development_EtaleCohomology_EtaleTrace_GenOutPf
import Definitions.hex_9f.hex_bd.Def_Development_EtaleCohomology_EtaleTrace_GenOutGluePf
import Theorems.hex_54.hex_f3.Thm_LateralTheory_EtaleTrace_Cov_GenOutGlue_of
import Theorems.hex_4c.hex_54.Thm_LateralTheory_EtaleTrace_Cov_genOnGen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
open LateralTheory LateralTheory.EtaleTrace LateralTheory.EtaleTrace.Cov
namespace LateralTheory.EtaleTrace.Cov
theorem _root_.solution (h1 : GenOnAgree) : GenOutGlue :=
  GenOutGlue_of h1 genOnGen
end LateralTheory.EtaleTrace.Cov
