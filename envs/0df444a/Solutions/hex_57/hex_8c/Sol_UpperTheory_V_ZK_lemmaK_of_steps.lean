-- Prove2me | solution 1 for UpperTheory.V.ZK.lemmaK_of_steps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:57:57.268129+00:00
-- url     : https://prove2.me/submissions/75f5efd3-4179-43ca-ad74-437f0d72c35b

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_fa.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GeneratorCountTuples_TorsBoundPow
import Definitions.hex_50.hex_9a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_Formula
import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField NumberField.InfinitePlace IsDedekindDomain UpperTheory.V.KL Formalism.GaloisCohomology Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.ZK
namespace UpperTheory.V.ZK
theorem _root_.solution (hB : BOdd) (hP : GlobalTheory.Published.PoitouTateDuality) (hF : LocalFinitenessK) (hT : LocalTateDualityK)
    (h1 : SChain) (h2 : SPrism) (h3 : SPrismMul) (h4 : SZc) (h5 : SRel) (h6 : STrans) (h7 : SCoc) (h8 : SThetaOf)
    (h9 : SPhi) (h10 : SEta) (h11 : SStein) (h12 : SClassOf) (h13 : SUpperOf) (h14 : SDetect) (h15 : SCount)
    (h16 : SFewOf) (h17 : SSha) (h18 : SLayer) (h19 : STors) (h20 : SNum) (h21 : SFinal) : ∃ CK, LemmaK CK :=
  h21 hP hF hT (h20 (h16 (h8 h1 h2 h3 h4 h6 h7) h9 (h12 h1 h2 h3 h4 h5 h10 h11) (h13 h1 hB) h14) h15 h17 h18 h19)
end UpperTheory.V.ZK
