-- Prove2me | solution 1 for CrystallineSemistableComparison.D.des_Fil_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T19:06:42.609705+00:00
-- url     : https://prove2.me/submissions/21205ec5-a467-4472-a459-91f689ea326e

import Mathlib
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_72.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_ObFacts
import Definitions.hex_30.hex_d0.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_DesUnOne
import Definitions.hex_1f.hex_2b.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_SmulMemFiltrationGraded
import Definitions.hex_5d.hex_0a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_WittExactSequences_UDAuxFil
import Theorems.hex_b0.hex_cb.Thm_CrystallineSemistableComparison_D_des_semi
import Theorems.hex_15.hex_cd.Thm_CrystallineSemistableComparison_D_fil0Inclusion_map
import Theorems.hex_1c.hex_cf.Thm_CrystallineSemistableComparison_D_filtration_zero_inclusion_bijective
import Theorems.hex_95.hex_b8.Thm_CrystallineSemistableComparison_D_filtration_zero_inclusion_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory TensorProduct GroundTheory.PAdicHodge CrystallineSemistableComparison.CH
open CrystallineSemistableComparison CrystallineSemistableComparison.D
open PAlg
variable (l : ℕ) [Fact l.Prime]
namespace CrystallineSemistableComparison.D
theorem _root_.solution (hA : ∀ n k, Des (AcrF l n) (algebraMap (Ainf l) (Acris l) (rtW l k))) (n k : ℕ) :
    Des (FilF l n 0) (algebraMap (Ainf l) (Acris l) (rtW l k)) :=
  (des_semi (RingHom.id (Acris l)) (testι l) (FilF l n 0) (AcrF l n) (fun A => fil0Inclusion A n)
    (fun A a x => filtration_zero_inclusion_smul A n a x) (fun A => filtration_zero_inclusion_bijective A n) (fun f x => fil0Inclusion_map f n x) _).2 (hA n k)
end CrystallineSemistableComparison.D
