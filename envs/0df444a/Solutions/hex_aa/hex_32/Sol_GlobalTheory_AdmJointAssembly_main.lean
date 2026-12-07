-- Prove2me | solution 1 for GlobalTheory.AdmJointAssembly.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:23:13.325448+00:00
-- url     : https://prove2.me/submissions/b741b6a3-7bc9-43cf-ae11-7cfd6937a046

import Mathlib
import Definitions.hex_c6.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmissibleParameterJ
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_e2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_JumpDictCrysAtOfWeights
import Definitions.hex_95.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmG2PairOfAdmissibleStatement
import Definitions.hex_d3.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleDictionaryOfParamsStatement
import Definitions.hex_29.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HodgeTateJumpsReadingRowAdmStatement
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_a0.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDescent
import Definitions.hex_97.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleJOfParams
import Theorems.hex_6f.hex_7a.Thm_GlobalTheory_CrysWD_crysIffWD
import Theorems.hex_fe.hex_26.Thm_GlobalTheory_Published_cheb_holds
import Theorems.hex_64.hex_39.Thm_GlobalTheory_T_admG2_pair_of_admissible
import Theorems.hex_11.hex_6f.Thm_GlobalTheory_T_admissible_dictionary_of_params
import Theorems.hex_76.hex_ef.Thm_GlobalTheory_T_hodgeTateJumpsReading_rowAdm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.IndefiniteRowSideFullHecke.JumpDictionary
open GlobalTheory GlobalTheory.AdmJointAssembly
namespace GlobalTheory.AdmJointAssembly
theorem _root_.solution : ∀ (D : D7) (L : SizeData₂ D), SumRepresentations.tie0 D → SumRepresentations.adm1 D → SumRepresentations.adm2 D → SumRepresentations.adm5 D → WeightParam D →
    BlockCharParam D → AdmissibleParameterJ.AdmPar L → AdmissibleParameterJ.AdmJ L := by
  intro D L h0 h1 h2 h5 hW hB hP
  have hG := GlobalTheory.T.admG2_pair_of_admissible D h0 h1 h2 h5
  exact ⟨hG.1, GlobalTheory.CrysWD.crysIffWD D, hG.2, GlobalTheory.T.admissible_dictionary_of_params GlobalTheory.Published.cheb_holds D h2 hW hB, GlobalTheory.T.hodgeTateJumpsReading_rowAdm D, hP⟩
end GlobalTheory.AdmJointAssembly
