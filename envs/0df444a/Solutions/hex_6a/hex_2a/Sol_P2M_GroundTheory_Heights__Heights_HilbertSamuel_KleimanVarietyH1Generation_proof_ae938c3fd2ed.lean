-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_KleimanVarietyH1Generation_proof_ae938c3fd2ed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T18:16:50.760343+00:00
-- url     : https://prove2.me/submissions/e959dbea-aed2-4608-a00b-28bd45c5cb5a

import Mathlib
import Definitions.hex_a9.hex_2c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsLast
import Definitions.hex_24.hex_83.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsTail
import Definitions.hex_cf.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ImportsRest
import Definitions.hex_7a.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ContractMixedField
import Definitions.hex_31.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_VanishOfVanishNsmul
import Theorems.hex_08.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_vanish_of_vanish_nsmul_c7b481754608
import Theorems.hex_f3.hex_df.Thm_P2M_GroundTheory_Heights__Heights_Targets_ContractMixedField_exists_dim_107ce925eca8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace KleimanVarietyH1Generation
theorem _root_.solution (hK : KH.KAmpStatement) (hDev : H1VanishingDevissage.Statement)
    (hGen : GenerationOfH1Vanishing.Statement) : KleimanVarietyH1Generation.Statement := by
  intro F _ K _ _ ι _ _ I Q α b a hI hQ hN hb ha
  refine hGen F K ι Q _ inferInstance (hDev F K ι Q _ inferInstance fun P hP hQP e => ?_)

  obtain ⟨D, hKD, hD⟩ := Targets.ContractMixedField.exists_dim hP
  have hPd : IsProjVarF P (D - Fintype.card K) := ⟨hP, by rw [hD, Nat.sub_add_cancel hKD]⟩
  have hNP : KH.NefOnF I P α := fun W hW hPW => hN W hW (hQP.trans hPW)

  obtain ⟨q, hq, -, hvan⟩ := hK F K ι I P _ α b a hI hPd hNP hb ha
  exact vanish_of_vanish_nsmul _ _ hq hvan e
end KleimanVarietyH1Generation
end GroundTheory.Heights₂.Heights.HilbertSamuel
