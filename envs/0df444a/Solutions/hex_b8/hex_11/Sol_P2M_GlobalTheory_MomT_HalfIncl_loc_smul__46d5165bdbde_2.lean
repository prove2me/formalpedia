-- Prove2me | solution 2 for P2M_GlobalTheory_MomT_HalfIncl_loc_smul__46d5165bdbde
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:43:20.769034+00:00
-- url     : https://prove2.me/submissions/264039d3-bb51-4acd-957f-7b607234c47a

import Mathlib
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_4b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StandardRankOneLatticeOfLocal
import Definitions.hex_3d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HeisenbergCocycleFormIntegralSelfDual
import Definitions.hex_14.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PerLatticeFactsStatement
import Definitions.hex_39.hex_15.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PeriodLatticeHalfLatticeInclusionsSplitPrime
import Theorems.hex_25.hex_1c.Thm_GlobalTheory_MomT_HalfIncl_loc_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.L2.Th1.H GlobalTheory.IndefiniteRowSideFullHecke.JetSumTable GlobalTheory.MomT
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.HalfIncl
variable {E : Type} [Field E] [NumberField E] {W : Type} [AddCommGroup W] [Module (𝓞 E) W]
variable [Module E W] [IsScalarTower (𝓞 E) E W]
namespace GlobalTheory.MomT.HalfIncl
theorem _root_.solution {Q : HeightOneSpectrum (𝓞 E)} {M : Submodule (𝓞 E) W} {x : W} {k : E}
    (hx : x ∈ localization₂ Q.asIdeal M) (r s : 𝓞 E) (hs : s ∉ Q.asIdeal) (h : (s : E) * k = (r : E)) :
    k • x ∈ localization₂ Q.asIdeal M :=
  loc_smul (k' := 1) (by rwa [one_smul]) r s hs (by rwa [mul_one])
end GlobalTheory.MomT.HalfIncl
