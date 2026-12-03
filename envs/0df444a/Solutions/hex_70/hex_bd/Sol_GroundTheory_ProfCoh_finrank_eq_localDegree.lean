-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_eq_localDegree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:31:38.055662+00:00
-- url     : https://prove2.me/submissions/1e0a9b43-4f34-4886-8cf1-be57c1f90b81

import Mathlib
import Definitions.hex_f1.hex_45.Def_GroundTheory_GlobalFields_SplittingFromInequality_Decomposition
import Definitions.hex_5a.hex_21.Def_GroundTheory_GlobalFields_FirstInequality
import Definitions.hex_1d.hex_d4.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Finite
import Definitions.hex_f0.hex_0b.Def_GroundTheory_GlobalFields_IdeleClassGroup_InvariantsGalois
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_41.hex_54.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_LocalDegreeGen
import Theorems.hex_12.hex_03.Thm_GroundTheory_Global_SemiLocal_finrank_eq_ramificationIdx_mul_inertiaDeg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open NumberField IntermediateField GroundTheory.Global FiniteSubfield IsDedekindDomain Module
open scoped GroundTheory.Global.SemiLocal Pointwise
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K E : FiniteSubfield} [Fact (K ≤ E)] [IsGalois K.1 E.1]
namespace GroundTheory.ProfCoh
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K.1)) (w : SemiLocal.PlacesOver E.1 v) :
    finrank (v.adicCompletion K.1) (w.1.adicCompletion E.1) = localDegree E v := by
  rw [SemiLocal.finrank_eq_ramificationIdx_mul_inertiaDeg, localDegree,
    Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.1.asIdeal Gal(E.1/K.1),
    Ideal.inertiaDegIn_eq_inertiaDeg v.asIdeal w.1.asIdeal Gal(E.1/K.1)]
end GroundTheory.ProfCoh
