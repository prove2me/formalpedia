-- Prove2me | solution 1 for GlobalTheory.GalOfCusp.adeleMap_adeleNorm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T08:50:11.827043+00:00
-- url     : https://prove2.me/submissions/db1779c5-84a0-48ff-b447-bcf2ca4d824e

import Mathlib
import Definitions.hex_8f.hex_e2.Def_Formalism_LocalToGlobal_UnitaryNorms_IsUnitaryNormOf
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceTensorProductFiniteExtension
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq
import Theorems.hex_84.hex_92.Thm_GlobalTheory_UnitaryHeckeBaseChange_toAdele_cA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host
open GlobalTheory.CuspRep GlobalTheory.UnitaryHeckeBaseChange
open scoped TensorProduct Topology HeckeCharacterZeroLocus.ThmBIn
open GlobalTheory GlobalTheory.GalOfCusp
variable (E : Type) [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.GalOfCusp
theorem _root_.solution (x : AdeleRing (𝓞 E) E) :
    GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.adeleMap _ E (adeleNorm E x) = x * adeleConj (maximalRealSubfield E) E x := by
  obtain ⟨z, rfl⟩ := (adeleEquiv (isCMExt_real E)).surjective x
  have h : adeleNorm E (adeleEquiv (isCMExt_real E) z) = Algebra.norm _ z :=
    congrArg (Algebra.norm _) ((adeleEquiv (isCMExt_real E)).symm_apply_apply z)
  rw [h, ← toAdele_algebraMap, GlobalTheory.Doubling.algebraMap_norm_eq (isCMExt_real E), map_mul]
  exact congrArg (_ * ·) (toAdele_cA z)
end GlobalTheory.GalOfCusp
