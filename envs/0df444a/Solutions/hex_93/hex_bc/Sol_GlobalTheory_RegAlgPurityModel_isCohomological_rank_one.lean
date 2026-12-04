-- Prove2me | solution 1 for GlobalTheory.RegAlgPurityModel.isCohomological_rank_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:26:33.116483+00:00
-- url     : https://prove2.me/submissions/b7def604-402c-42a2-992d-2976e121f961

import Mathlib
import Definitions.hex_af.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__RegularAlgebraicPurity_b7c1bd28837ca047
import Definitions.hex_01.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinGLMemOfPow
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_93.hex_34.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsCohomologicalRankOne_85e334ea0c655683
import Theorems.hex_4b.hex_c7.Thm_GlobalTheory_RegAlgPurityModel_isCohomological_char
import Theorems.hex_e9.hex_dc.Thm_GlobalTheory_CuspRep_RankOne_exists_eq_twist


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GKCoh
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegAlgPurityModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.RegAlgPurityModel
theorem _root_.solution (π : CuspSub E 1) (h : (CG.mk π).IsRegAlg) : IsCohomological π := by
  obtain ⟨χ, rfl⟩ := RankOne.exists_eq_twist π
  choose n hn using (CG.isRegAlg_ofChar χ).1 h
  exact isCohomological_char χ n hn
end GlobalTheory.RegAlgPurityModel
