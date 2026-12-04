-- Prove2me | solution 1 for GlobalTheory.GeoLevel.isDetRoot_of_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T14:01:49.019489+00:00
-- url     : https://prove2.me/submissions/3dd8ad26-dd96-4807-941d-c626ff1de73a

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_c5.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIdeleExistsLocalApprox
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_89.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqProdLocalComponentsApproximating
import Definitions.hex_8b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneRootCongruentOddHostField
import Definitions.hex_cb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOne
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_ce.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetReducedBlockEqResidueDet
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_ec.hex_c2.Thm_GlobalTheory_PlaceIdem_finPart_cA
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_a4.hex_7b.Thm_GlobalTheory_PlaceIdem_parts_inj
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links
  Formalism.L2.JoinChr Formalism.L2.Host Formalism.L2.DIV Formalism.IndefR.Lev
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.GeoLevel
variable {D : D7}
namespace GlobalTheory.GeoLevel
theorem _root_.solution {V : HSp D} {k : GA D V} (hk : k ∈ GfC V) {x : (AE D)ˣ} (h1 : infPart D (x : AE D) = 1)
    (h2 : finPart D (x : AE D) = (finHom V k).1.det * sigR (Af D.host.F) D.sp.cm.sig (finPart D (x : AE D))) :
    IsDetRoot V k x := by
  have e1 : infPart D (matHom V k).1.det = 1 := by
    have h : infHom V k = 1 := hk
    have h' : (infHom V k).1.det = 1 := by rw [h]; exact Matrix.det_one
    exact ((infPart D).map_det _).trans h'
  have e2 : finPart D (matHom V k).1.det = (finHom V k).1.det := (finPart D).map_det _
  refine GlobalTheory.PlaceIdem.parts_inj D _ _ ?_ ?_
  · rw [RingHom.map_mul, e1, one_mul]
    exact h1.trans ((GlobalTheory.PlaceIdem.infPart_cA D _).trans (by rw [h1, RingHom.map_one])).symm
  · rw [RingHom.map_mul, e2]
    exact h2.trans (congrArg _ (GlobalTheory.PlaceIdem.finPart_cA D _).symm)
end GlobalTheory.GeoLevel
