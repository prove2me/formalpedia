-- Prove2me | solution 1 for GlobalTheory.OneMapRef.Term.nsmul_root_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:07:32.363561+00:00
-- url     : https://prove2.me/submissions/1958f4de-fe0d-4dfc-9506-810a1db95377

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrthonormalNegFirstFamilyFrameCartanMove
import Definitions.hex_2f.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormIntegrality
import Definitions.hex_b5.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignExists
import Definitions.hex_32.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SplitFinitePointMovesVacuumToProjectionStatement
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormPeriodRelation
import Definitions.hex_a7.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicThetaOfTestFunctionExistsLawsFockVectorsStatement
import Definitions.hex_bb.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_IsLatticeVacuumIffSignedRationalFixed
import Definitions.hex_7d.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_CompletedTensorLatticeLatticeVacuumTransport
import Definitions.hex_c0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_WeilActionFixesLevelVectorUpToUnit
import Definitions.hex_98.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_HostElementIdempotentModTwo
import Definitions.hex_f4.hex_22.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_DualHalfLevelMarkingExistsAndMatch
import Definitions.hex_14.hex_da.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RdUEqConstMulClsSum
import Definitions.hex_b3.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicElementLatticeFullAndCompletion
import Definitions.hex_00.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormSignIndependent
import Theorems.hex_d6.hex_5f.Thm_GlobalTheory_OneMapRef_Term_modN_of_both
import Theorems.hex_fd.hex_26.Thm_GlobalTheory_OneMapRef_Term_inv_smul_nsmul
import Theorems.hex_46.hex_47.Thm_GlobalTheory_Dict_DualMark_nsmul_mem
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_21.hex_c3.Thm_GlobalTheory_PlaceModel_inv_smul_nsmul
import Theorems.hex_48.hex_d1.Thm_GlobalTheory_SW_HeckeId_Hyp_smul_mem
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Term
open GlobalTheory.Ker GlobalTheory.TensLatMove
variable {D : D7} {S T : HSp D}
variable {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host D.host.E} {Dw : Datum H} {l : Level H}
namespace GlobalTheory.OneMapRef.Term
theorem _root_.solution {r : ℕ} {L : Lt D.host.E r} {mk : Dw.La →ₗ[𝓞 D.host.E] (Fin r → D.host.E)} (hmk : ∀ a, mk a ∈ L)
    {a : Dw.La} (ha : a ∈ Mfr l • (⊤ : Submodule (𝓞 D.host.E) Dw.La)) {y : Fin r → D.host.E}
    (hy : y - (l.M : D.host.E)⁻¹ • mk a ∈ L) {B : ℕ}
    (hB : (B : 𝓞 D.host.E) • (Submodule.Quotient.mk a : LevQ Dw l) = 0) : B • y ∈ L := by
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hB
  obtain ⟨c, hc⟩ := modN_of_both (Submodule.smul_mem _ _ ha) hB
  rw [Nat.cast_smul_eq_nsmul] at hc
  have := add_mem (nsmul_mem hy B) (hmk c)
  rwa [smul_sub, smul_comm B, ← map_nsmul, hc, map_nsmul, inv_smul_nsmul, sub_add_cancel] at this
end GlobalTheory.OneMapRef.Term
