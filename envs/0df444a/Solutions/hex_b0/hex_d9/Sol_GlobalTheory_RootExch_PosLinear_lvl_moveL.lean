-- Prove2me | solution 1 for GlobalTheory.RootExch.PosLinear.lvl_moveL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T13:25:01.160069+00:00
-- url     : https://prove2.me/submissions/98acba35-416c-41a8-8a03-448b42bacac7

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_3a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BesselDatumAuxiliaryVectorOrthogonalImage
import Definitions.hex_ec.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasureFundamentalDomainLtTop
import Definitions.hex_d7.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffRational
import Definitions.hex_89.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ActEEqOfConjRelated
import Definitions.hex_b6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoeffIntegrableContinuous
import Definitions.hex_91.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousUnitaryRootExchangeMap
import Definitions.hex_b1.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBesselExchangeGroupIffRootExchange
import Definitions.hex_e9.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryRootExchangeMirrorIdentityStatement
import Definitions.hex_21.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AnnihilatorSubsetCompact
import Definitions.hex_7a.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueNormalizedHaarMeasureAdelicUnitary
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_ae.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteBesselPeriodSesquilinear
import Theorems.hex_6f.hex_c7.Thm_GlobalTheory_RootExch_PosLinear_lvl_exL

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix GlobalTheory.IndefiniteRowSideFullHecke.BesselData GlobalTheory.RootExch
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RootExch GlobalTheory.RootExch.PosLinear
variable {D : D7} {A B : HSp D} {ι : A.V →ₗ[D.host.E] B.V}
namespace GlobalTheory.RootExch.PosLinear
theorem _root_.solution (P : PosDatum A B ι) (l) {β : GA D B → ℂ} (h : Lvl β) : Lvl (moveL P l β) := by
  induction l with
  | nil => exact h
  | cons a l ih => exact lvl_exL P.bes (P.ε a) (P.m a) _ ih
end GlobalTheory.RootExch.PosLinear
