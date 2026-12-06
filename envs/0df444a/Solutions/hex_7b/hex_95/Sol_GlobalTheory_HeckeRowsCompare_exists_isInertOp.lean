-- Prove2me | solution 1 for GlobalTheory.HeckeRowsCompare.exists_isInertOp
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:27:58.873898+00:00
-- url     : https://prove2.me/submissions/90e23d11-694b-4a76-b6df-71f0bdb180a6

import Mathlib
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Definitions.hex_9f.hex_1d.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_InertLocalIndices
import Definitions.hex_4b.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LocSplitProdRight
import Definitions.hex_8c.hex_83.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SupportedSubgroupSplitCommutePrimeIdempotents
import Definitions.hex_d2.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertPlaceHeckeDoubleCosetsInverseRepsLabel
import Definitions.hex_17.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LevelHyperspecialTrivialCharacterSplitsOffPlaces
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_4e.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsPrimeIdemOfInert
import Theorems.hex_47.hex_10.Thm_GlobalTheory_HeckeRowsCompare_e_mem
import Theorems.hex_70.hex_70.Thm_GlobalTheory_HeckeRowsCompare_exists_op
import Theorems.hex_de.hex_59.Thm_GlobalTheory_HeckeRowsCompare_local_at
import Theorems.hex_2c.hex_60.Thm_GlobalTheory_HeckeRowsCompare_mem_iff_range
import Theorems.hex_39.hex_ab.Thm_GlobalTheory_HeckeRowsCompare_mem_locGrp
import Theorems.hex_45.hex_9e.Thm_GlobalTheory_HkB_LocSplit_dcOp_mem
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev
open scoped TensorProduct
open GlobalTheory GlobalTheory.HeckeRowsCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks} {F : Face D A}
theorem solution (hC : R.Char F) {t : T} (i : IndefiniteRowSideFullHecke.HeckeIntertwinersInert.InertIx R t) : ∃ U, IndefiniteRowSideFullHecke.HeckeIntertwinersInert.IsInertOp R t i U := by
  exact exists_op (R.HX t) (hC.models.HX t).1 i.1.2.2 fun f => by
    have h := local_at hC (forget i)
    exact (mem_iff_range (hC.models.HX t)).1 (GlobalTheory.HkB.LocSplit.dcOp_mem _ _ h.1 h.2.1 i.2.2.2.2.2.2
      (fun a ha => (mem_locGrp _).2 (i.2.2.2.2.2.1 a ha)) (e_mem hC t f))
