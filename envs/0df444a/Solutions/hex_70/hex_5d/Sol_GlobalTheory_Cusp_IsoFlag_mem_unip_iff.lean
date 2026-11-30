-- Prove2me | solution 1 for GlobalTheory.Cusp.IsoFlag.mem_unip_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T02:41:39.983134+00:00
-- url     : https://prove2.me/submissions/ce9caadb-bc2d-457c-9e74-da9d9a3b410c

import Mathlib
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HermitianSpaceBaseLatticeEqFrameLattice
import Definitions.hex_dd.hex_96.Def_Development_AbelianVarietyTheory_Definitions_Foundations_WittIndexEqZeroIff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Cusp
open scoped TensorProduct
open NumberField IsDedekindDomain Matrix
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups GlobalTheory.AutFunCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
open GlobalTheory.Cusp.IsoFlag
variable {V : HSpace E} (𝔉 : IsoFlag V)
variable (hc : CMData F E) (R : Type) [CommRing R] [Algebra F R]
variable {𝔉 hc R} {g : HA R hc.sig V.gram}
namespace GlobalTheory.Cusp.IsoFlag
theorem _root_.solution : g ∈ 𝔉.unip hc R ↔
    (∀ i : Fin 𝔉.k, ∀ x ∈ 𝔉.X i.succ, act hc V g (coordR V R x) - coordR V R x ∈ extSub (F := F) V R (𝔉.X i.castSucc)) ∧
      ∀ x ∈ perp V 𝔉.top, act hc V g (coordR V R x) - coordR V R x ∈ extSub (F := F) V R 𝔉.top :=
  mem_unip.trans (and_congr (forall_congr' fun i => mem_trivOn (𝔉.le_succ i)) (mem_trivOn 𝔉.iso))
end GlobalTheory.Cusp.IsoFlag
