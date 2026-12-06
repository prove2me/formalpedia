-- Prove2me | solution 1 for GlobalTheory.PositionPeel.polyAt_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T06:15:10.540484+00:00
-- url     : https://prove2.me/submissions/82cf76ad-76fa-4af2-b3ac-44c606f264e6

import Mathlib
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_25.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockCentre
import Definitions.hex_9f.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIdTorusEltOne
import Definitions.hex_9b.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToIdeleESymm
import Definitions.hex_ad.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsContinuousSplitTorusSectionStatement
import Definitions.hex_55.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementUniqueStatement
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusElementMulStatement
import Definitions.hex_3d.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitTorusInLeviParabolicStatement
import Definitions.hex_5c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalSplitTorusRationalPointsStatement
import Definitions.hex_cc.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitElementIsTorusElementStatement
import Definitions.hex_61.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepSumSurjectiveInitialSegmentStatement
import Definitions.hex_3a.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormExpCharacterSingleStatement
import Definitions.hex_a9.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelicFrameTorusElementMatrixEqStatement
import Definitions.hex_b2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishes
import Theorems.hex_f1.hex_27.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PositionPeel
open Matrix GlobalTheory.StdPar GlobalTheory.IdTorus
open Formalism.UG (cT)
open GlobalTheory.Doubling (absE conjUnit)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.PositionPeel
theorem _root_.solution {V : Type} [AddCommGroup V] [Module ℂ V] {A B : Module.End ℂ V} (h : Commute A B) (L : List ℂ) :
    Commute (polyAt A L) B := by
  unfold polyAt
  refine Commute.list_prod_left _ _ fun x hx => ?_
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
  exact h.sub_left ((Commute.one_left B).smul_left c)
end GlobalTheory.PositionPeel
