-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.pull_spec1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T06:30:36.722121+00:00
-- url     : https://prove2.me/submissions/585ec03b-2e0b-46ba-988b-336bdf75e937

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_normAt_eq_sqrt
import Theorems.hex_75.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_of_form_spec
import Theorems.hex_63.hex_5b.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_posAt_comp
import Theorems.hex_59.hex_db.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_isSesq_comp
import Theorems.hex_56.hex_f4.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_posAt_maj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K]
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
theorem _root_.solution (B : HLat K) {W κ : Type} [AddCommGroup W] [Module K W] [Module (𝓞 K) W]
    [IsScalarTower (𝓞 K) K W] [Fintype κ] [DecidableEq κ] (c : Basis κ K W) (f : W →ₗ[K] B.V)
    (hB : FrameOK B) (hf : Function.Injective f) :
    FrameOK (pull B c f) ∧
    (∀ v (x y : W), majAt (pull B c f).b (pull B c f).X v x y = majAt B.b B.X v (f x) (f y)) ∧
    (∀ v (x : W), normAt (pull B c f).b (pull B c f).X v x = normAt B.b B.X v (f x)) := by
  have hS : IsSesq (fun v x y => majAt B.b B.X v (f x) (f y)) :=
    isSesq_comp (isSesq_maj B.b B.X) f
  have hPos : PosAt c (fun v x y => majAt B.b B.X v (f x) (f y)) :=
    posAt_comp B.b c (isSesq_maj B.b B.X) (posAt_maj B.b B.X hB) f hf
  obtain ⟨h1, h2, h3⟩ := of_form_spec K W κ c (B.L.comap (f.restrictScalars (𝓞 K))) _ hS hPos
  refine ⟨h1, h2, fun v x => ?_⟩
  rw [h3, normAt_eq_sqrt]
end Formalism.L2.GlobalTheoryTheory.HLatOps
