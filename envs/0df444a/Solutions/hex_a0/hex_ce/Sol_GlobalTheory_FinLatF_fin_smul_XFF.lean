-- Prove2me | solution 1 for GlobalTheory.FinLatF.fin_smul_XFF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T07:43:08.713854+00:00
-- url     : https://prove2.me/submissions/67c7a440-a61c-4efc-82ef-a44f190cdba0

import Mathlib
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_46.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIntertwinerRepTrivialRealPoints
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_a0.hex_13.Thm_GlobalTheory_HeisThetaF_smul_eq_zero_of_map_infPartF
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix Topology
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF MeasureTheory GlobalTheory.FinWeil
noncomputable section
open GlobalTheory GlobalTheory.FinLatF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {nS nT : ℕ}
namespace GlobalTheory.FinLatF
theorem _root_.solution (x : XFF F E nS nT) : pairA F 0 1 • (x : WOF F E nS nT) = x := by
  have h1 : pairA F 1 0 • (x : WOF F E nS nT) = 0 := GlobalTheory.HeisThetaF.smul_eq_zero_of_map_infPartF x.fin
  have h2 : pairA F 0 1 = 1 - pairA F 1 0 := Prod.ext (by show (0 : Ainf F) = 1 - 1; rw [sub_self])
    (by show (1 : Af F) = 1 - 0; rw [sub_zero])
  rw [h2, sub_smul, one_smul, h1, sub_zero]
end GlobalTheory.FinLatF
