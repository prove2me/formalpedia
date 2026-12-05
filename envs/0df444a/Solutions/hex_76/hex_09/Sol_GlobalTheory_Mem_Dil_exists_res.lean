-- Prove2me | solution 1 for GlobalTheory.Mem.Dil.exists_res
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:20:46.699367+00:00
-- url     : https://prove2.me/submissions/1aea90bd-a424-4d07-a177-14bfe81aa499

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_56.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceProjectionZeroIntegralIffComponentsAbove
import Definitions.hex_96.hex_49.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiamondElementIntegralSupportLastRow
import Theorems.hex_d4.hex_25.Thm_GlobalTheory_Mem_Col2_PtExist_adAt_idem
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_Mem_Col2_PtExist_hasRes_redA
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_Mem_Col2_adAt_apply
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Dil
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (z : AfE F E) (h : Valued.v (adAt F P z) ≤ 1) :
    ∃ c : 𝓞 E, Valued.v (adAt F P z - algebraMap E _ (algebraMap (𝓞 E) E c)) < 1 := by
  classical
  have hz : PtExist.idem F P * z ∈ RInt F E := (mem_rInt_iff F E _).2 fun w => by
    rw [← adAt_apply, map_mul, PtExist.adAt_idem]
    split_ifs with hw
    · subst hw; simpa using h
    · simp
  obtain ⟨c, -, hc⟩ := PtExist.hasRes_redA P hz
  refine ⟨c, ?_⟩
  rwa [map_mul, PtExist.adAt_idem, if_pos rfl, one_mul] at hc
