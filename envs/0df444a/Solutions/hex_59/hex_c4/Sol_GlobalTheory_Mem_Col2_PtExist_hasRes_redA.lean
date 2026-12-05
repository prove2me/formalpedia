-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PtExist.hasRes_redA
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T23:44:33.938473+00:00
-- url     : https://prove2.me/submissions/f187a799-21f3-4c29-88df-e24a9ebec376

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Theorems.hex_36.hex_99.Thm_GlobalTheory_Mem_Col2_PtExist_valued_lt_of_mem
import Theorems.hex_b9.hex_75.Thm_Formalism_L2_DIV_resS_oToS
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_Mem_Col2_adAt_inclE


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 ReciprocityTheory.Neutral.Bridge.HCFR Neutral.B1
open Formalism.L2.Host (HChar atFin)
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PtExist
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "ι" => Formalism.UG.inclE (F := F) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.Mem.Col2.PtExist
theorem _root_.solution [StarRing E] (P : HeightOneSpectrum (𝓞 E)) {a : AfE F E} (ha : a ∈ RInt F E) :
    HasRes P (adAt F P a) (redA P a) := by
  obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective (redA P a)
  refine ⟨r, hr, ?_⟩
  have h0 : resS F P (⟨a, ha⟩ - oToS F E r) = 0 := by
    rw [map_sub, resS_oToS, ← redA_int, hr, sub_self]
  have h1 := valued_lt_of_mem (Formalism.L2.Col.mem_idS_of_resS h0)
  rw [← adAt_inclE F, ← map_sub]
  exact h1
end GlobalTheory.Mem.Col2.PtExist
