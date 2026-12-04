-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PtExist.valued_pullV_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:45:44.59271+00:00
-- url     : https://prove2.me/submissions/4fb7f616-5e8e-478c-8f57-63560f7925bd

import Mathlib
import Definitions.hex_bb.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ReferenceCharactersFactorTame
import Definitions.hex_6b.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFiniteAdelicPointLatticeEqSelfDual
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Theorems.hex_9c.hex_3b.Thm_GlobalTheory_CharValCompare_val_of_notMem
import Theorems.hex_a5.hex_bc.Thm_GlobalTheory_Mem_Col2_adAt_apply
import Theorems.hex_bf.hex_f3.Thm_GlobalTheory_Mem_Col2_adAt_inclE
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff
import Theorems.hex_7d.hex_35.Thm_GlobalTheory_Mem_Col2_valued_algebraMap
import Theorems.hex_32.hex_44.Thm_GlobalTheory_ZH_RatModel_val_of_notMem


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
variable [StarRing E] (hc : CMData F E)
local notation "σ" => Formalism.UG.sigR (CMData.sig hc) (FiniteAdeleRing (𝓞 F) F)
variable (Q : Finset (HeightOneSpectrum (𝓞 E)))
variable {hc Q} {n : ℕ}
namespace GlobalTheory.Mem.Col2.PtExist
theorem _root_.solution (x : GL (Fin n) (AfE F E)) {P : HeightOneSpectrum (𝓞 E)} {v : Sp E n}
    (hv : v ∈ Formalism.HermitianLatticesTheory.localization₂ P.asIdeal (Formalism.UG.CS.globLat x (stdLat E n))) (i : Fin n) :
    Valued.v (adAt F P (Formalism.L2.Col.pullV x v i)) ≤ 1 := by
  obtain ⟨s, hs, h⟩ := (mem_locP _ _ _).1 hv
  have h1 := (mem_rInt_iff F E _).1 ((mem_globLat x _).1 h i) P
  rwa [← adAt_apply, pullV_osmul, map_mul, map_mul, adAt_inclE, valued_algebraMap, CharValCompare.val_of_notMem hs,
    one_mul] at h1
end GlobalTheory.Mem.Col2.PtExist
