-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.valued_adAt_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T22:49:56.0965+00:00
-- url     : https://prove2.me/submissions/5e662372-dd27-4570-a6d4-886fe67f5420

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_55.hex_02.Thm_GlobalTheory_Mem_Col2_LevRead_adAt_IE
import Theorems.hex_dd.hex_fe.Thm_Formalism_UG_P_afsplit_IE_int
import Theorems.hex_77.hex_76.Thm_GlobalTheory_Mem_Col2_mem_rInt_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)} (hP : P.under (𝓞 F) = v) {z : AfE F E}
    (h : prV (E := E) v z ∈ intV E v) : Valued.v (adAt F P z) ≤ 1 := by
  rw [← adAt_IE hP z]
  exact (mem_rInt_iff F E _).1 (afsplit_IE_int v _ h) P
end GlobalTheory.Mem.Col2.LevRead
