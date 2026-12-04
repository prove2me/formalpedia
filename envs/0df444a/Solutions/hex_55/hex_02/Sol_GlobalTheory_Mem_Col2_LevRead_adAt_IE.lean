-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.adAt_IE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:42:33.169324+00:00
-- url     : https://prove2.me/submissions/97f7d548-0bb6-4a02-82af-a1efe29a0f78

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_7d.hex_3f.Thm_GlobalTheory_Mem_Col2_LevRead_adAt_eps
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp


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
theorem _root_.solution {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)} (hP : P.under (𝓞 F) = v) (z : AfE F E) :
    adAt F P (afsplitIE v (prV (E := E) v z)) = adAt F P z := by
  subst hP
  rw [afsplit_decomp, map_mul, adAt_eps, one_mul]
end GlobalTheory.Mem.Col2.LevRead
