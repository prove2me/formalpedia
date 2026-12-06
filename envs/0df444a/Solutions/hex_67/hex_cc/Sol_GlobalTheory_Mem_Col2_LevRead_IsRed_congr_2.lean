-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.LevRead.IsRed.congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:45:23.794431+00:00
-- url     : https://prove2.me/submissions/6e56d3c6-cf18-43a6-b92f-f9bed2c9ab97

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_f3.hex_97.Thm_GlobalTheory_Mem_Col2_LevRead_bc_adAt_congr
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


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
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.LevRead
namespace IsRed
theorem _root_.solution {v : HeightOneSpectrum (𝓞 F)} (hP : P.under (𝓞 F) = v) {x y : GL (Fin n) (AfE F E)}
    (e : bc (prV (E := E) v) x = bc (prV (E := E) v) y) {A : Matrix (Fin n) (Fin n) (𝓞 E ⧸ P.asIdeal)} (h : IsRed P x A) :
    IsRed P y A := fun i j => bc_adAt_congr hP e i j ▸ h i j
end IsRed
end GlobalTheory.Mem.Col2.LevRead
