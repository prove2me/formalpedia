-- Prove2me | solution 1 for GlobalTheory.Mem.TypePrimes.Red.mem_lowIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:21.25137+00:00
-- url     : https://prove2.me/submissions/0911b429-11b5-457a-912a-2d76d0b24e90

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_ae.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGLocIdGChiTied
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_5a.hex_86.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ColumnCharacterReductionEqExp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TypePrimes GlobalTheory.Mem.TypePrimes.Red
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (v : HeightOneSpectrum (𝓞 F)) (f : E →+* v.adicCompletion F)
namespace GlobalTheory.Mem.TypePrimes.Red
theorem _root_.solution {x : 𝓞 E} : x ∈ lowIdeal v f ↔ Valued.v (f (x : E)) < 1 := Iff.rfl
end GlobalTheory.Mem.TypePrimes.Red
