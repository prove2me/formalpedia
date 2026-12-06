-- Prove2me | solution 1 for GlobalTheory.MtInProd.cutMat_one_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T00:34:48.996551+00:00
-- url     : https://prove2.me/submissions/ef183d71-19a5-4dd0-ac0a-a20b97d124c9

import Mathlib
import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_4d.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdMaximalCompactReductionPropertiesStatement
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_12.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProdLevelStdFrameTwoBlockUnipotentLevel

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MtInProd
variable {R S : Type} [CommRing R] [CommRing S] {n : ℕ}
namespace GlobalTheory.MtInProd
theorem _root_.solution (M : Matrix (Fin n) (Fin n) R) : cutMat 1 M = M := by
  rw [cutMat, one_smul, sub_self, zero_smul, add_zero]
end GlobalTheory.MtInProd
