-- Prove2me | solution 2 for GlobalTheory.SympGen.Sp.sInv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:26:12.620735+00:00
-- url     : https://prove2.me/submissions/3cf73838-d01d-462b-b594-8e6d4dca0dcd

import Mathlib
import Definitions.hex_88.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealisedOne
import Definitions.hex_83.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymplecticBlockGeneratorsLagrangianNormalF
import Definitions.hex_db.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticMemClosureGenerators
import Theorems.hex_c0.hex_48.Thm_GlobalTheory_SympGen_mul_sInv
import Theorems.hex_29.hex_db.Thm_GlobalTheory_SympGen_Sp_of_mul_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory GlobalTheory.SympGen
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]
namespace GlobalTheory.SympGen
namespace Sp
theorem _root_.solution {g : Matrix (κ ⊕ κ) (κ ⊕ κ) F} (hg : Sp g) : Sp (sInv g) :=
  Sp.of_mul_eq_one hg (mul_sInv hg)
end Sp
end GlobalTheory.SympGen
