-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.DilPt.pullbackVector_triple_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:59:54.776435+00:00
-- url     : https://prove2.me/submissions/96f83005-e55a-46aa-bc79-d929bf46e195

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_68.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPointOfLastCoordinateDilationOnePrime
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Matrix
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.DilPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.Mem.Col2.DilPt
theorem _root_.solution {n : ℕ} (y δ k : GL (Fin n) (AfE F E)) (x : Sp E n) :
    GlobalTheory.Mem.Col2.pullV (y * δ * k) x =
      ((k⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) *ᵥ
        (((δ⁻¹ : GL (Fin n) (AfE F E)) : Matrix (Fin n) (Fin n) (AfE F E)) *ᵥ GlobalTheory.Mem.Col2.pullV y x) := by
  unfold GlobalTheory.Mem.Col2.pullV
  rw [_root_.mul_inv_rev, _root_.mul_inv_rev, Units.val_mul, Units.val_mul, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
end GlobalTheory.Mem.Col2.DilPt
