-- Prove2me | solution 1 for GlobalTheory.Mem.Isom.map_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T10:09:11.110488+00:00
-- url     : https://prove2.me/submissions/1aae833b-57ed-4d9b-8cff-9a5ee295cd3c

import Mathlib
import Definitions.hex_49.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_LocalNewformFunction
import Definitions.hex_6e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousAdelicUnitaryEmbedding
import Definitions.hex_02.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSmoothAutomorphicFunctionTranslateAtRealPlace
import Definitions.hex_ec.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousKapSymm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Isom
open Formalism.UG (cT cT_mul cT_one)
variable {D : D7}
namespace GlobalTheory.Mem.Isom
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] {m n : ℕ} (ι : A →+* B) (P : Matrix (Fin m) (Fin n) A)
    (Q : Matrix (Fin n) (Fin m) A) (x : Matrix (Fin n) (Fin n) A) : (P * x * Q).map ι = P.map ι * x.map ι * Q.map ι := by
  rw [Matrix.map_mul, Matrix.map_mul]
end GlobalTheory.Mem.Isom
