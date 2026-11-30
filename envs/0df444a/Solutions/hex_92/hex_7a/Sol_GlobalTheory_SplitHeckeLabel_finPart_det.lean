-- Prove2me | solution 1 for GlobalTheory.SplitHeckeLabel.finPart_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:30:10.177246+00:00
-- url     : https://prove2.me/submissions/b08c487a-4ee1-4a3c-be05-c914860ac9ff

import Mathlib
import Definitions.hex_eb.hex_9d.Def_Formalism_LocalToGlobal_IndefiniteReal_ScalarOnPartsFull
import Definitions.hex_50.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LatticeElementaryDivisors
import Definitions.hex_2f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IrreducibleOfValued
import Definitions.hex_1e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCoordLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField Matrix Formalism.L2.Theta
  Formalism.IndefR.Mult
open scoped TensorProduct
open GlobalTheory GlobalTheory.SplitHeckeLabel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.SplitHeckeLabel
theorem _root_.solution {D : D7} (V : HSp D) (α : GA D V) (e u : Formalism.L2.Theta.AE D) (p : D.host.E) (k : ℕ)
    (h : e * (mt V α).det = e * incA D p ^ k * u) :
    finPart D e * (finMat D.sp.cm.sig V.gram α).det =
      finPart D e * inclR (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) p ^ k * finPart D u := by
  have hinc : finPart D (incA D p) = inclR (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Af D.host.F) p := rfl
  have hd : finPart D (mt V α).det = (finMat D.sp.cm.sig V.gram α).det := RingHom.map_det (finPart D) (mt V α)
  rw [← hd, ← hinc, ← RingHom.map_pow, ← RingHom.map_mul, ← RingHom.map_mul, ← RingHom.map_mul, h]
end GlobalTheory.SplitHeckeLabel
