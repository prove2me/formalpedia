-- Prove2me | solution 1 for GlobalTheory.JointHarm.DeltaEig.inv_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:52:46.10116+00:00
-- url     : https://prove2.me/submissions/6ef3f885-a748-4758-9141-f377749a8de7

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_a7.hex_dc.Def_Formalism_LocalRingCardinality_DataTies
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolRepOfIsTau
import Definitions.hex_6c.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FsubMinorMinus

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum GlobalTheory.JointHarm
open scoped TensorProduct InnerProductSpace Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.DeltaEig
namespace GlobalTheory.JointHarm.DeltaEig
theorem _root_.solution {m : ℕ} (M : Matrix (Fin m) (Fin m) ℂ) (hM : IsUnit M) (w : Fin m → ℤ)
    (h : ∀ a b, M a b ≠ 0 → w a ≤ w b) (a b : Fin m) (hab : M⁻¹ a b ≠ 0) : w a ≤ w b := by
  obtain ⟨_⟩ := hM.nonempty_invertible
  have h1 : M.BlockTriangular w := fun i j hij => by
    by_contra h0
    exact absurd (h i j h0) (not_le.2 hij)
  have h2 := Matrix.blockTriangular_inv_of_blockTriangular h1
  by_contra h3
  exact hab (h2 (not_le.1 h3))
end GlobalTheory.JointHarm.DeltaEig
