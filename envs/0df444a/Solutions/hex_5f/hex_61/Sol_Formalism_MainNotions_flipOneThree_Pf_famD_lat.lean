-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.famD_lat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:30:42.335079+00:00
-- url     : https://prove2.me/submissions/830a9d3c-e453-42b0-8ad5-d960ec1c5686

import Definitions.hex_25.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_CloudIsoDef
import Definitions.hex_0e.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_Tensor
import Definitions.hex_46.hex_12.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_TensorKP
import Definitions.hex_62.hex_9f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FunctorComparisonOfSingleWeight
import Definitions.hex_0f.hex_4b.Def_Formalism_SharpRestriction_GrowthBounds_HermitianTensor_LamPolySmulRight
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_db.hex_3b.Thm_Formalism_MainNotions_G_LatticeSystems_lb_D_det


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (O : Type) {Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {n' k : ℕ}
    (gs : Fin n' → Matrix (Fin k) (Fin k) Kf) (hgs : ∀ s, IsUnit (gs s).det) (c : Kf) (hc : c ≠ 0) (s : Fin n') :
    IsLattice O (famD O gs c s) :=
  ⟨gs s * lb_D k 1 c, by rw [Matrix.det_mul]; exact (hgs s).mul (lb_D_det k 1 c hc), rfl⟩
end Formalism.MainNotions.flipOneThree.Pf
