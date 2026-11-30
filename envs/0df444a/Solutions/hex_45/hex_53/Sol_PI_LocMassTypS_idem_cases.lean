-- Prove2me | solution 1 for PI.LocMassTypS.idem_cases
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:15:45.444435+00:00
-- url     : https://prove2.me/submissions/8e8cced0-eb54-4f81-9193-bb08eaed3454

import Definitions.hex_a9.hex_41.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SatSplit
import Definitions.hex_34.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_UnitaryLocalMassIdentity
import Definitions.hex_43.hex_8d.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_SplitIntLoc
import Definitions.hex_41.hex_92.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LocalMassType_SplitA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LocMassTypS
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.LocVol NumberField IsDedekindDomain
open scoped TensorProduct
open PI.LocMassTypW
variable {K A : Type} [Field K] [CommRing A] [Algebra K A] {e : A}
variable [FiniteDimensional K A] (h2 : Module.finrank K A = 2) (he : e * e = e) (h0 : e ≠ 0)
  (h1 : e ≠ 1)
namespace PI.LocMassTypS
theorem _root_.solution {a : K} (h : a * a = a) : a = 0 ∨ a = 1 := by
  have : a * (a - 1) = 0 := by rw [mul_sub, mul_one, h, sub_self]
  rcases mul_eq_zero.1 this with h' | h'
  · exact Or.inl h'
  · exact Or.inr (sub_eq_zero.1 h')
end PI.LocMassTypS
