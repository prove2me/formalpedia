-- Prove2me | solution 2 for Formalism.MainNotions.FormalGroupSystem.Pf.mem_deltaL
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:56:11.616424+00:00
-- url     : https://prove2.me/submissions/267502d5-e8e5-4f74-a322-24812f5e1348

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
theorem solution {O Kf : Type} [CommRing O] [Field Kf] [Algebra O Kf] {k : ℕ} {ν : Fin k → ℕ}
    {g : Matrix (Fin k) (Fin k) Kf} {F : MvPolynomial (Fin k × Fin k) Kf} :
    F ∈ deltaL O Kf k ν g ↔ ∃ f ∈ weyl O k k le_rfl ν, map (algebraMap O Kf) f = rowAct Kf g F := by 
  exact Iff.rfl
