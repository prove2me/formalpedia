-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent.idOf_coe
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T19:50:46.972353+00:00
-- url     : https://prove2.me/submissions/29763ce8-6bdf-4289-8d34-0b88c4a642c6

import Definitions.hex_5b.hex_a3.Def_Formalism_SharpRestriction_Divisibility_PlaceRankTwoOne
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_04.hex_e9.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_DiscrB
import Definitions.hex_d2.hex_e5.Def_Formalism_DirichletDensity_HostDensityArith
import Definitions.hex_b7.hex_d2.Def_Formalism_SharpRestriction_Divisibility_JetPolynomialLogs_AnnihilatorMulRelativeDifferent
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.placeRankTwoOne NumberField Formalism.FrobeniusOrbits
open scoped Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Bridge Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
namespace Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
theorem _root_.solution (D : D7) (τ : D.what₂.Tau) (I : Ideal (𝓞 D.host.E)) :
    idOf D τ (I : FractionalIdeal (nonZeroDivisors (𝓞 D.host.E)) D.host.E) =
      IsLocalization.coeSubmodule D.what₂.LL (I.map (RingOfIntegers.mapRingHom (embTau D τ))) := by
  unfold idOf
  rw [Ideal.map, IsLocalization.coeSubmodule_span]
  congr 1
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨x', hx', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).mp hx
    exact ⟨_, ⟨x', hx', rfl⟩, rfl⟩
  · rintro ⟨_, ⟨x', hx', rfl⟩, rfl⟩
    exact ⟨algebraMap _ _ x', (FractionalIdeal.mem_coeIdeal _).mpr ⟨x', hx', rfl⟩, rfl⟩
end Formalism.MainNotions.DIV.Bridge.LogAbsNormDifferent
