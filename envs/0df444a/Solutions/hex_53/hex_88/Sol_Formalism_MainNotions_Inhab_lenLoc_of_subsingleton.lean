-- Prove2me | solution 1 for Formalism.MainNotions.Inhab.lenLoc_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T09:46:15.692405+00:00
-- url     : https://prove2.me/submissions/b48e4be0-2ec7-4d5c-b968-d1dc9ce5ee2d

import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain
namespace Formalism.MainNotions.Inhab
theorem _root_.solution {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    [Subsingleton V] (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) : DV.lenLoc w A B = 0 := by
  let _ : w.asIdeal.IsPrime := w.isPrime
  unfold DV.lenLoc
  rw [Module.length_eq_zero_iff]
  have h1 : Subsingleton (↥B ⧸ A.comap B.subtype) := by
    have : Subsingleton ↥B := ⟨fun a b => Subtype.ext (Subsingleton.elim _ _)⟩
    infer_instance
  infer_instance
end Formalism.MainNotions.Inhab
