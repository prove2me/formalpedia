-- Prove2me | solution 1 for Formalism.L2.SG.GoodFamilyMass.lset_term
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:32:13.682642+00:00
-- url     : https://prove2.me/submissions/df6507b4-38ab-4b51-a170-06ea20924dad

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
import Theorems.hex_f6.hex_12.Thm_Formalism_L2_SG_GoodFamilyMass_lset_LamStd
import Theorems.hex_e2.hex_ba.Thm_Formalism_L2_SG_GoodFamilyMass_lset_N

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.GoodFamilyMass
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG Formalism.MainNotions.BridgeLemma
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
namespace Formalism.L2.SG.GoodFamilyMass
theorem _root_.solution {P : FPair H r} {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) :
    (∀ w, w ∈ d.L ↔ w ∈ H.Lset t.abelian₂ P.A.f) ∧ (∀ w, w ∈ d.L' ↔ w ∈ H.Lset t.abelian₂ P.B.f) := by
  obtain ⟨_, _, ⟨n, hn, _, hL⟩, ⟨n', hn', _, hL'⟩, _⟩ := ht
  refine ⟨fun w => ?_, fun w => ?_⟩
  · rw [hL, lset_LamStd P.A d.L w, lset_N P.A hn]
  · rw [hL', lset_LamStd P.B d.L' w, lset_N P.B hn']
end Formalism.L2.SG.GoodFamilyMass
