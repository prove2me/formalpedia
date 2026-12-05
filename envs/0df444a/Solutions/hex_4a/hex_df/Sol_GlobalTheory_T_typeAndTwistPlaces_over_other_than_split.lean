-- Prove2me | solution 1 for GlobalTheory.T.typeAndTwistPlaces_over_other_than_split
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:28:11.891079+00:00
-- url     : https://prove2.me/submissions/24da5ee6-00fd-4e77-bad9-b30530e69a17

import Mathlib
import Definitions.hex_57.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeAndTwistPlacesOverOtherThanSplit
import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_9d.hex_57.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedLevel
import Definitions.hex_35.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypeAndTwistPlacesOverOtherThanSplitStatement
import Theorems.hex_ba.hex_3a.Thm_GlobalTheory_OtherPlaces_over_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.L2 Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem solution : ∀ (D : D7) (T : Type) (L : LevCh D T) (μ0 : T), L.Is μ0 → (∀ PP, PP ∈ L.Pg ↔ ∃ k v, PP = D.naut.plGw k v) → ∀ (t : T) (s : ReciprocityTheory.Aut.SplitPlace D.host.E), s.v ∉ gPl D → s.w ∈ L.Q t → (∀ PP ∈ L.Pg, ∃ v', NG.OverPl PP v' ∧ v' ≠ s.v) ∧ (∀ PP ∈ L.Q t, PP ≠ s.w → ∃ v', NG.OverPl PP v' ∧ v' ≠ s.v) := by
  first | exact @GlobalTheory.OtherPlaces.over_ne | exact GlobalTheory.OtherPlaces.over_ne | (intros; apply GlobalTheory.OtherPlaces.over_ne <;> assumption)
