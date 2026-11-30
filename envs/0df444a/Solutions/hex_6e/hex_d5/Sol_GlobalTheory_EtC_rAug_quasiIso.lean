-- Prove2me | solution 1 for GlobalTheory.EtC.rAug_quasiIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T20:55:42.74004+00:00
-- url     : https://prove2.me/submissions/b2819060-bf09-4cae-9888-3988f4bbd021

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
variable {R S : Type} [CommRing R] [CommRing S]
namespace GlobalTheory.EtC
theorem _root_.solution (φ : R →+* S) {F : Shv S} {C : Cx S} (ε : sgl F ⟶ C) [QuasiIso ε] : QuasiIso (rAug φ ε) := by
  unfold rAug
  have h1 : QuasiIso ((rcx φ).map ε) := HomologicalComplex.quasiIso_map_of_preservesHomology ε (restr φ)
  have h2 : QuasiIso ((HomologicalComplex.singleMapHomologicalComplex (restr φ) (ComplexShape.up ℤ) 0).inv.app F) :=
    quasiIso_of_isIso _
  exact quasiIso_comp (hφ := h2) (hφ' := h1) _ _
end GlobalTheory.EtC
