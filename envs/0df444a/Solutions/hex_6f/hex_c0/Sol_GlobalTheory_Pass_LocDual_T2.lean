-- Prove2me | solution 1 for GlobalTheory.Pass.LocDual.T2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T10:28:52.43078+00:00
-- url     : https://prove2.me/submissions/3a29c8b5-8f05-4de2-92fb-5d37e1d74dab

import Mathlib
import Definitions.hex_17.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSummandTw
import Definitions.hex_28.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LengthModuloSpanLeOfForallFinsetStatement
import Definitions.hex_76.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftAllSubSumsOfLiftFamilyMatrixFamilyStatement
import Definitions.hex_7b.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCocyclesMemSpanPushoutSummandLatticeStatement
import Definitions.hex_78.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentialFamilySummandRestrictionStatement
import Definitions.hex_77.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CrystallinePotentialFamilyStatement
import Definitions.hex_bb.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCountDualLiftingProof

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocDual
namespace GlobalTheory.Pass.LocDual
theorem _root_.solution {O M : Type} [CommRing O] [AddCommGroup M] [Module O M] {S S' : Submodule O M} (H : Submodule O M)
    (h : S ≤ S') : BlochKatoDuality.lenMod S H ≤ BlochKatoDuality.lenMod S' H := by
  unfold BlochKatoDuality.lenMod
  have hle : S ⊔ H ≤ S' ⊔ H := sup_le_sup_right h H
  let f : ↥(S ⊔ H) ⧸ H.comap (S ⊔ H).subtype →ₗ[O] ↥(S' ⊔ H) ⧸ H.comap (S' ⊔ H).subtype :=
    Submodule.mapQ _ _ (Submodule.inclusion hle) (fun x hx => hx)
  refine Module.length_le_of_injective f ?_
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro z hz
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  rw [LinearMap.mem_ker] at hz
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  have := (Submodule.Quotient.mk_eq_zero _).1 hz
  exact this
end GlobalTheory.Pass.LocDual
