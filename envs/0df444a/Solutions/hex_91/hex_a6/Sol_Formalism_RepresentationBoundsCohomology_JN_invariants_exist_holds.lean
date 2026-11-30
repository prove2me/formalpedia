-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.JN.invariants_exist_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T23:37:17.600154+00:00
-- url     : https://prove2.me/submissions/aa00b479-3c97-42a8-8f8e-e12220b69293

import Definitions.hex_f2.hex_34.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_GammaSubOneStatedForm
import Definitions.hex_b3.hex_46.Def_Formalism_WachLatticeTwists_WachProductBases_WachConsequencesFurther
import Definitions.hex_18.hex_35.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_GammaSubOneInvariantsHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2
namespace Formalism.RepresentationBoundsCohomology.JN
theorem _root_.solution : StatInvExists := by
  intro O A A₀ _ _ _ _ _ S B Δ _ _ _ IB ι pr D _ _ _ _ W ρ hρ hφ hγ
  let T : Submodule O (ι → D) :=
    { carrier := {x | ∀ i d, ρ i d (x i) = x i}
      add_mem' := by
        intro a b ha hb i d
        rw [Pi.add_apply, map_add, ha, hb]
      zero_mem' := by
        intro i d
        rw [Pi.zero_apply, map_zero]
      smul_mem' := by
        intro c x hx i d
        rw [Pi.smul_apply, map_smul, hx] }
  have hinv : ∀ (a : A₀) (d : Δ), d • IB.j a = IB.j a := fun a => (IB.j_range _).2 ⟨a, rfl⟩
  let sm : A₀ → ↥T → ↥T := fun a x => ⟨fun i => IB.j a • x.1 i, fun i d => by
    show ρ i d (IB.j a • x.1 i) = _
    rw [hρ, hinv, x.2 i d]⟩
  letI : Module A₀ ↥T :=
    { smul := sm
      one_smul := fun x => Subtype.ext (funext fun i => by
        show IB.j 1 • x.1 i = x.1 i
        rw [map_one, one_smul])
      mul_smul := fun a b x => Subtype.ext (funext fun i => by
        show IB.j (a * b) • x.1 i = IB.j a • IB.j b • x.1 i
        rw [map_mul, mul_smul])
      smul_zero := fun a => Subtype.ext (funext fun i => by
        show IB.j a • (0 : D) = 0
        rw [smul_zero])
      smul_add := fun a x y => Subtype.ext (funext fun i => by
        show IB.j a • (x.1 i + y.1 i) = IB.j a • x.1 i + IB.j a • y.1 i
        rw [smul_add])
      add_smul := fun a b x => Subtype.ext (funext fun i => by
        show IB.j (a + b) • x.1 i = IB.j a • x.1 i + IB.j b • x.1 i
        rw [map_add, add_smul])
      zero_smul := fun x => Subtype.ext (funext fun i => by
        show IB.j 0 • x.1 i = 0
        rw [map_zero, zero_smul]) }
  haveI : IsScalarTower O A₀ ↥T := ⟨fun o a x => Subtype.ext (funext fun i => by
    show IB.j (o • a) • x.1 i = o • (IB.j a • x.1 i)
    rw [map_smul, smul_assoc])⟩
  let φ' : ↥T →ₗ[O] ↥T :=
    { toFun := fun x => ⟨fun i => W.φ i (x.1 (pr i)), fun i d => by
        show ρ i d (W.φ i (x.1 (pr i))) = _
        rw [← hφ, x.2]⟩
      map_add' := fun x y => Subtype.ext (funext fun i => map_add (W.φ i) _ _)
      map_smul' := fun c x => Subtype.ext (funext fun i => map_smul (W.φ i) _ _) }
  let γ' : ↥T →ₗ[O] ↥T :=
    { toFun := fun x => ⟨fun i => W.γ i (x.1 i), fun i d => by
        show ρ i d (W.γ i (x.1 i)) = _
        rw [← hγ, x.2]⟩
      map_add' := fun x y => Subtype.ext (funext fun i => map_add (W.γ i) _ _)
      map_smul' := fun c x => Subtype.ext (funext fun i => map_smul (W.γ i) _ _) }
  exact ⟨↥T, inferInstance, inferInstance, inferInstance, inferInstance, T.subtype, φ', γ',
    Subtype.val_injective, fun _ _ _ => rfl,
    fun x => ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, by rintro ⟨x', rfl⟩; exact x'.2⟩,
    fun _ _ => rfl, fun _ _ => rfl, hρ⟩
end Formalism.RepresentationBoundsCohomology.JN
