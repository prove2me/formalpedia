-- Prove2me | solution 1 for GroundTheory.ProfCoh.map_two_injective_of_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:38:17.561152+00:00
-- url     : https://prove2.me/submissions/be9e17b3-c4df-4eb0-bbba-f50ec0531c6a

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Theorems.hex_f0.hex_88.Thm_GroundTheory_GroupCoh_inflation_two_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits groupCohomology IntermediateField
universe u
variable {k Q P : Type u} [CommRing k] [Group Q] [Group P]
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : Q →* P) (hf : Function.Surjective f)
    {B : Rep.{u} k P} {A : Rep.{u} k Q} (φ : Rep.res f B ⟶ A) (hφ : Function.Injective φ.hom)
    (hrange : ∀ a : A, (∀ s ∈ f.ker, A.ρ s a = a) → ∃ b, φ.hom b = a)
    (h1 : IsZero (groupCohomology (Rep.res f.ker.subtype A) 1)) :
    Function.Injective (groupCohomology.map f φ 2).hom := by
  let S := f.ker
  let e : Q ⧸ S ≃* P := QuotientGroup.quotientKerEquivOfSurjective f hf
  have hmem : ∀ b : B, φ.hom b ∈ Representation.invariants (A.ρ.comp S.subtype) := by
    intro b s
    have hc := Rep.hom_comm_apply φ (s : Q) b
    have hs : f (s : Q) = 1 := s.2
    change φ.hom (B.ρ (f s) b) = A.ρ s (φ.hom b) at hc
    rw [hs, map_one, Module.End.one_apply] at hc
    exact hc.symm
  let ψ : B →ₗ[k] Representation.invariants (A.ρ.comp S.subtype) :=
    LinearMap.codRestrict _ φ.hom.toLinearMap hmem
  have hψ : Function.Bijective ψ := by
    refine ⟨fun b b' hb => hφ (congrArg Subtype.val hb), fun a => ?_⟩
    obtain ⟨b, hb⟩ := hrange a.1 fun s hs => a.2 ⟨s, hs⟩
    exact ⟨b, Subtype.ext hb⟩
  let e' : B.V ≃ₗ[k] (A.quotientToInvariants S).V := LinearEquiv.ofBijective ψ hψ
  have he : ∀ p, e'.toLinearMap ∘ₗ B.ρ p =
      (A.quotientToInvariants S).ρ (e.symm p) ∘ₗ e'.toLinearMap := by
    intro p
    obtain ⟨q, rfl⟩ := hf p
    have hq : e.symm (f q) = (q : Q ⧸ S) := (MulEquiv.symm_apply_eq e).2 rfl
    refine LinearMap.ext fun b => Subtype.ext ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, hq]
    exact Rep.hom_comm_apply φ q b
  let I := groupCohomology.mapIso e.symm e' he 2
  have hfac : groupCohomology.map f φ 2 = I.hom ≫ GroundTheory.GroupCoh.inflation A S 2 := by
    rw [groupCohomology.mapIso_hom, ← groupCohomology.map_comp]
    exact groupCohomology.map_congr (MonoidHom.ext fun q => rfl) (LinearMap.ext fun b => rfl) 2
  have hI : Function.Injective I.hom.hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  rw [hfac, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (GroundTheory.GroupCoh.inflation_two_injective (A := A) (S := S) h1).comp hI
end GroundTheory.ProfCoh
