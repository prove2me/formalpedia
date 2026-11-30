-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.linj_mid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:40:26.019109+00:00
-- url     : https://prove2.me/submissions/6ffc199a-9be1-4216-a2c0-d022cda8cb06

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_52.hex_aa.Thm_Formalism_MainNotions_LiftingTheory_linj_split
import Theorems.hex_6b.hex_e5.Thm_Formalism_MainNotions_LiftingTheory_linj_tmap
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
    {RA RW : Type} [CommRing RA] [CommRing RW] [Algebra O RA] [Algebra O RW]
    {inclR : RA →ₐ[O] RW} {φR : RW →ₐ[O] RW} {gR : G → (RW →ₐ[O] RW)} {πA : RA}
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (W : LocWach PD LL O v n) (E : EtTie W RA RW inclR φR gR πA)
    {T₀ T₁ T₂ : LocLat G Qp LL O} (ι : LatHom T₀.L T₁.L) (π : LatHom T₁.L T₂.L)
    (hses : IsSESLat (Qp := Qp) ι π) (S₀ : Set (TW RW T₀)) (S₁ : Set (TW RW T₁))
    (hS : ∀ r : ↥T₁.L.T →ₗ[O] ↥T₀.L.T, ∀ y ∈ S₁,
      TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) r y ∈ S₀)
    (hF₀ : ∀ b, b ∈ S₀ → (∀ g, W.resΓ g = 1 → TWact (gR g) T₀ g b = b) → ∃ x₀, E.jD T₀ x₀ = b)
    (hF₁ : ∀ x, E.jD T₁ x ∈ S₁) :
    ∀ x : W.DD T₁, W.map π x = 0 → ∃ x₀, W.map ι x₀ = x := by
  obtain ⟨r, s, hr, hιr, _⟩ := linj_split ι π hses
  intro x hx
  have hπ : TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) (linj_res π) (E.jD T₁ x) = 0 := by
    rw [← E.jD_map, hx, map_zero]
  have hb : TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) (linj_res ι)
      (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) r (E.jD T₁ x)) = E.jD T₁ x := by
    have hsum : linj_res ι ∘ₗ r + s ∘ₗ linj_res π = LinearMap.id := by rw [hιr, sub_add_cancel]
    have h1 : TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) (linj_res ι ∘ₗ r + s ∘ₗ linj_res π)
        (E.jD T₁ x) = E.jD T₁ x := by rw [hsum, TensorProduct.map_id, LinearMap.id_apply]
    have h2 : TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) (s ∘ₗ linj_res π) (E.jD T₁ x) =
        TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) s
          (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) (linj_res π) (E.jD T₁ x)) := by
      rw [linj_tmap, LinearMap.id_comp]
    rw [TensorProduct.map_add_right, LinearMap.add_apply, h2, hπ, map_zero, add_zero] at h1
    rw [linj_tmap, LinearMap.id_comp]
    exact h1
  have hinjT : Function.Injective
      (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) (linj_res ι)) := by
    intro a b hab
    have h' := congrArg (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) r) hab
    rw [linj_tmap, linj_tmap, hr, LinearMap.id_comp, TensorProduct.map_id] at h'
    exact h'
  obtain ⟨x₀, hx₀⟩ := hF₀ _ (hS r _ (hF₁ x)) (by
    intro g hg
    apply hinjT
    have hact : linj_res ι ∘ₗ T₀.actT g = T₁.actT g ∘ₗ linj_res ι := by
      ext y
      exact ι.equiv g (y : T₀.V)
    have h1 : TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) (linj_res ι)
        (TWact (gR g) T₀ g (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) r (E.jD T₁ x))) =
        TWact (gR g) T₁ g (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) (linj_res ι)
          (TensorProduct.map (LinearMap.id : RW →ₗ[O] RW) r (E.jD T₁ x))) := by
      unfold TWact
      rw [linj_tmap, linj_tmap _ _ (linj_res ι), hact, LinearMap.id_comp, LinearMap.comp_id]
    rw [h1, hb, ← E.jD_act, hg, W.γD_one])
  refine ⟨x₀, E.jD_inj T₁ ?_⟩
  rw [E.jD_map, hx₀, hb]
end Formalism.MainNotions.LiftingTheory
