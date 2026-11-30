-- Prove2me | solution 1 for Formalism.L2.SG.GoodFamilyMass.lset_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:10:18.318851+00:00
-- url     : https://prove2.me/submissions/56e351a5-96dd-48b4-8db5-c10bcec1d2ea

import Mathlib
import Definitions.hex_ea.hex_29.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GoodFamilyMassFormula
import Definitions.hex_fe.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUnitaryAndFixesFramesOfMemComplementUnitary
import Theorems.hex_4f.hex_c2.Thm_Formalism_L2_SG_GoodFamilyMass_mkW_eq_iff
import Theorems.hex_bf.hex_5c.Thm_Formalism_L2_SG_GoodFamilyMass_N_perp
import Theorems.hex_9d.hex_5e.Thm_Formalism_L2_SG_GoodFamilyMass_fixX_perp
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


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
theorem _root_.solution (Fr : FrameD H r) {g s : V ≃ₗ[E] V} (hgu : IsUnitary H g) (hgX : ∀ x ∈ H.X Fr.f, g x = x)
    (hs : s ∈ Fr.N) {Λ Λ' : Submodule M.L.O V} (he : Λ' = img g (img s Λ)) (x y : ↥(H.perp (H.X Fr.f)))
    (hxy : (y : V) = g x) :
    H.mkW Fr.f x ∈ H.Lset Λ Fr.f ↔ H.mkW Fr.f y ∈ H.Lset Λ' Fr.f := by
  have hsN : ∀ w, w ∈ H.Lset Λ Fr.f ↔ w ∈ H.Lset (img s Λ) Fr.f := by
    intro w
    constructor
    · rintro ⟨x, hxΛ, rfl⟩
      obtain ⟨h1, h2⟩ := N_perp Fr hs x.2
      refine ⟨⟨s x, h1⟩, ⟨x, hxΛ, rfl⟩, ?_⟩
      rw [mkW_eq_iff]
      exact h2
    · rintro ⟨y, ⟨x, hxΛ, hxy⟩, rfl⟩
      have hsi : s⁻¹ ∈ Fr.N := Fr.N.inv_mem hs
      obtain ⟨h1, h2⟩ := N_perp Fr hsi y.2
      have hx : (s⁻¹ : V ≃ₗ[E] V) y = x := by
        rw [LinearEquiv.coe_inv, ← hxy]
        exact s.symm_apply_apply x
      refine ⟨⟨x, hx ▸ h1⟩, hxΛ, ?_⟩
      rw [mkW_eq_iff]
      show x - (y : V) ∈ H.X Fr.f
      rw [← hx]
      exact h2
  rw [he, hsN]
  have hgi_u : IsUnitary H g⁻¹ := fun u v => by
    rw [LinearEquiv.coe_inv, ← hgu (g.symm u) (g.symm v), LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  have hgi_X : ∀ z ∈ H.X Fr.f, g⁻¹ z = z := fun z hz => by
    rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq]
    exact (hgX z hz).symm
  constructor
  · rintro ⟨x', hx'Θ, hx'eq⟩
    rw [mkW_eq_iff] at hx'eq
    refine ⟨⟨g x', fixX_perp Fr.f hgu hgX x'.2⟩, ⟨x', hx'Θ, rfl⟩, ?_⟩
    rw [mkW_eq_iff]
    show g x' - (y : V) ∈ H.X Fr.f
    rw [hxy, ← map_sub, hgX _ hx'eq]
    exact hx'eq
  · rintro ⟨y', ⟨x'', hx''Θ, hx''y⟩, hy'eq⟩
    rw [mkW_eq_iff] at hy'eq
    have hgx : g x'' = y' := hx''y
    have hx''perp : x'' ∈ H.perp (H.X Fr.f) := by
      have h1 := fixX_perp Fr.f hgi_u hgi_X y'.2
      have h4 : (g⁻¹ : V ≃ₗ[E] V) y' = x'' := by
        rw [LinearEquiv.coe_inv, ← hgx]
        exact g.symm_apply_apply x''
      rwa [h4] at h1
    refine ⟨⟨x'', hx''perp⟩, hx''Θ, ?_⟩
    rw [mkW_eq_iff]
    show x'' - (x : V) ∈ H.X Fr.f
    have h2 : g (x'' - x) ∈ H.X Fr.f := by
      rw [map_sub, hgx, ← hxy]
      exact hy'eq
    have h3 : g⁻¹ (g (x'' - x)) = x'' - x := by
      rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_apply]
    rw [← h3, hgi_X _ h2]
    exact h2
end Formalism.L2.SG.GoodFamilyMass
