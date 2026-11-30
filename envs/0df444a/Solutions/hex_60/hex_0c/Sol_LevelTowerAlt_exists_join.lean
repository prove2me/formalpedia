-- Prove2me | solution 1 for LevelTowerAlt.exists_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:37:23.705101+00:00
-- url     : https://prove2.me/submissions/3a023724-36cf-44f2-bf0a-1edb9e81e351

import Mathlib
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_e5.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecializesOfUnits
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_d5.hex_53.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsJoinBlocksStatement
import Definitions.hex_8d.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCptInteriorGenericStatement
import Definitions.hex_ac.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeDominantCompatStatement
import Definitions.hex_42.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackMapStatement
import Definitions.hex_74.hex_92.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_ExistsJoin
import Theorems.hex_8d.hex_d8.Thm_GlobalTheory_CompanionTheory_Ar_RegAtDom_regAt_dominates
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_65.hex_14.Thm_GlobalTheory_T_coords_join_blocks
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open LevelTowerAlt
namespace LevelTowerAlt
theorem _root_.solution {X X' : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω'] {ξ : Sp Ω ⟶ X} {ξ' : Sp Ω' ⟶ X'}
    {K K' : Type} [Fintype K] [Fintype K'] {J : K → Type} {J' : K' → Type}
    [∀ k, Fintype (J k)] [∀ k, Fintype (J' k)] {y : (Σ k, J k) → Ω} {y' : (Σ k, J' k) → Ω'}
    (hT : CoordTie ℤ ξ fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩)
    (hT' : CoordTie ℤ ξ' fun c' : (k : K') → J' k => ∏ k, y' ⟨k, c' k⟩) (g : X' ⟶ X) (i : Ω →+* Ω')
    (hd : GlobalTheory.CompanionTheory.Ar.Dominates ξ' ξ g i) :
    ∃ (K₃ : Type) (_ : Fintype K₃) (J₃ : K₃ → Type) (_ : ∀ k, Fintype (J₃ k)) (y₃ : (Σ k, J₃ k) → Ω') (bk : K → K₃)
      (bx : ∀ k, J k ≃ J₃ (bk k)), Nonempty K₃ ∧ Function.Injective bk ∧ (∀ k x, y₃ ⟨bk k, bx k x⟩ = i (y ⟨k, x⟩)) ∧
      CoordTie ℤ ξ' fun c' : (k : K₃) → J₃ k => ∏ k, y₃ ⟨k, c' k⟩ := by
  let J₁ : K ⊕ Unit → Type := Sum.elim J fun _ => Unit
  letI : ∀ k, Fintype (J₁ k) := fun k => match k with
    | .inl k => (inferInstance : Fintype (J k))
    | .inr _ => (inferInstance : Fintype Unit)
  let s : (Σ k, J₁ k) → Ω' := fun q => match q with
    | ⟨.inl k, a⟩ => i (y ⟨k, a⟩)
    | ⟨.inr _, _⟩ => 1
  have h1 := GlobalTheory.T.coords_join_blocks X' Ω' ξ' K' J' y' (K ⊕ Unit) J₁ s hT' (by
    rintro (k | k) p
    · obtain ⟨hsp, hreg, -⟩ := GlobalTheory.CompanionTheory.Ar.RegAtDom.regAt_dominates X Ω ξ X' Ω' ξ' g i hd p
      obtain ⟨c, hc⟩ := hT.cover ⟨g p.1, hsp⟩
      refine ⟨c k, (map_ne_zero i).2 (TiePrimes.ne_of_seg hc.1 k), fun a => ?_⟩
      have := hreg _ (TiePrimes.ratio_mem hc ⟨k, a⟩)
      rw [map_div₀] at this
      exact this
    · refine ⟨(), one_ne_zero, fun a => ?_⟩
      show (1 : Ω') / 1 ∈ _
      rw [div_one]; exact one_mem _)
  let J₃ : K' ⊕ (K ⊕ Unit) → Type := Sum.elim J' J₁
  let y₃ : (Σ k, J₃ k) → Ω' := fun q => match q with
    | ⟨.inl k, a⟩ => y' ⟨k, a⟩
    | ⟨.inr k, a⟩ => s ⟨k, a⟩
  refine ⟨K' ⊕ (K ⊕ Unit), inferInstance, J₃, fun k => match k with
    | .inl k => (inferInstance : Fintype (J' k))
    | .inr k => (inferInstance : Fintype (J₁ k)), y₃, fun k => .inr (.inl k), fun k => Equiv.refl _,
    ⟨.inr (.inr ())⟩, fun a b h => by simpa using h, fun _ _ => rfl, ?_⟩
  have e : (fun c' : (k : K' ⊕ (K ⊕ Unit)) → J₃ k => ∏ k, y₃ ⟨k, c' k⟩) =
      fun c' : (k : K' ⊕ (K ⊕ Unit)) → Sum.elim J' J₁ k =>
        (∏ k, y' ⟨k, c' (Sum.inl k)⟩) * ∏ k, s ⟨k, c' (Sum.inr k)⟩ :=
    funext fun c' => Fintype.prod_sum_type _
  rw [e]; exact h1
end LevelTowerAlt
