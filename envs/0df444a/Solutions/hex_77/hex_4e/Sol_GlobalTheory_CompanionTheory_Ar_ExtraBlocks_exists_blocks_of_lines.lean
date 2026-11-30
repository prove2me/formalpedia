-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ExtraBlocks.exists_blocks_of_lines
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:50:51.051584+00:00
-- url     : https://prove2.me/submissions/e93323b0-8113-442b-ba11-6fef26c910bb

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_54.hex_eb.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsGenOfIsVBOne
import Definitions.hex_b2.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOneOfChartGenerators
import Definitions.hex_cd.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoherentLatticeChartSpanStatement
import Definitions.hex_73.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_JoinCoordsCoordTieStatement
import Definitions.hex_14.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreRefineLineBundles
import Theorems.hex_44.hex_87.Thm_GlobalTheory_CompanionTheory_Ar_ExtraBlocks_inChart_pair
import Theorems.hex_89.hex_cb.Thm_GlobalTheory_CompanionTheory_Ar_ExtraBlocks_inChart_pi
import Theorems.hex_06.hex_a7.Thm_GlobalTheory_CompanionTheory_Ar_ExtraBlocks_coordTie_equiv
import Theorems.hex_97.hex_42.Thm_GlobalTheory_CompanionTheory_Ar_ExtraBlocks_isCohOn_of_isVBOn
import Theorems.hex_4e.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_ExtraBlocks_exists_inChart_of_twist
import Theorems.hex_da.hex_e7.Thm_GlobalTheory_CompanionTheory_Ar_ExtraBlocks_stalk_eq_of_twist
import Theorems.hex_e9.hex_4a.Thm_GlobalTheory_CompanionTheory_Ar_ExtraBlocks_segre_blockCo
import Theorems.hex_6c.hex_29.Thm_GlobalTheory_CompanionTheory_Ar_ExtraBlocks_deg_blockCo
import Theorems.hex_a6.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Lat_block_coord_ne_zero
import Theorems.hex_34.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_Lat_block_ratio_mem
import Theorems.hex_c4.hex_72.Thm_GlobalTheory_T_coherent_lattice_chart_span
import Theorems.hex_05.hex_cf.Thm_GlobalTheory_T_join_coords_coordTie


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExtraBlocks
namespace GlobalTheory.CompanionTheory.Ar.ExtraBlocks
theorem _root_.solution : ∀ (o : Type) [CommRing o] (Ω : Type) [Field Ω] [Algebra o Ω] (κ : Type) [Finite κ] (x : κ → Ω) (M : PModel o x) (K : Type) [Fintype K] (J : K → Type) [∀ k, Fintype (J k)] (y : (Σ k, J k) → Ω) (A : Type) [Finite A] (Λ : A → Lat M.ξ Ω), (∀ p : Cpt M.ξ, ∃ c₀, InChart M.ξ (fun c' : (k : K) → J k => ∏ k, y ⟨k, c' k⟩) c₀ p) → (∀ a, (Λ a).IsVB 1 ⊤) → ∃ (K' : Type) (_ : Fintype K') (J' : K' → Type) (_ : ∀ k, Fintype (J' k)) (y' : (Σ k, J' k) → Ω) (bk : K → K') (bx : ∀ k, J k ≃ J' (bk k)) (deg : A → K' → ℤ), Function.Injective bk ∧ (∀ k a, y' ⟨bk k, bx k a⟩ = y ⟨k, a⟩) ∧ CoordTie o M.ξ (fun c' : (k : K') → J' k => ∏ k, y' ⟨k, c' k⟩) ∧ ∀ a, (Λ a).IsDegOn Set.univ y' (deg a) 1 := by
  intro o _ Ω _ _ κ _ x M K _ J _ y A _ Λ hy hv
  classical
  haveI := Fintype.ofFinite κ
  haveI := Fintype.ofFinite A
  have hs : ∀ a, ∃ (d n : ℕ) (z : Fin n → Ω), ∀ c (p : Cpt M.ξ), InChart M.ξ x c p →
      Λ a p = Submodule.span (regAt M.ξ p) (Set.range fun k => (x c ^ d)⁻¹ • z k) :=
    fun a => GlobalTheory.T.coherent_lattice_chart_span o Ω κ x M Ω (Λ a) (isCohOn_of_isVBOn (hv a))
  choose d n z H using hs
  let w : ((k : K) → J k) × ((a : A) → Fin (n a)) → Ω := fun q =>
    (∏ k, y ⟨k, q.1 k⟩) * ∏ a, z a (q.2 a)
  have hw : ∀ p : Cpt M.ξ, ∃ l, InChart M.ξ w l p := by
    intro p
    obtain ⟨c₀, h₀⟩ := hy p
    choose l hl using fun a => exists_inChart_of_twist M.tie.cover (H a) (hv a) p
    exact ⟨(c₀, l), inChart_pair h₀ (inChart_pi hl)⟩
  have ht := coordTie_equiv (blockEquiv J κ n) (GlobalTheory.T.join_coords_coordTie o Ω κ x M _ w hw)
  refine ⟨K ⊕ Option A, inferInstance, BJ J κ n, fintypeBJ J κ n, blockCo J κ n y x z, Sum.inl,
    fun k => Equiv.refl _, fun a => blockDeg d a, Sum.inl_injective, fun _ _ => rfl, ?_,
    fun a => ⟨one_ne_zero, fun p _ c hc => ?_⟩⟩
  · have e : (fun c' : (k : K ⊕ Option A) → BJ J κ n k => ∏ k, blockCo J κ n y x z ⟨k, c' k⟩) =
        fun c => joinCo (RingHom.id Ω) x w (blockEquiv J κ n c) :=
      funext fun c => segre_blockCo y x z c
    rw [e]
    exact ht
  · have hx : InChart M.ξ x (c (.inr none)) p :=
      ⟨Lat.block_coord_ne_zero hc (.inr none), fun i => Lat.block_ratio_mem hc (.inr none) i⟩
    have hz : InChart M.ξ (z a) (c (.inr (some a))) p :=
      ⟨Lat.block_coord_ne_zero hc (.inr (some a)), fun i => Lat.block_ratio_mem hc (.inr (some a)) i⟩
    rw [stalk_eq_of_twist (H a) hx hz, deg_blockCo, smul_eq_mul, _root_.mul_one]
end GlobalTheory.CompanionTheory.Ar.ExtraBlocks
