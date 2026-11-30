-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPull.gr_gen_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:39:35.145712+00:00
-- url     : https://prove2.me/submissions/ebbea371-19c3-48af-b79f-898b35a5fee1

import Mathlib
import Definitions.hex_2f.hex_db.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TwTan
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_ca.hex_89.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHodgeLine
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Definitions.hex_9a.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapStalkMap
import Definitions.hex_78.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkSpecializesBijective
import Theorems.hex_73.hex_79.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_map_mem_flagStep
import Theorems.hex_8e.hex_da.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_flagStep_map_eq
import Theorems.hex_41.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_FlagPull_pull_isFrameAt
import Theorems.hex_d7.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_FlagGrGen_gr_isGenAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPull
variable {X X' : Scheme.{0}} {Ω Ω' E F : Type} [Field Ω] [Field Ω'] [AddCommGroup E] [Module Ω E] [AddCommGroup F]
  [Module Ω' F] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {ξ' : Spec (CommRingCat.of Ω') ⟶ X'} {f : X' ⟶ X} {i : Ω →+* Ω'}
  {j : E →+ F}
namespace GlobalTheory.CompanionTheory.Ar.FlagPull
theorem _root_.solution (hd : Dominates ξ' ξ f i) (hj : IsExtOver i j) {L : Lat ξ E} {r : ℕ} {b₀ : Fin r → E}
    (hb₀ : LinearIndependent Ω b₀) (hL : L.IsFlagVBOn Set.univ b₀) (p' : Cpt ξ') (hp : genPt ξ ⤳ f p'.1) (k : Fin r) :
    ∃ t : Ω, (L.gr b₀ k).IsGenAt ⟨f p'.1, hp⟩ t ∧ ((L.pull ξ' f j).gr (fun k => j (b₀ k)) k).IsGenAt p' (i t) := by
  obtain ⟨U, hU, b, hb, hfr⟩ := hL ⟨f p'.1, hp⟩ trivial
  have hfr0 := hfr _ trivial hU
  have hmem : b k ∈ flagStep Ω b₀ ((k : ℕ) + 1) := by
    rw [← hb]
    exact Submodule.subset_span ⟨k, by simp, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Ω, b k - t • b₀ k ∈ flagStep Ω b₀ k := by
    have hsub : flagStep Ω b₀ ((k : ℕ) + 1) ≤ Submodule.span Ω {b₀ k} ⊔ flagStep Ω b₀ k := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨l, hl, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hl with h | h
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨l, h, rfl⟩)
      · have : l = k := Fin.ext h
        subst this
        exact Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
    obtain ⟨y, hy, z, hz, e⟩ := Submodule.mem_sup.1 (hsub hmem)
    obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 hy
    exact ⟨t, by rw [← e]; simpa using hz⟩
  refine ⟨t, FlagGrGen.gr_isGenAt X Ω ξ E L r b₀ b _ k t hb₀ hb hfr0 ht, ?_⟩
  refine FlagGrGen.gr_isGenAt X' Ω' ξ' F _ r _ (fun k => j (b k)) p' k (i t) (hj.2 r b₀ hb₀)
    (flagStep_map_eq hj.1 hb) (pull_isFrameAt hd hj p' hp hfr0) ?_
  have := map_mem_flagStep hj.1 b₀ k ht
  rwa [map_sub, hj.1] at this
end GlobalTheory.CompanionTheory.Ar.FlagPull
