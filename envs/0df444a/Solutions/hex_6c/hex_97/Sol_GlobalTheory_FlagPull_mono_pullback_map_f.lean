-- Prove2me | solution 1 for GlobalTheory.FlagPull.mono_pullback_map_f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T13:10:48.575473+00:00
-- url     : https://prove2.me/submissions/64d455e4-7b6e-4321-853d-f87a680464df

import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_03.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalSection
import Definitions.hex_af.hex_60.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExactAndSurjectiveAppOfExactOfEpi
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_ef.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_IsQuasicoherentOfLocallyIso
import Definitions.hex_40.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackPreservesLineBundleFlag
import Theorems.hex_37.hex_fc.Thm_GlobalTheory_FlagPull_injective_of_isBaseChange_of_retraction
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_bc.hex_f7.Thm_GlobalTheory_DualExact_exists_local_section
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_b1.hex_8a.Thm_GlobalTheory_QCoh_isBaseChange_pullbackSections
import Theorems.hex_1d.hex_ad.Thm_GlobalTheory_QCoh_mono_of_locally_app_injective
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory
open GlobalTheory GlobalTheory.FlagPull
namespace GlobalTheory.FlagPull
theorem _root_.solution {X Y : Scheme.{0}} (f : Y ⟶ X) (S : ShortComplex X.Modules)
    (hS : S.ShortExact) {s : ℕ} (h₃ : IsVB S.X₃ s) [S.X₁.IsQuasicoherent]
    [S.X₂.IsQuasicoherent] : Mono ((Scheme.Modules.pullback f).map S.f) := by
  have := hS.mono_f
  have := hS.epi_g
  have hex (W : X.Opens) (t : Γ(S.X₂, W)) (ht : S.g.app W t = 0) : ∃ u, S.f.app W u = t :=
    (QCoh.exact_app_of_exact_of_mono hS.exact W t).1 ht
  have hz (W : X.Opens) (u : Γ(S.X₁, W)) : S.g.app W (S.f.app W u) = 0 :=
    (QCoh.exact_app_of_exact_of_mono hS.exact W _).2 ⟨u, rfl⟩
  refine QCoh.mono_of_locally_app_injective _ fun W y hy => ?_
  obtain ⟨U, -, hxU, σ, -, hg⟩ :=
    DualExact.exists_local_section S.g h₃ (V := ⊤) (x := f y) trivial
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hxU U.2
  have hVU : V ≤ U := hVU
  obtain ⟨_, ⟨U', hU', rfl⟩, hyU', hle⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
    (show y ∈ W ⊓ f ⁻¹ᵁ V from ⟨hy, hyV⟩) (W ⊓ f ⁻¹ᵁ V).2
  have e : U' ≤ f ⁻¹ᵁ V := fun _ h => (hle h).2
  refine ⟨U', hyU', fun _ h => (hle h).1, ?_⟩
  let π : Γ(S.X₂, V) →ₗ[Γ(X, V)] Γ(S.X₂, V) := LinearMap.id - σ V hVU ∘ₗ QCoh.homAppLinear S.g V
  have hc (t : Γ(S.X₂, V)) : ∃ u, QCoh.homAppLinear S.f V u = π t := hex V _ (by
    change S.g.app V (t - σ V hVU (S.g.app V t)) = 0
    rw [map_sub, hg, sub_self])
  let ρ : Γ(S.X₂, V) →ₗ[Γ(X, V)] Γ(S.X₁, V) :=
    LinearMap.codRestrictOfInjective π (QCoh.homAppLinear S.f V) (QCoh.injective_app_of_mono S.f V) hc
  have hρ : ρ ∘ₗ QCoh.homAppLinear S.f V = LinearMap.id := by
    refine LinearMap.ext fun u => QCoh.injective_app_of_mono S.f V ?_
    have h := LinearMap.codRestrictOfInjective_comp_apply π (QCoh.homAppLinear S.f V)
      (QCoh.injective_app_of_mono S.f V) hc (S.f.app V u)
    change S.f.app V (ρ (S.f.app V u)) = S.f.app V u
    refine h.trans ?_
    change S.f.app V u - σ V hVU (S.g.app V (S.f.app V u)) = S.f.app V u
    rw [hz, map_zero, sub_zero]
  letI := QCoh.appLEAlgebra f e
  letI := QCoh.appLEModule f ((Scheme.Modules.pullback f).obj S.X₁) e
  haveI := QCoh.appLE_isScalarTower f ((Scheme.Modules.pullback f).obj S.X₁) e
  letI := QCoh.appLEModule f ((Scheme.Modules.pullback f).obj S.X₂) e
  haveI := QCoh.appLE_isScalarTower f ((Scheme.Modules.pullback f).obj S.X₂) e
  exact injective_of_isBaseChange_of_retraction
    (QCoh.isBaseChange_pullbackSections f S.X₁ hU' hV e)
    (QCoh.isBaseChange_pullbackSections f S.X₂ hU' hV e) (QCoh.homAppLinear S.f V)
    (QCoh.homAppLinear ((Scheme.Modules.pullback f).map S.f) U')
    (QCoh.pullback_map_app_pullbackSections f S.f e) ρ hρ
end GlobalTheory.FlagPull
