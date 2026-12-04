-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KFin.Flag.exists_primitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T13:15:23.699393+00:00
-- url     : https://prove2.me/submissions/364edace-3fb3-45ee-9852-d3df8039db6e

import Mathlib
import Definitions.hex_b0.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsHermRingRat
import Definitions.hex_06.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagTransitiveOfBase
import Theorems.hex_a0.hex_06.Thm_GlobalTheory_CompanionTheory_KFin_Flag_exists_denom
import Theorems.hex_e2.hex_3d.Thm_Formalism_HN_PlaceLattice_exists_denom
import Theorems.hex_dc.hex_cc.Thm_GlobalTheory_AdLat_OpenLat_exists_denom
import Theorems.hex_2f.hex_78.Thm_GlobalTheory_Orb_IsQuotMeasure_smul_right
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KFin GlobalTheory.CompanionTheory.KFin.Flag
open GlobalTheory.CompanionTheory.KFin
variable {R : Type} [CommRing R] {c : R →+* R} {𝔬 : Subring R} {V : Type} [AddCommGroup V] [Module R V]
  {h : V → V → R}
namespace GlobalTheory.CompanionTheory.KFin.Flag
theorem _root_.solution (hR : IsHermRing c 𝔬) (H : IsHerm c h) {L : Submodule 𝔬 V}
    (hL : IsLat 𝔬 L) {x₁ y₁ : V} (hxy : h x₁ y₁ = 1) :
    ∃ u : R, IsUnit u ∧ u • x₁ ∈ L ∧ ∀ a : R, a • (u • x₁) ∈ L → a ∈ 𝔬 := by
  have hyx : h y₁ x₁ = 1 := by rw [H.symm x₁ y₁, hxy, map_one]
  let I : Submodule 𝔬 R := L.comap ((LinearMap.toSpanSingleton R V x₁).restrictScalars 𝔬)
  have memI : ∀ a, a ∈ I ↔ a • x₁ ∈ L := fun a => Iff.rfl
  let J : Submodule 𝔬 R := L.map ((linForm H y₁).restrictScalars 𝔬)
  have hJ : J.FG := hL.1.map _
  have hIJ : I ≤ J := fun a ha => ⟨a • x₁, ha, by
    change h y₁ (a • x₁) = a
    rw [H.smul_right, hyx, mul_one]⟩
  have := hR.noeth
  have hN : IsNoetherian 𝔬 J := isNoetherian_of_fg_of_noetherian J hJ
  have hI : I.FG := (isNoetherian_submodule.1 hN) I hIJ
  obtain ⟨s, -, hs, hsL⟩ := exists_denom hR hL.2 x₁
  obtain ⟨u, hu, e⟩ := hR.principal I hI ⟨s, (memI s).2 hsL, hs⟩
  have huI : u ∈ I := e ▸ Submodule.mem_span_singleton_self u
  refine ⟨u, hu, huI, fun a ha => ?_⟩
  rw [smul_smul] at ha
  have : a * u ∈ I := ha
  rw [e, Submodule.mem_span_singleton] at this
  obtain ⟨b, hb⟩ := this
  have hb' : (b : R) * u = a * u := hb
  have := hu.mul_right_cancel hb'
  exact this ▸ b.2
end GlobalTheory.CompanionTheory.KFin.Flag
