-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PreFamExt.isLatFamily_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:25:22.398386+00:00
-- url     : https://prove2.me/submissions/09a44f1b-614b-4dae-85ed-2e243eb7cac3

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_42.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBaseChangeLargerRingHoldsStatement
import Definitions.hex_98.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerLiftOfEmbedding
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_90.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ModelDescentGenericFibre
import Theorems.hex_0b.hex_4d.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_mseg_map
import Theorems.hex_72.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_Num_PreFamExt_chart_shift
import Theorems.hex_62.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_smul_mem_spanOver
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
open GlobalTheory.CompanionTheory.Ar.Num.LocFreeBC
variable {O O' Ω Ω' : Type} [CommRing O] [CommRing O'] [Field Ω] [Field Ω'] [Algebra O O'] [Algebra O Ω]
  [Algebra Ω Ω'] [Algebra O' Ω'] [Algebra O Ω'] [IsScalarTower O O' Ω'] [IsScalarTower O Ω Ω']
  {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
namespace GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
theorem _root_.solution {V V' : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup V'] [Module Ω' V']
    (y : (Σ k, J k) → Ω) (h : V → V') (hh : ∀ (a : Ω) (v : V), h (a • v) = algebraMap Ω Ω' a • h v)
    {Γ : (∀ k, J k) → AddSubgroup V} (hΓ : IsLatFamily O y Γ) :
    IsLatFamily O' (fun v => algebraMap Ω Ω' (y v))
      fun c => spanOver (chartRing O' (mseg fun v => algebraMap Ω Ω' (y v)) c) (h '' (Γ c : Set V)) := by
  refine ⟨fun s _ a ha v hv => smul_mem_spanOver _ _ ha hv, fun s t hs ht v hv => ?_⟩
  have hs0 : mseg y s ≠ 0 := fun h0 => hs (by rw [mseg_map, h0, map_zero])
  have ht0 : mseg y t ≠ 0 := fun h0 => ht (by rw [mseg_map, h0, map_zero])
  have hu : mseg (fun v => algebraMap Ω Ω' (y v)) s / mseg (fun v => algebraMap Ω Ω' (y v)) t ∈
      chartRing O' (mseg fun v => algebraMap Ω Ω' (y v)) t := Algebra.subset_adjoin ⟨s, rfl⟩
  have hue : mseg (fun v => algebraMap Ω Ω' (y v)) s / mseg (fun v => algebraMap Ω Ω' (y v)) t =
      algebraMap Ω Ω' (mseg y s / mseg y t) := by
    rw [mseg_map, mseg_map, map_div₀]
  have hv' := hv
  unfold spanOver at hv'
  induction hv' using AddSubgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, _, ⟨e, he, rfl⟩, rfl⟩ := hx
    obtain ⟨m, hm⟩ := chart_shift (O' := O') (mseg fun v => algebraMap Ω Ω' (y v)) hs ht ha
    obtain ⟨l, hl⟩ := hΓ.2 s t hs0 ht0 e he
    refine ⟨m + l, ?_⟩
    have : (mseg (fun v => algebraMap Ω Ω' (y v)) s / mseg (fun v => algebraMap Ω Ω' (y v)) t) ^ (m + l) •
        a • h e = ((mseg (fun v => algebraMap Ω Ω' (y v)) s / mseg (fun v => algebraMap Ω Ω' (y v)) t) ^ m * a) •
          h ((mseg y s / mseg y t) ^ l • e) := by
      rw [hh, map_pow, ← hue, smul_smul, smul_smul]
      congr 1
      ring
    rw [this]
    exact AddSubgroup.subset_closure ⟨_, hm, _, ⟨_, hl, rfl⟩, rfl⟩
  | zero => exact ⟨0, by simp⟩
  | add a b ha hb iha ihb =>
    obtain ⟨m, hm⟩ := iha ha
    obtain ⟨l, hl⟩ := ihb hb
    refine ⟨m + l, ?_⟩
    have : ∀ u : Ω', u ^ (m + l) • (a + b) = u ^ l • (u ^ m • a) + u ^ m • (u ^ l • b) := fun u => by
      rw [smul_add, ← mul_smul, ← mul_smul, ← pow_add, ← pow_add, add_comm l m]
    rw [this]
    exact add_mem (smul_mem_spanOver _ _ (pow_mem hu _) hm) (smul_mem_spanOver _ _ (pow_mem hu _) hl)
  | neg a ha iha =>
    obtain ⟨m, hm⟩ := iha ha
    exact ⟨m, by rw [smul_neg]; exact neg_mem hm⟩
end GlobalTheory.CompanionTheory.Ar.Num.PreFamExt
