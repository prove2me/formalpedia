-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam.chart_pow_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T05:28:20.481384+00:00
-- url     : https://prove2.me/submissions/0281735e-9361-4399-8480-f1958988b4cb

import Mathlib
import Definitions.hex_0f.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsLatFamilyCongr
import Definitions.hex_3e.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeBoundStatement
import Definitions.hex_4b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HermitianPairingTorsionFreeStatement
import Definitions.hex_2c.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeBoundStatement
import Definitions.hex_4f.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyPrimeHodgeFinalStatement
import Definitions.hex_d7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ArithVarietyModelPrimeHeight
import Theorems.hex_eb.hex_89.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqFam_mem_stdLat_iff
import Theorems.hex_d2.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqFam_exists_uniform
import Theorems.hex_1c.hex_60.Thm_GlobalTheory_CompanionTheory_Ar_Num_FamEx_SeqFam_chart_pow
import Theorems.hex_c6.hex_b2.Thm_GlobalTheory_GenusLatCompare_exists_uniform


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open Limits MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.BT
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.FamEx GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam
theorem _root_.solution {Kx : Type} (x : Kx → Ω) (s t : Kx) (hs : x s ≠ 0) (ht : x t ≠ 0) {n : ℕ} :
    ∀ v ∈ stdLat (chartRing o x s) (Fin n), ∃ m : ℕ, (x s / x t) ^ m • v ∈ stdLat (chartRing o x t) (Fin n) := by
  intro v hv
  rw [mem_stdLat_iff] at hv
  obtain ⟨m, hm⟩ := exists_uniform (chartRing o x t) (f := x s / x t) (Algebra.subset_adjoin ⟨s, rfl⟩) v
    (fun i => chart_pow x s t hs ht _ (hv i))
  exact ⟨m, (mem_stdLat_iff _ _).2 hm⟩
end GlobalTheory.CompanionTheory.Ar.Num.FamEx.SeqFam
