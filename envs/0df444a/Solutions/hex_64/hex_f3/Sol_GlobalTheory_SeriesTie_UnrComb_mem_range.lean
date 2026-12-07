-- Prove2me | solution 1 for GlobalTheory.SeriesTie.UnrComb.mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:22:51.302708+00:00
-- url     : https://prove2.me/submissions/7df9c32f-e908-4e09-bf8e-e0102a3d1991

import Mathlib
import Definitions.hex_98.hex_74.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemRangeRealRdIff
import Definitions.hex_b2.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyAlgHomOfIsIntegral
import Theorems.hex_1b.hex_7a.Thm_GlobalTheory_SeriesTie_mem_range_of_unramified
import Theorems.hex_d5.hex_a7.Thm_GlobalTheory_SeriesTie_mem_range_realRd_of_sum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum
  IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries
open Formalism.IndefR.Links
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T D.R.m} {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
  {Rl : RealDat3 D A3 Ks} {cG : G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S)
  (v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec)
  {ρ : Setup D.ntw} (hρ : ρ.Good) (i : D.ntw.Tw) (j : Fin D.R.m) (b : Bool)
variable {YS v₀ i j b}
namespace GlobalTheory.SeriesTie
namespace UnrComb
theorem _root_.solution {ν : ℂ} (hν : ν ≠ 0) {g : GA D (Wc D j) → ℂ} (h : UnrComb YS v₀ ρ i j b (ν • g)) :
    g ∈ Set.range (realRd YS v₀ hρ i j b ν) := by
  obtain ⟨k, L, _, _, _, _, _, ι, σ, hN, hu, he, n, a, x, h⟩ := h
  haveI := D.ntw.resO_ac i
  haveI := D.ntw.O_complete i
  exact mem_range_realRd_of_sum hρ hν _ (fun c => mem_range_of_unramified (D.ntw.l i) (D.ntw.O i) _ k L ι (D.ntw.O_l i) hu
    (ρ.e i b) σ he (a c)) x h
end UnrComb
end GlobalTheory.SeriesTie
