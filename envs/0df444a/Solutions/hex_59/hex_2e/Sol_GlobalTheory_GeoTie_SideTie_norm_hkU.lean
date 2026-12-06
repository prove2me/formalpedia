-- Prove2me | solution 1 for GlobalTheory.GeoTie.SideTie.norm_hkU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T23:53:33.834646+00:00
-- url     : https://prove2.me/submissions/ee4f3f85-ec3a-4f3a-977d-d0095464a4b1

import Mathlib
import Definitions.hex_e5.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_SmulMemRatForms
import Definitions.hex_7e.hex_89.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyPtsOfReading
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_11.hex_95.Thm_GlobalTheory_GeoTie_norm_wchar
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some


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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.FWT Formalism.L2.Pj
open Formalism.MainNotions.IntegralHeckeForms (HkIdx)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.GeoTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 I0 T1 : Type}
  {A3 : FamIn3 D.what₂.LL Γ Pl0 I0 (List ℕ) T1 D.R.m} {T0 : CoreJ D} [Algebra T0.Q.c.F D.what₂.LL]
  {Rl : RealDat3 D A3 T0.Q.c.F} {cG : Formalism.L2.DIV.G0 Rl.Pg D.R.r ≃* G0g D.nd} {S : NX.RatDat D.ntw} (YS : NX.NExpRealS Rl cG S)
  {κ : ∀ j : Fin D.R.m, WeightFamilies.Wt D ((j : ℕ) + 1)} {v₀ : ∀ (j : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (Rl.MW j σ).Vec}
  (fw : FWTie T0 Rl.toRealDat κ v₀)
variable (T : NTh D.R D.host D.what₂ D.LL0 D.nd D.ntw D.nexp)
open GlobalTheory.GeoTie.SideTie
variable {YS fw T} {i : D.ntw.Tw} {j : Fin D.R.m} {b : Bool} (Z : SideTie YS fw T i j b)
namespace GlobalTheory.GeoTie.SideTie
theorem _root_.solution {k P} (h : HkIdx i k P) {y z} (hy : Z.pt y = some z) (c) : ‖T.hkU i _ b k P c y‖ = 1 := by
  obtain ⟨u, hu, H⟩ := Z.hk k P h
  obtain ⟨e, he⟩ := H y z hy
  obtain ⟨z', t, w, -, -, ht, -, e'⟩ := he c
  rw [e', norm_mul, hu, one_mul]
  exact norm_wchar ht _
end GlobalTheory.GeoTie.SideTie
