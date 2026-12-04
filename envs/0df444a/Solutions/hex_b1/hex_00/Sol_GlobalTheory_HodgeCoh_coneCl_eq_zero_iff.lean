-- Prove2me | solution 1 for GlobalTheory.HodgeCoh.coneCl_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:37:07.467297+00:00
-- url     : https://prove2.me/submissions/55b9486d-30a5-4e58-bd46-7d221353882d

import Mathlib
import Definitions.hex_0e.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PullTotMemBTot
import Definitions.hex_80.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ConeClZeroBijective
import Theorems.hex_77.hex_ab.Thm_GlobalTheory_HodgeCoh_dTot_top
import Theorems.hex_3d.hex_34.Thm_GlobalTheory_HodgeCoh_coneCl_dOm
import Theorems.hex_45.hex_12.Thm_GlobalTheory_HodgeCoh_backOm_coneTerm
import Theorems.hex_8f.hex_06.Thm_GlobalTheory_CechDR_SemiHom_mOm_dOm
import Theorems.hex_12.hex_ec.Thm_GlobalTheory_HodgeCoh_HypF_mk_eq_zero
import Theorems.hex_8e.hex_73.Thm_GlobalTheory_HodgeCoh_Hyp_mk_eq_zero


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
open CategoryTheory KaehlerDifferential
open GlobalTheory GlobalTheory.HodgeCoh
open GlobalTheory.CatCoh GlobalTheory.CechDR
universe v u
variable {R B : Type} [CommRing R] [CommRing B] [Algebra R B]
  {C : Type u} [Category.{v} C] {F : C ⥤ CommAlgCat.{0} R}
  (e : ∀ T : C, B →ₐ[R] F.obj T) (he : ∀ ⦃T T' : C⦄ (φ : T ⟶ T') (b : B), mp F φ (e T b) = e T' b)
variable {T₀ : C} (hb : Function.Bijective (e T₀))
include hb
namespace GlobalTheory.HodgeCoh
theorem _root_.solution {n : ℕ} (ω : LinearMap.ker (dOm R B (n + 1))) :
    coneCl e he (n + 1) ω = 0 ↔ ∃ η, dOm R B n η = ω.1 := by
  refine ⟨fun h ↦ ?_, fun ⟨η, hη⟩ ↦ ?_⟩
  · obtain ⟨c, hc⟩ := Hyp.mk_eq_zero.1 h
    have h1 := congrFun hc ⟨(0, n + 1), zero_add _⟩
    rw [dTot_top] at h1
    have h2 := congrFun (h1.trans (ofTop_same (coneTerm e (n + 1) ω.1) _)) (ComposableArrows.mk₀ T₀)
    refine ⟨backOm e hb n (c ⟨(0, n), zero_add n⟩ (ComposableArrows.mk₀ T₀)), ?_⟩
    rw [← backOm_coneTerm e hb ω.1, ← h2]
    exact (SemiHom.mOm_dOm _ _).symm
  · rw [show ω = ⟨dOm R B n η, dOm_dOm η⟩ from Subtype.ext hη.symm, coneCl_dOm]
end GlobalTheory.HodgeCoh
