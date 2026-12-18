-- Prove2me | solution 1 for GlobalTheory.CovHt.Link.ApxAlg.pos_of_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-17T22:40:48.847335+00:00
-- url     : https://prove2.me/submissions/d2f335b0-85ed-4e59-ada4-e30d4ae0450c

import Mathlib
import Definitions.hex_59.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApxGap
import Definitions.hex_68.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MbarSectionsCuspidal
import Definitions.hex_26.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InfSqNormEqExpGap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_45.hex_3f.Thm_GlobalTheory_Mean4O_exists_pn_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.CovHt.Link.ApxAlg
open AlgebraicGeometry
namespace GlobalTheory.CovHt.Link.ApxAlg
theorem _root_.solution {F : Type} [Field F] [NumberField F] {C : CxSt F} {Y : Var F} {σ : F →+* ℂ} {Δ : Y.Dv}
    {m : C.Met Y σ Δ} {y : Pts Y σ} {f : Y.Fn} (h : PosAt m y) (hf : Δ.GeneratesAt (under y) f) :
    0 < C.pn Y σ Δ m (C.cx Y σ f) y := by
  obtain ⟨c, hc, e⟩ := exists_pn_eq (C := C) hf
  rw [e m]
  exact mul_pos hc h
end GlobalTheory.CovHt.Link.ApxAlg
