-- Prove2me | solution 1 for GlobalTheory.AscFin.ProjTgt.rat_mul_mem_depLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:57:53.907301+00:00
-- url     : https://prove2.me/submissions/64193d40-d083-4fb5-801d-6bbb5cf6df88

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_2b.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittTargetProjections
import Theorems.hex_d9.hex_41.Thm_GlobalTheory_AscFin_ProjTgt_rat_mul_mem_latO
import Theorems.hex_a5.hex_3b.Thm_GlobalTheory_AscFin_ProjTgt_rat_mul_mem_hatMx
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow GlobalTheory.Unf GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.SepRows GlobalTheory.Asc
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.FinPl (Lat idAt idOff intAt grpAt grpOff MxAt latV latA InK MonoAt OrthAt PrimAt ColsAt)
open scoped nonZeroDivisors ContDiff
open GlobalTheory.AscFin
noncomputable section
open GlobalTheory GlobalTheory.AscFin GlobalTheory.AscFin.ProjTgt
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.AscFin.ProjTgt
theorem _root_.solution (p : Pair T) (M : Matrix (Fin (G.pT p).rank) (Fin (G.pT p).rank) D.host.E)
    (hM : ∀ t ∈ G.latT p, M *ᵥ t ∈ G.latT p) {u : WO (G.pS p) (G.pT p)} (hu : u ∈ depLat G p) :
    HMul.hMul (α := Mx D (G.pT p).rank (G.pT p).rank) (β := WO (G.pS p) (G.pT p)) (rat M) u ∈ depLat G p := by
  refine ⟨rat_mul_mem_latO M hM hu.1, fun e he => ?_⟩
  have e1 : e • HMul.hMul (α := Mx D (G.pT p).rank (G.pT p).rank) (β := WO (G.pS p) (G.pT p)) (rat M) u =
      HMul.hMul (α := Mx D (G.pT p).rank (G.pT p).rank) (β := WO (G.pS p) (G.pT p)) (rat M) (e • u) :=
    (Matrix.mul_smul _ e u).symm
  rw [e1]
  exact rat_mul_mem_hatMx _ M hM (hu.2 e he)
end GlobalTheory.AscFin.ProjTgt
