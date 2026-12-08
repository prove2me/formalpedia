-- Prove2me | solution 1 for GlobalTheory.XCharBF.HatCoord.coord_mem_AAbar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T06:40:52.76206+00:00
-- url     : https://prove2.me/submissions/e4f2e655-2732-4374-aa64-e68ea056efcc

import Mathlib
import Definitions.hex_d5.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TmulMemComplId
import Definitions.hex_38.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BesselVertexLatticeSplitsAlongWitt
import Definitions.hex_54.hex_44.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CompletedDiagonalCoordinateMemCompletionConjAA
import Theorems.hex_e4.hex_c9.Thm_GlobalTheory_XCharBF_HatCoord_coord_mem_stAbar
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d5.hex_c0.Thm_GlobalTheory_ChiGrid_Places_modul_ne_bot
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul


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
open GlobalTheory.XCharBF
noncomputable section
open GlobalTheory GlobalTheory.XCharBF GlobalTheory.XCharBF.HatCoord
open GlobalTheory.MonoBes
open scoped Pointwise
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} {F : Frames G}
namespace GlobalTheory.XCharBF.HatCoord
theorem _root_.solution (hF : Std F) (ρ : ℕ) (h : 2 * ρ + 2 ≤ D.R.m)
    {x : Matrix (Fin (G.V (.grid (2 * ρ + 1) 0)).rank) (Fin (G.V (.grid (2 * ρ + 2) 0)).rank) D.host.E}
    (hx : x ∈ G.modul • homLat (G.Λ (.grid (2 * ρ + 2) 0)) (G.Λ (.grid (2 * ρ + 1) 0))) (p : Fin ρ) :
    ((F.dJ ρ h).qY * x * (F.dB ρ h).e') p p ∈ D.host.AAbar := by
  have hid : ((G.modul : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) * G.pl.stAbar sc =
      D.host.AAbar := by
    unfold Places.stAbar
    rw [mul_comm, mul_assoc, inv_mul_cancel₀ ((FractionalIdeal.coeIdeal_ne_zero).2 (G.pl.modul_ne_bot sc)), mul_one]
  refine Submodule.smul_induction_on hx (fun r hr y hy => ?_) (fun y z hy hz => ?_)
  · have ht := coord_mem_stAbar hF ρ h hy p
    have hr' : algebraMap (𝓞 D.host.E) D.host.E r ∈
        ((G.modul : Ideal (𝓞 D.host.E)) : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) :=
      (FractionalIdeal.mem_coeIdeal _).2 ⟨r, hr, rfl⟩
    have hm := FractionalIdeal.mul_mem_mul hr' ht
    rw [hid] at hm
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, Algebra.smul_def]
    exact hm
  · rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]
    exact Submodule.add_mem (↑D.host.AAbar : Submodule (𝓞 D.host.E) D.host.E) hy hz
end GlobalTheory.XCharBF.HatCoord
