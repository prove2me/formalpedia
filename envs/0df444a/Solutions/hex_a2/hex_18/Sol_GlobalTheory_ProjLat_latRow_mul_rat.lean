-- Prove2me | solution 1 for GlobalTheory.ProjLat.latRow_mul_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T03:59:17.549087+00:00
-- url     : https://prove2.me/submissions/f6e47ce6-e3f1-4b1f-8139-0ff3aa805db8

import Mathlib
import Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsAuxiliaryVectorWittDec
import Definitions.hex_5e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjXPreservesEmbeddingLatticeStatement
import Definitions.hex_fb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjYPreservesEmbeddingLatticeStatement
import Definitions.hex_82.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DepthLatticeGridRowStableWittProjections
import Theorems.hex_c9.hex_28.Thm_GlobalTheory_ProjLat_latO_mul_rat
import Theorems.hex_7a.hex_04.Thm_GlobalTheory_ProjLat_hatMx_mul_rat
import Theorems.hex_94.hex_ec.Thm_GlobalTheory_ProjLat_smul_homLat_mul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_db.hex_ee.Thm_GlobalTheory_Idele_smul_mul
import Theorems.hex_07.hex_21.Thm_GlobalTheory_PlaceModel_IsBichar_neg_mul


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
open GlobalTheory GlobalTheory.ProjLat
variable {D : D7}
namespace GlobalTheory.ProjLat
theorem _root_.solution {T : Type} {L : LevCh D T} {sc : Consts} (G : GridData L sc) (i : ℕ)
    (Mx₁ Mx₂ : Matrix (Fin (G.V (.grid (i + 1) 0)).rank) (Fin (G.V (.grid (i + 1) 0)).rank) D.host.E)
    (hadj : Mx₂ᴴ * (G.V (.grid (i + 1) 0)).gram = (G.V (.grid (i + 1) 0)).gram * Mx₁)
    (h1 : ∀ v ∈ G.Λ (.grid (i + 1) 0), Mx₁ *ᵥ v ∈ G.Λ (.grid (i + 1) 0))
    (h2 : ∀ v ∈ G.Λ (.grid (i + 1) 0), Mx₂ *ᵥ v ∈ G.Λ (.grid (i + 1) 0))
    {u : WO (G.V (.grid (i + 1) 0)) (G.V (.grid i 0))} (hu : u ∈ latRow G i) :
    HMul.hMul u (rat Mx₁ : Mx D _ _) ∈ latRow G i := by
  obtain ⟨hu1, hu2⟩ := hu
  have hadj' : Mx₂ᴴ * (G.pS (.chi i 0)).gram = (G.pS (.chi i 0)).gram * Mx₁ := by
    show Mx₂ᴴ * (-(G.V (.grid (i + 1) 0)).gram) = (-(G.V (.grid (i + 1) 0)).gram) * Mx₁
    rw [Matrix.mul_neg, Matrix.neg_mul, hadj]
  have hu1' : u ∈ latO (G.pS (.chi i 0)) (G.pT (.chi i 0)) (G.latS (.chi i 0) : Set _) (G.latT (.chi i 0) : Set _) (fun _ => True) := hu1
  have L1 := @latO_mul_rat D (G.pS (.chi i 0)) (G.pT (.chi i 0)) (G.latS (.chi i 0) : Set _) (G.latT (.chi i 0) : Set _) (fun _ => True) Mx₁ Mx₂ hadj' h2
  have t1 := L1 hu1'
  have t2 : ∀ e : AE D, IsIdemSum e G.pl.W0 → e • HMul.hMul u (rat Mx₁ : Mx D _ _) ∈ hatMx (G.modul • homLat (G.latS (.chi i 0)) (G.latT (.chi i 0))) := by
    intro e he
    rw [← Matrix.smul_mul]
    exact hatMx_mul_rat _ _ (fun x hx => smul_homLat_mul _ _ _ _ h1 hx) (hu2 e he)
  exact ⟨t1, t2⟩
end GlobalTheory.ProjLat
