-- Prove2me | solution 2 for GlobalTheory.SeriesTie.CellTie.injective_rdK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T17:46:58.336592+00:00
-- url     : https://prove2.me/submissions/ae5b4294-45cd-4802-b383-2c8144ee20aa

import Mathlib
import Definitions.hex_2c.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_FiniteDimensionalSpan
import Definitions.hex_c1.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsUnivCharWithUnivChar
import Definitions.hex_cc.hex_7b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmQAdmissibleConjugatePairPlaces
import Theorems.hex_0c.hex_7a.Thm_GlobalTheory_SeriesTie_CellTie_nonempty_dat
import Theorems.hex_5d.hex_2d.Thm_GlobalTheory_SeriesTie_Setup_gens_one
import Theorems.hex_e6.hex_a0.Thm_GlobalTheory_SeriesTie_rdK_tmul
import Theorems.hex_9b.hex_44.Thm_GlobalTheory_SeriesTie_twOK_one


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
open Formalism.IndefR.Links (PolF Vc Wc)
open Neutral.B1 (Ideles)
open GlobalTheory.HeckeGal (Gab toAb IsGlobalArtin)
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ HkIdx)
open Formalism.MainNotions.NAdm (TWSet AdmQ)
open GlobalTheory.UnivChar (IsUnivChar withUnivChar)
open Formalism.L2.Host (embLL0)
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 800000
open GlobalTheory GlobalTheory.SeriesTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N}
variable {ρ : Setup X} {Y : NExp D.R D.host D.what₂ D.LL0 N X} {i : X.Tw} {j : Fin D.R.m} {b : Bool} (rd : Rd ρ Y i j b)
variable {rd}
namespace GlobalTheory.SeriesTie
namespace CellTie
theorem _root_.solution {hρ : ρ.Good} (T : CellTie hρ Y rd) (k : ℕ) : Function.Injective (rdK rd hρ k) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx => ?_
  obtain ⟨d⟩ := T.nonempty_dat
  have h := (T.thPsi_iff k ∅ 1 (twOK_one i k) d ((1 : X.Ok i k) ⊗ₜ[X.O i] Y.th i _ b d + x)).2 (by
    rw [map_add, hx, add_zero, rdK_tmul, map_one, one_smul, T.th_eq, Setup.gens_one]
    rfl)
  rw [Y.thPsi_one] at h
  exact add_eq_left.1 h
end CellTie
end GlobalTheory.SeriesTie
