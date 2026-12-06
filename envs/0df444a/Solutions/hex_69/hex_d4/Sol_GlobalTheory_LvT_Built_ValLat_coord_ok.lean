-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.coord_ok
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:36:57.716485+00:00
-- url     : https://prove2.me/submissions/eac28b7f-bb65-4307-8d3a-ffa1103a986b

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_84.hex_99.Thm_GlobalTheory_LvT_Built_ValLat_forms_iff
import Theorems.hex_52.hex_7b.Thm_GlobalTheory_LvT_Built_ValLat_gm_unit
import Theorems.hex_17.hex_4f.Thm_GlobalTheory_LvT_Built_ValLat_mov_eq
import Theorems.hex_d6.hex_8a.Thm_GlobalTheory_LvT_Built_ValLat_valB_single
import Theorems.hex_a6.hex_f1.Thm_GlobalTheory_LvT_Built_ValLat_valIn_iff
import Theorems.hex_cf.hex_48.Thm_GlobalTheory_LvT_Built_ValLat_valIs
import Theorems.hex_19.hex_3b.Thm_GlobalTheory_LvT_Built_ValLat_woff_act
import Theorems.hex_d6.hex_06.Thm_GlobalTheory_LvT_Built_ValLat_woff_pt
import Theorems.hex_de.hex_4c.Thm_GlobalTheory_TilClass_mem_ValC_iff
import Theorems.hex_b1.hex_d5.Thm_GlobalTheory_TilClass_polOf_fnOf_one
import Theorems.hex_79.hex_80.Thm_GlobalTheory_TilClass_trFr_fnOf
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
end GlobalTheory.LvT.Built.ValLat
end
end
section
noncomputable section
namespace GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
include R
end GlobalTheory.LvT.Built.ValLat
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem solution (hS : B.Sees) : (coord R hS).Ok where
  act_co w _ g := by
    obtain ⟨γ, ζ, hγ, hl, ha⟩ := R.rat g
    obtain ⟨k, hk, h⟩ := (isOfFinOrder_iff_pow_eq_one).1 ((CommGroup.mem_torsion _).1 ζ.2)
    refine ⟨((ζ.1 : (D.what₂.LL)ˣ) : D.what₂.LL), k, hk, by rw [← Units.val_pow_eq_pow_val, h, Units.val_one], fun y => ?_⟩
    obtain ⟨F, hF⟩ := exists_pol R y
    have h1 := GlobalTheory.TilClass.trFr_fnOf B.emb D.what₂.embLL (B.lam i) γ ζ.1 F
    rw [← hF, ← map_smul] at h1
    have h2 : co M (M.act g y) = _ := co_of_eq ((ha y).trans h1)
    have h3 : co M y = _ := co_of_eq hF
    show co M (M.act g y) = _ • (coord R hS).mov w (fun v => M.loc v g) (co M y)
    rw [h2, h3, mov_eq]
    simp only [hl, gm_unit R w hγ]
    rfl
  S_on w hw φ hφ :=
    (forms_iff w (fun c => (B.I.S i).Lsh c.1 ((B.I.S i).rep c)) φ hφ).trans
      (valIn_iff R w _ _ (fun c y => (valIs R hS).dual w hw c.1 _ y) φ)
  B_on w hw hs v φ hφ :=
    (forms_iff w (fun c => (B.J.A i).ker c.1 ((B.I.S i).rep c) (B.pr v)) φ hφ).trans
      (valIn_iff R w _ _ (fun c y => valB_single R hS hw hs v c.1 _ y) φ)
  off_act w _ g p y := ⟨fun h => by
    have := woff_act R w g⁻¹ (g • p) _ h
    rwa [inv_smul_smul, ← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at this,
    woff_act R w g p y⟩
  S_off w hw φ hφ :=
    (forms_iff w (fun c => (B.I.S i).Lsh c.1 ((B.I.S i).rep c)) φ hφ).trans
      (valIn_iff R w _ (fun p => (woff R w p.1 : Set M.Val)) (fun c y => woff_pt R hw c.1 _ y) φ)
