-- Prove2me | solution 1 for GlobalTheory.LvT.Built.Model.KerInh.shifts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:17:29.039759+00:00
-- url     : https://prove2.me/submissions/8be85f29-9ef2-468b-b21e-b71b6f027717

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_bd.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMulMemSpan
import Definitions.hex_4c.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvTrKEmbGLApply
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Definitions.hex_8f.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_TrueWtAddSSNonneg
import Definitions.hex_ce.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsAboveNe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.Model
open NumberField IsDedekindDomain Matrix
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open GlobalTheory.LvT.Built.Model.KerInh
namespace GlobalTheory.LvT.Built.Model.KerInh
theorem _root_.solution {X : Fields} {R : Ranks} (hc : X.Tau → HCParam R) (i : ℕ) (hi : i < R.m) (τ : X.Tau) :
    0 ≤ shiftOf (GlobalTheory.Mem.Col2.lamT hc i) τ + ⌊(hc τ).e ⟨i, hi⟩ - (R.N (i + 1) : ℚ) / 2⌋ ∧
    shiftOf (GlobalTheory.Mem.Col2.lamT hc (i+1)) τ = - ⌊(hc τ).e ⟨i, hi⟩ - (R.N i : ℚ) / 2⌋ := by
  have h1 := GlobalTheory.GO.ChSrc.trueWt_add_sS_nonneg hc hi τ ⟨R.N i - 1, by have := R.N_pos i; omega⟩
  have h2 := GlobalTheory.GO.ChSrc.trueWt_detShift_succ hc hi τ
  have a : GlobalTheory.GO.ChSrc.sS hc i τ = ⌊(hc τ).e ⟨i, hi⟩ - (R.N (i + 1) : ℚ) / 2⌋ := by
    apply Int.cast_injective (α := ℚ)
    rw [floor_sub_half, GlobalTheory.GO.ChSrc.sS, dif_pos hi]
    exact GlobalTheory.GO.ChSrc.zOf_spec R _ ((hc τ).e_int _) _
  have b : GlobalTheory.GO.ChSrc.sD hc i τ = ⌊(hc τ).e ⟨i, hi⟩ - (R.N i : ℚ) / 2⌋ := by
    apply Int.cast_injective (α := ℚ)
    rw [floor_sub_half, GlobalTheory.GO.ChSrc.sD, dif_pos hi]
    exact GlobalTheory.GO.ChSrc.zOf_spec R _ ((hc τ).e_int _) _
  rw [← a, ← b]
  refine ⟨?_, h2⟩
  unfold shiftOf DomWeight.detShift
  rw [dif_pos (R.N_pos i)]
  exact h1
end GlobalTheory.LvT.Built.Model.KerInh
