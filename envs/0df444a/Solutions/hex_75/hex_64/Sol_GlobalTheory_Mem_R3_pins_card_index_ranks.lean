-- Prove2me | solution 1 for GlobalTheory.Mem.R3.pins_card_index_ranks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T19:46:02.156219+00:00
-- url     : https://prove2.me/submissions/0a16f391-fe3b-468f-bb70-d7cc78ab7b1c

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
import Theorems.hex_8d.hex_7e.Thm_GlobalTheory_Mem_GrpCount_card_pi
import Theorems.hex_a2.hex_25.Thm_GlobalTheory_Mem_GrpCount_index_of_lvlTie
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3
namespace GlobalTheory.Mem.R3
theorem _root_.solution : ∀ (D : D7) (G : Type) [Group G] [Fintype G] (Pl0 I0 T : Type)
    (A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m) (Ks : Type) [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
    (R : RealDat3 D A3 Ks) (F : Face3 D A3) (cG : G0 R.Pg D.R.r ≃* G0g D.nd), Pins R F cG →
    Fintype.card G = D.what₂.restRowsFiniteGroupCard ∧ Nat.card F.P0 = Nat.card F.P1 * (D.host.g 0 * D.host.g 1) ^ (D.R.k * D.R.f) ∧
      A3.A.r = D.R.r ∧ A3.A.t = D.R.t ∧ A3.A.v0 = InfinitePlace.mk D.what₂.embLL := by
  intro D G _ _ Pl0 I0 T A3 Ks _ _ _ R F cG h
  obtain ⟨gramR, c0R, c0L, hT⟩ := h.char.base.fam.tie
  refine ⟨?_, ?_, hT.ranks.2.1, hT.ranks.2.2, hT.v0⟩
  · rw [← Nat.card_eq_fintype_card, Nat.card_congr (R.eG.trans cG).toEquiv, D.nd.restN_card_levelGroup_eq, Nat.card_pi,
      Fintype.prod_sigma]
    refine Finset.prod_congr rfl fun k _ => ?_
    change ∏ _y : D.nd.PlG k, Nat.card (GL (Fin D.R.r) (ZMod (D.host.g k))) = _
    rw [Finset.prod_const, Finset.card_univ, D.nd.card_PlG k]
  · obtain ⟨Pg, pl, res, ψ, eC, hL, -⟩ := h.keep.psi
    exact GlobalTheory.Mem.GrpCount.index_of_lvlTie hL
end GlobalTheory.Mem.R3
