-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.exists_match
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:16:17.975845+00:00
-- url     : https://prove2.me/submissions/3039aaf1-ba57-4183-823e-e598cb5f2937

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_89.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_Semi_Transport_cg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Ex GlobalTheory.IndefiniteRowSideFullHecke.ThetaTowerRecognition
open scoped BigOperators
noncomputable section
open GlobalTheory GlobalTheory.SeriesCompare
variable {C : Type} [NormedField C] {N N' : NumD C} {n : ℕ}
namespace GlobalTheory.SeriesCompare
theorem _root_.solution (hio : Function.Injective N.io) (hio' : Function.Injective N'.io) (hn : n ≠ 0)
    (hd : ∀ (j : ℕ) (g : N.Gt), ∃ g' : N.Gt, g' ^ n ^ j = g)
    (hc : ∀ j (p p' : N'.QT ((n ^ j) ^ 2)), N'.QEq p p' → N'.tx (n ^ j) p' = N'.tx (n ^ j) p)
    (w : TowerIso N N' n) {c₀ : C} (h0 : c₀ ≠ 0) (hw : w.Proportional c₀) :
    ∃ mt : Match N N' n, mt.c₀ = c₀ ∧ SameMatch mt w := by
  have key : ∀ j (p : N.QT ((n ^ j) ^ 2)) (p' : N'.QT ((n ^ j) ^ 2)),
      Gr w (cg N p.1.2) (cg N' p'.1.2) ↔ N'.QEq (w.io j p) p' := fun j p p' => by
    have G : Gr w (cg N p.1.2) (cg N' (w.io j p).1.2) := ⟨j, p, rfl, rfl⟩
    rw [qEq_iff_cg hio']
    exact ⟨fun h => (G.eq_iff hio hio' h).1 rfl, fun h => h ▸ G⟩
  refine ⟨{
    r := fun k p p' => k ≠ 0 ∧ Gr w (cg N p.1.2) (cg N' p'.1.2)
    tot := fun j p => ?_
    cotot := fun j p' => ?_
    mul := fun k p q p' q' h h' => ⟨h.1, by
      have := h.2.mul h'.2
      rwa [← map_mul, ← map_mul] at this⟩
    eqv := fun k p q p' q' h e => ?_
    inj := fun k p q p' h h' => (qEq_iff_cg hio).2 ((h.2.eq_iff hio hio' h'.2).2 rfl)
    incl := fun k k' p p' q q' hk _ b _ d => by rw [b, d, mul_ne_zero_iff, and_iff_left hk]
    wp := fun k p q p' q' h h' => Gr.wp hio hio' hd h.2 h'.2
    c₀ := c₀
    c₀_ne := h0
    tx := fun j p p' h => ?_ }, rfl,
    fun j p p' => (and_iff_right (pow_ne_zero _ (pow_ne_zero _ hn))).trans (key j p p')⟩
  · have G : Gr w (cg N p.1.2) _ := ⟨j, up (sq (n ^ j)) p, rfl, rfl⟩
    obtain ⟨p', hp'⟩ := exists_rep ((G.pow_eq_one_iff hio hio' _).1 (cg_pow p))
    exact ⟨p', pow_ne_zero _ hn, hp' ▸ G⟩
  · obtain ⟨a, ha⟩ := w.onto j (up (sq (n ^ j)) p')
    have G : Gr w (cg N a.1.2) (cg N' p'.1.2) := ⟨j, a, rfl, cg_of_qEq ha⟩
    obtain ⟨p, hp⟩ := exists_rep ((G.pow_eq_one_iff hio hio' _).2 (cg_pow p'))
    exact ⟨p, pow_ne_zero _ hn, hp ▸ G⟩
  · rw [qEq_iff_cg hio', ← cg_of_qEq e]
    exact ⟨fun h' => (h.2.eq_iff hio hio' h'.2).1 rfl, fun h' => ⟨h.1, h' ▸ h.2⟩⟩
  · obtain ⟨v, h₁, h₂⟩ := hw j p
    rw [hc j _ _ ((key j p p').1 h.2), NumD.tx, NumD.tx, h₁.tsum_eq, h₂.tsum_eq]
end GlobalTheory.SeriesCompare
