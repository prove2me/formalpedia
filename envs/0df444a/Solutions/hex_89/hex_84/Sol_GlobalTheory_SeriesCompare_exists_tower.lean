-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.exists_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T04:12:12.993135+00:00
-- url     : https://prove2.me/submissions/464f0c81-e5ad-4224-84fb-a2f995932a63

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Theorems.hex_25.hex_df.Thm_GlobalTheory_SeriesCompare_r_incl
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_65.hex_25.Thm_GlobalTheory_Ex_NumD_qEq_equivalence
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul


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
theorem _root_.solution (hn : n ≠ 0) (mt : Match N N' n) : ∃ w : TowerIso N N' n, SameMatch mt w := by
  have t : ∀ j (p : N.QT ((n ^ j) ^ 2)), ∃ p', mt.r _ p p' := fun j => by rw [← pow_mul]; exact mt.tot _
  have t' : ∀ j (p' : N'.QT ((n ^ j) ^ 2)), ∃ p, mt.r _ p p' := fun j => by rw [← pow_mul]; exact mt.cotot _
  choose f hf using t
  have key : ∀ j p p', mt.r ((n ^ j) ^ 2) p p' ↔ N'.QEq (f j p) p' := fun j p p' =>
    mt.eqv _ p p _ _ (hf j p) ((N.qEq_equivalence _).refl p)
  exact ⟨{
    io := f
    eqv := fun j p q => ⟨fun h => mt.inj _ _ _ _ ((key j _ _).2 h) (hf j q), fun h => (mt.eqv _ _ _ _ _ (hf j p) h).1 (hf j q)⟩
    onto := fun j p' => (t' j p').imp fun p h => (key j _ _).1 h
    mul := fun j p q => (key j _ _).1 (mt.mul _ _ _ _ _ (hf j p) (hf j q))
    incl := fun j p q q' a b c d => (key _ _ _).1 ((r_incl mt (m := n ^ 2) (by ring) (pow_ne_zero _ hn) p (f j p) q q'
      (Multiplicative.toAdd.injective a) b (Multiplicative.toAdd.injective c) d).1 (hf j p))
    wp := fun j p q => mt.wp _ _ _ _ _ (hf j p) (hf j q) }, key⟩
end GlobalTheory.SeriesCompare
