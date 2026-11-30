-- Prove2me | solution 1 for GlobalTheory.SeriesCompare.exists_move
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:33:33.938848+00:00
-- url     : https://prove2.me/submissions/86e1077b-7f5c-44c4-8d08-cfbe70157e19

import Mathlib
import Definitions.hex_8b.hex_67.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_ThetaTowerRecognition
import Definitions.hex_06.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_CubNSucc
import Definitions.hex_b0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_DegenerationWeilPairingProperties
import Definitions.hex_96.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NormRepGeneratorsAndThetaSeriesTerm
import Definitions.hex_0f.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HomTransport
import Definitions.hex_e3.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SummableVtQT
import Definitions.hex_e8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SummableEvTOfQMap
import Theorems.hex_2f.hex_07.Thm_GlobalTheory_SeriesCompare_qEq_qMap
import Theorems.hex_9d.hex_bb.Thm_GlobalTheory_SeriesCompare_wp_qMap
import Theorems.hex_ce.hex_60.Thm_GlobalTheory_AmpleLocal_Sc_mul
import Theorems.hex_92.hex_6a.Thm_GlobalTheory_Ex_NumD_Hom_Rel_mul
import Theorems.hex_5d.hex_fc.Thm_GlobalTheory_HasQExpansion_mul
import Theorems.hex_d8.hex_43.Thm_GlobalTheory_HasUnitLeadingExpansion_mul
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
variable {C : Type} [NormedField C] {N N' M M' : NumD C} {n : ℕ} (I : NumD.Hom (RingHom.id C) N M)
  (I' : NumD.Hom (RingHom.id C) N' M')
namespace GlobalTheory.SeriesCompare
theorem _root_.solution (hI : ∀ k, Function.Bijective (qMap I k)) (hI' : ∀ k, Function.Bijective (qMap I' k))
    (w : TowerIso N N' n) : ∃ w₀ : TowerIso M M' n, ∀ j p, w₀.io j (qMap I _ p) = qMap I' _ (w.io j p) := by
  let E := fun k => MulEquiv.ofBijective (qMap I k) (hI k)
  have hE : ∀ k p, qMap I k ((E k).symm p) = p := fun k p => (E k).apply_symm_apply p
  have g : ∀ {k l} (p : N.QT k) (q : N.QT l), (qMap I _ q).1.2 = (qMap I _ p).1.2 → q.1.2 = p.1.2 := fun p q h => by
    have := (hI 0).1 (a₁ := ⟨(1, q.1.2), by rw [NumD.mem_QT, pow_zero]; exact N.io_zero.symm⟩)
      (a₂ := ⟨(1, p.1.2), by rw [NumD.mem_QT, pow_zero]; exact N.io_zero.symm⟩) (Subtype.ext (Prod.ext rfl h))
    exact congrArg (fun x : N.QT 0 => x.1.2) this
  refine ⟨{
    io := fun j p => qMap I' _ (w.io j ((E _).symm p))
    eqv := fun j p q => by rw [qEq_qMap I' (hI' _).1, w.eqv, ← qEq_qMap I (hI _).1, hE, hE]
    onto := fun j p' => ?_
    mul := fun j p q => by rw [← map_mul, map_mul (E _).symm, qEq_qMap I' (hI' _).1]; exact w.mul _ _ _
    incl := fun j p q q' a b c d => ?_
    wp := fun j p q => by rw [wp_qMap, w.wp, ← wp_qMap I, hE, hE] }, fun j p =>
      congrArg (fun x => qMap I' _ (w.io j x)) ((E _).symm_apply_apply p)⟩
  · obtain ⟨p', rfl⟩ := (hI' _).2 p'
    obtain ⟨p, hp⟩ := w.onto j p'
    exact ⟨E _ p, by rw [MulEquiv.symm_apply_apply, qEq_qMap I' (hI' _).1]; exact hp⟩
  · have e : (n ^ (j + 1)) ^ 2 = (n ^ j) ^ 2 * n ^ 2 := by ring
    have h' : q' = qMap I' _ (up e (w.io j ((E _).symm p))) :=
      Subtype.ext (Prod.ext (Multiplicative.toAdd.injective (c.trans (map_nsmul I'.e _ _).symm)) d)
    rw [h', qEq_qMap I' (hI' _).1]
    refine w.incl j _ _ _ (I.e.injective ?_) (g _ _ (by rw [hE, hE, b])) rfl rfl
    rw [map_nsmul]
    exact (congrArg (fun x : M.QT _ => x.1.1.toAdd) (hE _ q)).trans (a.trans
      (congrArg (fun x : M.QT _ => n ^ 2 • x.1.1.toAdd) (hE _ p)).symm)
end GlobalTheory.SeriesCompare
