-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_SpreadBundle_model_iff_along_332117394368
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:48:18.512236+00:00
-- url     : https://prove2.me/submissions/27ea0932-f552-4420-a183-0cfd906cd7cc

import Mathlib
import Definitions.hex_91.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_Statements
import Definitions.hex_4d.hex_27.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_IsIsoPullbackObjUnitToUnit
import Definitions.hex_24.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_IntegralModels_NonemptyPullbackIsoIff
import Theorems.hex_65.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Model_nonempty_pullback_iso_iff_f378ffd50dcd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
open CategoryTheory Opposite AlgebraicGeometry Limits TopologicalSpace
noncomputable section
universe u
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
namespace SpreadBundle
theorem _root_.solution (X : Scheme.{0}) (p : Nat.Primes) :
    (∀ E : (GroundTheory.Heights₂.Heights.Model.baseChange (toSpecZ X) (ZLoc p)).Modules,
      GroundTheory.Heights₂.Heights.Model.IsVectorBundle E →
      ∃ m : ℕ, 0 < m ∧ ¬ (p : ℕ) ∣ m ∧ ∀ n : ℕ, m ∣ n → ∀ hn : ¬ ((p : ℕ) : ℤ) ∣ (n : ℤ),
        ∃ E' : (GroundTheory.Heights₂.Heights.Model.invOpen (toSpecZ X) n : Scheme.{0}).Modules,
          GroundTheory.Heights₂.Heights.Model.IsVectorBundle E' ∧
          Nonempty ((Scheme.Modules.pullback (GroundTheory.Heights₂.Heights.Model.toInvOpen (toSpecZ X)
            (ZLoc p) n (GroundTheory.Heights₂.Heights.Model.isUnit_intCast_zLoc p n hn))).obj E' ≅ E)) ↔
      SpreadBundle.Along X p (Spec.map (CommRingCat.ofHom (Int.castRingHom (ZLoc p)))) := by
  refine forall_congr' fun E => imp_congr_right fun _ => exists_congr fun m =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun n =>
      imp_congr_right fun _ => ?_
  have hdvd : ¬ ((p : ℕ) : ℤ) ∣ (n : ℤ) ↔ ¬ (p : ℕ) ∣ n := by
    rw [Int.natCast_dvd_natCast]
  constructor
  · intro h hn
    obtain ⟨E', hE', hiso⟩ := h (hdvd.2 hn)
    exact ⟨E', hE', (nonempty_pullback_iso_iff _ _ _
      (GroundTheory.Heights₂.Heights.Model.toInvOpen_ι _ _ _ _) E' E).1 hiso⟩
  · intro h hn
    obtain ⟨E', hE', hiso⟩ := h (hdvd.1 hn)
    exact ⟨E', hE', (nonempty_pullback_iso_iff _ _ _
      (GroundTheory.Heights₂.Heights.Model.toInvOpen_ι _ _ _ _) E' E).2 hiso⟩
end SpreadBundle
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Model
