-- Prove2me | solution 1 for Formalism.MainNotions.S.Gauge.setEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:40:21.365058+00:00
-- url     : https://prove2.me/submissions/402e8b71-8212-4f61-b67a-d4fe9ed53a2c

import Definitions.hex_2b.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfB
import Definitions.hex_fb.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeDensL
import Definitions.hex_fd.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SGaugeCdPfT
import Theorems.hex_d1.hex_6d.Thm_Formalism_MainNotions_S_Gauge_exp_reindex
import Theorems.hex_bb.hex_7b.Thm_Formalism_MainNotions_S_Gauge_l1_entry_sum_reindex
import Theorems.hex_eb.hex_04.Thm_Formalism_MainNotions_S_Gauge_lieU_iff
import Theorems.hex_f5.hex_26.Thm_Formalism_MainNotions_S_Gauge_linT_apply
import Theorems.hex_ee.hex_22.Thm_Formalism_MainNotions_S_Gauge_linT_cM
import Theorems.hex_27.hex_bf.Thm_P2M_Formalism_MainNotions_S_Gauge_uMat_expC__6d44b46a7760


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Set Matrix
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Gauge
variable {n P Q : ℕ}
namespace Formalism.MainNotions.S.Gauge
theorem _root_.solution (ε : Fin n → Bool) (e : Fin P ⊕ Fin Q ≃ Fin n) : SetEq ε e := by
  intro h1 h2 r
  ext g
  constructor
  · rintro ⟨a, ⟨t, ht, rfl⟩, hat⟩
    have hexp : umat (expC ε t) = NormedSpace.exp (linT ε t) := uMat_expC' ε t
    have hY : Formalism.REAL.inG ε (linT ε t) := by rw [linT_apply]; exact inG_of_gLie ε _
    have hXY : reindex e e ((reindex e e).symm (linT ε t)) = linT ε t := (reindex e e).apply_symm_apply _
    have hX : (reindex e e).symm (linT ε t) ∈ Formalism.BasicNotions.lieU P Q := (lieU_iff ε e h1 h2 _).2 (by rw [hXY]; exact hY)
    refine ⟨⟨_, hX⟩, ?_, ?_⟩
    · show ∑ i, ∑ j, ‖(reindex e e).symm (linT ε t) i j‖ < r
      rw [← l1_entry_sum_reindex e, hXY]; exact ht
    · apply (reindex e e).injective
      show reindex e e (Formalism.BasicNotions.UpqT.mat g) = reindex e e (NormedSpace.exp ((reindex e e).symm (linT ε t)))
      rw [← hat, hexp, ← exp_reindex, hXY]
  · rintro ⟨X, hXb, hgX⟩
    have hY : Formalism.REAL.inG ε (reindex e e (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)) :=
      (lieU_iff ε e h1 h2 _).1 X.2
    refine ⟨expC ε (cM ε (reindex e e (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ))), ⟨_, ?_, rfl⟩, ?_⟩
    · show ∑ i, ∑ j, ‖linT ε (cM ε (reindex e e (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ))) i j‖ < r
      rw [linT_cM hY, l1_entry_sum_reindex]; exact hXb
    · have hexp : umat (expC ε (cM ε (reindex e e (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)))) =
          NormedSpace.exp (linT ε (cM ε (reindex e e (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)))) :=
        uMat_expC' ε _
      rw [hexp, linT_cM hY, hgX, exp_reindex]
end Formalism.MainNotions.S.Gauge
