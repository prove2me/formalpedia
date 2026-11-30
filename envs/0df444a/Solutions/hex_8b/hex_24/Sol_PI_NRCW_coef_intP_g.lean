-- Prove2me | solution 1 for PI.NRCW.coef_intP_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:35:13.720264+00:00
-- url     : https://prove2.me/submissions/0601c946-df77-409a-9723-7dcdf8b7b0a2

import Mathlib
import Definitions.hex_84.hex_12.Def_Formalism_PeriodIntegrals_PairValDefs
import Definitions.hex_9b.hex_96.Def_Formalism_PeriodIntegrals_NormRepChange
import Definitions.hex_a9.hex_ec.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_Development
import Definitions.hex_05.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_NlamFrameMem
import Definitions.hex_4e.hex_81.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemXS
import Definitions.hex_67.hex_00.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationChange_CoefXOfMemSpanO
import Theorems.hex_8a.hex_46.Thm_PI_NRCW_mul_not_mem_P
import Theorems.hex_9b.hex_88.Thm_PI_NRCW_mem_LP
import Theorems.hex_a6.hex_4f.Thm_PI_NRCW_smul_eq_E
import Theorems.hex_f7.hex_e1.Thm_P2M_PI_NRCW_mem_localization_of_mem__a2ef927816e0
import Theorems.hex_1e.hex_78.Thm_PI_NRCW_mem_gLam
import Theorems.hex_2b.hex_82.Thm_PI_NRCW_coef_intP
import Theorems.hex_45.hex_dd.Thm_PI_NRCW_coefX_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.NRCW
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.PairValDefs IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (P : HeightOneSpectrum (𝓞 D.host.E))
namespace PI.NRCW
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {T : D.host.E} {G : LFlag (VS D) D.R.rS T}
    (hC : IsFixedConv Λ (gS D) G) (hP : ((gS D : ℕ) : 𝓞 D.host.E) ∈ P.asIdeal)
    (hg : ((gS D : ℕ) : D.host.E) ≠ 0) {Y : (VS D).V}
    (hY : Y ∈ LP P (Ideal.span {((gS D : ℕ) : 𝓞 D.host.E)} • Λ)) (hYX : Y ∈ G.fl.X) (a : Fin D.R.rS) :
    IntP P (G.fl.coefX Y a / (gS D : D.host.E)) := by
  obtain ⟨s, hs, hsY⟩ := (mem_LP P).mp hY
  obtain ⟨l, hl, hlY⟩ := mem_gLam.mp hsY
  have hl' : l = ((s : D.host.E) / (gS D : D.host.E)) • Y := by
    rw [smul_eq_E] at hlY
    rw [div_eq_mul_inv, mul_comm, ← smul_smul, ← hlY, smul_smul, inv_mul_cancel₀ hg, one_smul]
  have hlX : l ∈ G.fl.X := by rw [hl']; exact Submodule.smul_mem _ _ hYX
  obtain ⟨t, ht, o, ho⟩ := coef_intP P hC hP (mem_localization_of_mem₃ P hl) hlX a
  refine ⟨t * s, mul_not_mem_P P ht hs, o, ?_⟩
  rw [hl', coefX_smul _ hYX] at ho
  rw [← ho]
  push_cast
  ring
end PI.NRCW
