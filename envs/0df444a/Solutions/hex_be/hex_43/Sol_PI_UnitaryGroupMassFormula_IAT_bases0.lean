-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.IAT.bases0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:44:23.590187+00:00
-- url     : https://prove2.me/submissions/dc14318d-573d-46e7-b6e2-c5add180da00

import Definitions.hex_c3.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_IntegralityAtFormsOfIncrements
import Definitions.hex_77.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_NaturalTranslateAdelicFunction
import Definitions.hex_c6.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IntegralityAtPrimeLattices_RootOfUnityInt
import Theorems.hex_5b.hex_0c.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_bnd_mono
import Theorems.hex_ad.hex_cb.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_dual_le_bnd
import Theorems.hex_8d.hex_c5.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_dual_span
import Theorems.hex_a8.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_isLocBasis
import Theorems.hex_8a.hex_21.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_le_bnd
import Theorems.hex_17.hex_53.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_fg_of_le_bnd
import Theorems.hex_3e.hex_ce.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_clsCrd_lat
import Theorems.hex_3d.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwB_gramN_det
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.IAT
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB NumberField Classical
  IsDedekindDomain Formalism.UG
variable {D : D7} {u : D.what₂.Word}
namespace PI.UnitaryGroupMassFormula.IAT
theorem _root_.solution (T : Forms0 D u) (c : (D.mem u).C.cls 0) :
    (∃ B : GL (Fin (D.R.N 0)) D.host.E, IsLocBasis (D.mem u).A.T (Ld D u 0 (Nat.zero_le _) c : Set _) B) ∧
    ∀ v, ∃ B' : GL (Fin (D.R.N 0)) D.host.E,
      IsLocBasis (D.mem u).A.T (Lk T.atT 0 (Nat.zero_le _) v c : Set _) B' := by
  have : Fact (D.mem u).A.T.Prime := ⟨(D.mem u).A.T_prime⟩
  have hL := bwB_clsCrd_lat D u 0 (Nat.zero_le _) c
  obtain ⟨d, hd, hle⟩ := dual_le_bnd (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _))
    (bwB_gramN_det D 0 (Nat.zero_le _)) _ hL
  obtain ⟨d0, hd0, hle0⟩ := exists_le_bnd _ hL
  have hLd : Ld D u 0 (Nat.zero_le _) c ≤ bnd d := hle
  have hLd_sp := dual_span (sigD D : D.host.E →+* D.host.E) (gramN D 0 (Nat.zero_le _)) _ hL
  refine ⟨exists_isLocBasis _ _ _ (fg_of_le_bnd hd hLd) hLd_sp, fun v => exists_isLocBasis _ _ _ ?_ ?_⟩
  · refine fg_of_le_bnd (mul_ne_zero hd hd0) (sup_le (hle0.trans (bnd_mono d0 d)) ?_)
    refine (Submodule.smul_le_right.trans hLd).trans ?_
    rw [mul_comm]
    exact bnd_mono d d0
  · exact eq_top_iff.2 (hL.span_eq_top ▸ Submodule.span_mono (SetLike.coe_subset_coe.2 le_sup_left))
end PI.UnitaryGroupMassFormula.IAT
