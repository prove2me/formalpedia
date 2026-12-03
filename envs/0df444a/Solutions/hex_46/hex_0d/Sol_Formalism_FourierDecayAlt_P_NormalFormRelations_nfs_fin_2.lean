-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.NormalFormRelations.nfs_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:01:08.716398+00:00
-- url     : https://prove2.me/submissions/d939c9fe-1f74-4509-87c5-30ece09e5bc5

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_f7.hex_59.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_BB_span
import Theorems.hex_b1.hex_d7.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_kap_mem
import Theorems.hex_b1.hex_90.Thm_Formalism_FourierDecayAlt_P_CutMP_jdh_smul_eq
import Theorems.hex_7d.hex_8d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_add
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_5b.hex_a6.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_add
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_dd.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_add
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_61.hex_ae.Thm_Formalism_FourierDecayAlt_P_Qx2_LL_add
import Theorems.hex_b7.hex_48.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_add
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_1c.hex_aa.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_add
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_36.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution {Q x : MA.A P (MA.DQ P)} {n : ℕ} (hx : x ∈ NFs L (BB P L) Q n) :
    ∃ (m : ℕ) (b : Fin m → MA.A P (MA.DQ P)) (u : Fin m → List (MA.A P (MA.DQ P))),
      (∀ j, b j ∈ Submonoid.closure (MA.bddSet P L)) ∧ (∀ j, (u j).length = n ∧ ∀ a ∈ u j, a ∈ MA.hatSet P L) ∧
      x = ∑ j, b j * Q * (u j).prod := by
  have h1 : x ∈ Submodule.span ℂ {x | ∃ b ∈ Submonoid.closure (MA.bddSet P L), ∃ h : List (MA.A P (MA.DQ P)),
      h.length = n ∧ (∀ a ∈ h, a ∈ hats L) ∧ x = b * Q * h.prod} := by
    refine Submodule.span_le.2 ?_ hx
    rintro y ⟨b, hb, h, hl, hh, rfl⟩
    have hb' := BB_span hb
    clear hb
    induction hb' using Submodule.span_induction with
    | mem b hb => exact Submodule.subset_span ⟨b, hb, h, hl, hh, rfl⟩
    | zero => rw [zero_mul, zero_mul]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [add_mul, add_mul]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [smul_mul_assoc, smul_mul_assoc]; exact Submodule.smul_mem _ _ hx
  obtain ⟨m, c, g, hs⟩ := Submodule.mem_span_set'.1 h1
  choose b hb u hl hh hg using fun j => (g j).2
  refine ⟨m, fun j => MA.kap P (MA.DQ P) (fun _ => c j) * b j, u,
    fun j => Submonoid.mul_mem _ (jdh_kap_mem P L _) (hb j), fun j => ⟨hl j, hh j⟩, ?_⟩
  rw [← hs]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hg j, jdh_smul_eq]
  simp only [mul_assoc]
end Formalism.FourierDecayAlt.P.NormalFormRelations
