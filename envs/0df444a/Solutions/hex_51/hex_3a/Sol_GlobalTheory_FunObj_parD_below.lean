-- Prove2me | solution 1 for GlobalTheory.FunObj.parD_below
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:15:15.383358+00:00
-- url     : https://prove2.me/submissions/140f7408-b0b4-4cf1-8dbd-342e6a2a1691

import Mathlib
import Definitions.hex_60.hex_61.Def_Development_AbelianVarietyTheory_Definitions_Divisors_KernelNormConstantSpec
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_1c.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HighestWeightBelow
import Theorems.hex_83.hex_89.Thm_GlobalTheory_FunObj_blockC_bd
import Theorems.hex_a9.hex_32.Thm_GlobalTheory_FunObj_a_le
import Theorems.hex_59.hex_bb.Thm_GlobalTheory_FunObj_lows_le
import Theorems.hex_3a.hex_a9.Thm_GlobalTheory_FunObj_Ms_lt
import Theorems.hex_d5.hex_54.Thm_GlobalTheory_FunObj_cloud_gt
import Theorems.hex_90.hex_d9.Thm_GlobalTheory_FunObj_low_lt_a
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_0b.hex_cd.Thm_Formalism_MainNotions_GlobalTheoryTheory_ThLink_le
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_23.hex_85.Thm_GlobalTheory_SignedHC_GridData_entries_parD


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix MvPolynomial
open scoped TensorProduct nonZeroDivisors
open GlobalTheory.SignedHC GlobalTheory.ChiGrid Formalism.L2.DIV Formalism.L2.Ker
open GlobalTheory GlobalTheory.FunObj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Finset
variable (D : D7) (C : ℝ) (τ : D.what₂.Tau)
local notation "Γ" => num D C τ
namespace GlobalTheory.FunObj
theorem _root_.solution {i : ℕ} (hi : i + 1 ≤ D.R.m) {x y : ℚ} (hx : x ∈ entries ((Γ).parD i (Γ).m)) (hy : y ∈ (Γ).blockC ((Γ).m - i)) :
    x < y := by
  have hm : (Γ).m = D.R.m := rfl
  have hb := (blockC_bd D C τ (by omega) (by omega) hy).1
  have ha := a_le D C τ (i := (Γ).m - i) (j := (Γ).m) (by omega)
  rw [GridData.entries_parD] at hx
  rcases mem_union.1 hx with hx | hx
  · have : x < (Γ).a (Γ).m := by
      rcases mem_union.1 hx with hx | hx
      · rcases mem_union.1 hx with hx | hx
        · exact (cloud_gt D C τ hx).2
        · exact low_lt_a D C τ (lows_le D C τ hx)
      · exact low_lt_a D C τ (Ms_lt D C τ hx).le
    linarith
  · obtain ⟨u, hu, hx⟩ := mem_biUnion.1 hx
    have hu := mem_Icc.1 hu
    have b := (blockC_bd D C τ (by omega) (by omega) hx).2
    have := a_add_le (G := Γ) (i := (Γ).m - i) (j := u) (by omega)
    linarith
end GlobalTheory.FunObj
