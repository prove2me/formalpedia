-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ModelS.f_highest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:49:35.745564+00:00
-- url     : https://prove2.me/submissions/fa76c6df-c0e3-413f-bcca-ce8919fe82ce

import Mathlib
import Definitions.hex_12.hex_74.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OrderedCechToCatCochainsOneApplyValueAtSubset
import Definitions.hex_a5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EuOfDifferentiableAt
import Definitions.hex_4b.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionAtOne
import Definitions.hex_02.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionKHighestWeight
import Theorems.hex_05.hex_a5.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_muZ_antitone
import Theorems.hex_46.hex_1d.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_dif_nonneg
import Theorems.hex_0e.hex_ff.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_sum_dif
import Theorems.hex_f1.hex_3a.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Pf_lt
import Theorems.hex_74.hex_74.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Pf_eq
import Theorems.hex_9c.hex_c9.Thm_GlobalTheory_CompanionTheory_ModelS_Fhw_Kf_fRaw
import Theorems.hex_28.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_f1
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_94.hex_24.Thm_Formalism_MainNotions_LevelRaisingOperators_IsMul_ext
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_63.hex_32.Thm_GlobalTheory_SchurProjCompare_IsCyclic_ext
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open PositivityTheory.RgTw (Mat)
open GlobalTheory.CompanionTheory.GLK (e1 e2 f1)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory.CompanionTheory.ModelS.Fhw
namespace GlobalTheory.CompanionTheory.ModelS
theorem _root_.solution (n : ℕ) (lam : Fin n → ℤ) (hl : Antitone lam) (lev : Fin n → ℕ) (hv : IsLev lam lev)
    (F : GlobalTheory.CompanionTheory.ModelS.SmF n) (hF : F.1 = GlobalTheory.CompanionTheory.ModelS.fRaw lam lev) :
    (∀ a b : Fin n, a < b → GlobalTheory.CompanionTheory.ModelS.Kf a b F = 0) ∧
      ∀ a : Fin n, GlobalTheory.CompanionTheory.ModelS.Kf a a F = (GlobalTheory.CompanionTheory.ModelS.muZ lam lev a : ℂ) • F := by
  have hd : ∀ j : Fin n, (j : ℕ) + 1 < n → 0 ≤ GlobalTheory.CompanionTheory.ModelS.dif (GlobalTheory.CompanionTheory.ModelS.muZ lam lev) j :=
    fun j hj => dif_nonneg (muZ_antitone hl hv) j hj
  have hP : ∀ x ∈ GLs n, F.1 x = Pf (GlobalTheory.CompanionTheory.ModelS.dif (GlobalTheory.CompanionTheory.ModelS.muZ lam lev)) x *
      Qf (GlobalTheory.CompanionTheory.ModelS.dif (GlobalTheory.CompanionTheory.ModelS.yZ lam lev)) x := by
    intro x hx
    rw [hF, GlobalTheory.CompanionTheory.ModelS.fRaw, Set.indicator_of_mem hx, Finset.prod_mul_distrib]
    rfl
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · apply Subtype.ext
    funext g
    by_cases hg : g ∈ GLs n
    · rw [Kf_fRaw hd F hP a b hg, Pf_lt hd hg hab, zero_mul]
      rfl
    · exact (GlobalTheory.CompanionTheory.ModelS.Kf a b F).2.2 g hg
  · apply Subtype.ext
    funext g
    by_cases hg : g ∈ GLs n
    · rw [Kf_fRaw hd F hP a a hg, Pf_eq hd hg a, Submodule.coe_smul, Pi.smul_apply, hP g hg, smul_eq_mul,
        sum_dif]
      ring
    · rw [(GlobalTheory.CompanionTheory.ModelS.Kf a a F).2.2 g hg, Submodule.coe_smul, Pi.smul_apply, F.2.2 g hg, smul_zero]
end GlobalTheory.CompanionTheory.ModelS
