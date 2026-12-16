-- Prove2me | solution 1 for GlobalTheory.LocM.nonempty_sum1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:44:38.336815+00:00
-- url     : https://prove2.me/submissions/e37b90ad-34ec-40ad-b1ab-f35dd6127bb6

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFormEqOneAddMul
import Theorems.hex_f7.hex_55.Thm_GlobalTheory_LocM_exists_form_eq_one_add_mul
import Theorems.hex_fe.hex_26.Thm_GlobalTheory_LocM_exists_isCompl_equiv_quot
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_1f.hex_30.Thm_GlobalTheory_ChowHt_IsChowFormCycle_ne_zero
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_0e.hex_f5.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_IsPeriodMap_map_smul
import Theorems.hex_7d.hex_e7.Thm_GlobalTheory_IsGradedMap_liftQ
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_94.hex_54.Thm_GlobalTheory_ModelSum_rank_eq
import Theorems.hex_61.hex_61.Thm_GlobalTheory_ThetaFn_HasAnConst_ne_zero
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_01.hex_51.Thm_GlobalTheory_ZH_TorsionValue_mem_ker
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
import Theorems.hex_78.hex_7f.Thm_ReciprocityTheory_PGsh_Up_U3_IsTeich_ne_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocM
namespace GlobalTheory.LocM
theorem _root_.solution :
    ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p), Nonempty ct.Sum1 := by
  intro D A N j S κ p ct
  have := S.Dw.proj
  have : Nontrivial S.Dw.La := Module.nontrivial_of_finrank_pos (R := 𝓞 D.host.E)
    (by rw [S.Dw.rank, S.rank_eq]; exact lt_of_lt_of_le two_pos S.two_le)
  have hp0 : (p : 𝓞 D.host.E) ≠ 0 := by exact_mod_cast ct.hp.ne_zero
  obtain ⟨g, x, t, hg⟩ := exists_form_eq_one_add_mul (M := S.Dw.La) hp0
  let P : Submodule (𝓞 D.host.E) S.Dw.La := Ideal.span {(p : 𝓞 D.host.E)} • ⊤
  let ψ : ct.LaP →ₗ[𝓞 D.host.E] 𝓞 D.host.E ⧸ Ideal.span {(p : 𝓞 D.host.E)} :=
    P.liftQ ((Ideal.span {(p : 𝓞 D.host.E)}).mkQ ∘ₗ g) (Submodule.smul_le.2 fun r hr n _ => by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, map_smul,
        smul_eq_mul]
      exact Ideal.mul_mem_right _ _ hr)
  have hx : ψ (Submodule.Quotient.mk x) = 1 := by
    show Submodule.Quotient.mk (g x) = (1 : 𝓞 D.host.E ⧸ Ideal.span {(p : 𝓞 D.host.E)})
    exact (Submodule.Quotient.eq _).2 (by
      rw [hg, add_sub_cancel_left]
      exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))
  have hIx : ∀ r ∈ Ideal.span {(p : 𝓞 D.host.E)}, r • (Submodule.Quotient.mk x : ct.LaP) = 0 := by
    intro r hr
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  obtain ⟨l, hl, he⟩ := exists_isCompl_equiv_quot _ ψ _ hx hIx
  exact ⟨⟨l, hl, he⟩⟩
end GlobalTheory.LocM
