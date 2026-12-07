-- Prove2me | solution 1 for UpperTheory.N.family_bound_at_two_three_of_local_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:37:09.431494+00:00
-- url     : https://prove2.me/submissions/8dccff83-d0e5-4b93-9843-b73540324258

import Definitions.hex_bc.hex_9c.Def_Development_AutomorphicArithmetic_ResidueCharacters_RowThreeC
import Definitions.hex_3f.hex_65.Def_Development_AutomorphicArithmetic_ResidueCharacters_NumCost
import Definitions.hex_32.hex_ef.Def_Development_AutomorphicArithmetic_CyclotomicBounds_SmallFacts
import Definitions.hex_68.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdmissibleParametersFamilyConstStatement
import Definitions.hex_0e.hex_f3.Def_Development_AutomorphicArithmetic_ResidueCharacters_FamilyBoundAtTwoThreeOfLocalBounds
import Theorems.hex_87.hex_ca.Thm_UpperTheory_N_mid_of_rowOn
import Theorems.hex_23.hex_16.Thm_Formalism_FrobeniusOrbits_Decomp_two_mem
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_5b.hex_fa.Thm_GlobalTheory_NLink_midF_mono
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_58.hex_12.Thm_P2M_UpperTheory_N_Num_factorization_condN__fef622d6e87a
import Theorems.hex_c4.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_small
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_ac.hex_b4.Thm_UpperTheory_N_Num_factorization_condN
import Theorems.hex_00.hex_41.Thm_UpperTheory_Small_two_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.NLink
open UpperTheory UpperTheory.N
namespace UpperTheory.N
theorem _root_.solution (h3qd : ∀ D : D7, 3 ≠ D.host.q ∧ 3 ≠ D.host.d)
    (h2 : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ RowTwoC A B) (h3 : ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ RowThreeC A B)
    {eps : ℝ} (Fm : FamP eps) : BoundAtTwoAndThreeForFamily Fm := by
  obtain ⟨A, B, hA, hB, h2⟩ := h2
  obtain ⟨A', B', hA', hB', h3⟩ := h3
  obtain ⟨C, x0, hC, h2⟩ := mid_of_rowOn (fun _ l => l = 2) (fun D l _ (e : l = 2) =>
    Num.factorization_condN D (by rw [e]; exact UpperTheory.Small.two_mem D.host)) A B hA hB (fun Fm => h2 Fm) Fm
  obtain ⟨C', x1, hC', h3⟩ := mid_of_rowOn (fun D l => l = 3 ∧ l ∉ D.host.small) (fun D l _ (e : l = 3 ∧ l ∉ D.host.small) =>
    Num.factorization_condN' D (by rw [e.1]; exact (h3qd D).1) (by rw [e.1]; exact (h3qd D).2)) A' B' hA' hB' (fun Fm => h3 Fm) Fm
  refine ⟨max C C', max x0 x1, fun x hxx hx i HW F Cm X C₂ hS k hTw hl π hπ => ?_⟩
  have h0 : 0 ≤ max C C' := hC.trans (le_max_left _ _)
  rcases hl with hl | hl
  · have h := h2 x ((le_max_left _ _).trans hxx) hx i HW F Cm X C₂ hS k hTw hl π hπ
    have h' := midF_mono (Fm.L x i) (le_max_left C C') h0
    unfold Bd at h ⊢; linarith
  · have h := h3 x ((le_max_right _ _).trans hxx) hx i HW F Cm X C₂ hS k hTw hl π hπ
    have h' := midF_mono (Fm.L x i) (le_max_right C C') h0
    unfold Bd at h ⊢; linarith
end UpperTheory.N
