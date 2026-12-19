-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SegTwo.two_cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T07:44:19.846039+00:00
-- url     : https://prove2.me/submissions/262d6281-d7a0-4d46-86b9-63c004a53f80

import Mathlib
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_02.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyEquivOfJhMultNeZero
import Definitions.hex_8f.hex_c7.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_BernsteinZelevinskyFiniteness
import Definitions.hex_8e.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_GeometricLemma
import Definitions.hex_5c.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityPos
import Definitions.hex_83.hex_03.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicityCuspidalProduct
import Definitions.hex_18.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetMultiplicitySubquotientLe
import Definitions.hex_2e.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IrreducibleSubquotientCuspidalPermutation
import Definitions.hex_07.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FineJacquetSegmentLengthTwo
import Definitions.hex_46.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SizeMatrixPermutationEquivsExist
import Definitions.hex_74.hex_91.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ToQuotEqZeroIff
import Definitions.hex_1e.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentLengthTwoIrreducibleSub
import Theorems.hex_e7.hex_44.Thm_GlobalTheory_CompanionTheory_SegTwo_bot_ne_top_of_isSubquotient
import Theorems.hex_66.hex_df.Thm_GlobalTheory_CompanionTheory_SegTwo_jm_perm
import Theorems.hex_5f.hex_3a.Thm_GlobalTheory_CompanionTheory_SegTwo_exists_surjective_jac
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_f7.hex_d4.Thm_GlobalTheory_AutMult_Contains_of_injective
import Theorems.hex_d0.hex_4b.Thm_GlobalTheory_CompanionTheory_FrobJm_piTensor_rep_isIrreducible
import Theorems.hex_49.hex_8b.Thm_GlobalTheory_CompanionTheory_GeoLink_geometricLemma
import Theorems.hex_29.hex_fb.Thm_GlobalTheory_CompanionTheory_ProdFL_hasFiniteLength_prodIrr
import Theorems.hex_d7.hex_b4.Thm_GlobalTheory_CompanionTheory_Published_bernsteinZelevinskyFiniteness
import Theorems.hex_04.hex_58.Thm_GlobalTheory_CompanionTheory_SegFine2_perm_two
import Theorems.hex_1b.hex_5c.Thm_GlobalTheory_CompanionTheory_SegTwo_cell_cases
import Theorems.hex_9a.hex_19.Thm_GlobalTheory_CompanionTheory_SegTwo_exists_unique_sub
import Theorems.hex_b5.hex_5c.Thm_GlobalTheory_CompanionTheory_SegTwo_incl_injective
import Theorems.hex_be.hex_55.Thm_GlobalTheory_Dec_IsZEigen_smooth
import Theorems.hex_6b.hex_39.Thm_GlobalTheory_Dec_IsZFinite_smooth
import Theorems.hex_5f.hex_f3.Thm_GlobalTheory_DefLift_AllPlus_jm
import Theorems.hex_3c.hex_b2.Thm_GlobalTheory_JHMult_jhMult_ne_zero_iff
import Theorems.hex_37.hex_81.Thm_GlobalTheory_LocGL_HasSupport_isSmooth
import Theorems.hex_dd.hex_67.Thm_GlobalTheory_LocGL_isSmooth_prodIrr
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_d3.hex_fd.Thm_GlobalTheory_SmGL_IsSubquotient_isSmooth
import Theorems.hex_5d.hex_19.Thm_GlobalTheory_SmGL_IsSubquotient_of_injective
import Theorems.hex_fd.hex_1d.Thm_GlobalTheory_T_irreducible_subquotient_cuspidal_permutation
import Theorems.hex_1e.hex_20.Thm_GroundTheory_Automorphic_IsSubquotient_of_injective
import Theorems.hex_fa.hex_8e.Thm_GroundTheory_Automorphic_Parabolic_geometricLemma
import Theorems.hex_5b.hex_2c.Thm_GroundTheory_Automorphic_hasFiniteLength_of_isIrreducible
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.SegTwo
theorem _root_.solution (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) {n N : ℕ} (hn : 0 < n)
    (c : Fin 2 → IrrCl (GL (Fin n) k)) (hc : ∀ a, (clx c a).IsCusp) (hinj : Function.Injective (clx c))
    (hd : ∑ a, (clx c a).1 = N) (hred : ¬ (prodIrr (clx c) hd).IsIrreducible) :
    ∃ S : Subrepresentation (prodIrr (clx c) hd), S.toRepresentation.IsIrreducible ∧
      (∀ S' : Subrepresentation (prodIrr (clx c) hd), S'.toRepresentation.IsIrreducible → S' = S) ∧
      Nonempty ((jac (stdBlocks (fun a => (clx c a).1) hd) S.toRepresentation).Equiv
        (piTensor fun a => (clx c a).rep)) := by
  have hy : ∑ a, (clx c ((Fin.revPerm : Equiv.Perm (Fin 2)) a)).1 = N := hd
  have hP : IsSmooth (prodIrr (clx c) hd) := isSmooth_prodIrr _ hd
  have h₀ := GlobalTheory.CompanionTheory.FrobJm.piTensor_rep_isIrreducible hA (clx c)
  have h₁ := GlobalTheory.CompanionTheory.FrobJm.piTensor_rep_isIrreducible hA fun a => clx c ((Fin.revPerm : Equiv.Perm (Fin 2)) a)
  have m₀ : jm (clx c) hd (prodIrr (clx c) hd) = 1 := jm_perm hA c hc hinj 1 hd hd
  have m₁ := jm_perm hA c hc hinj Fin.revPerm hy hd
  refine exists_unique_sub (stdBlocks (fun a => (clx c a).1) hd) hP
    (GlobalTheory.CompanionTheory.ProdFL.hasFiniteLength_prodIrr hA _ hd)
    (bot_ne_top_of_isSubquotient _ h₀ (jhMult_ne_zero_iff.1 (ne_of_eq_of_ne m₀ one_ne_zero))) hred h₀ h₁
    m₀.le m₁.le ?_ ?_ ?_ ?_
  · intro Y _ _ τ hτ hs
    exact cell_cases (GlobalTheory.CompanionTheory.GeoLink.geometricLemma k).1 (n := n) hn
      (X := fun a => (c a).rep.V) (fun a => (c a).rep.ρ)
      (fun a => (c a).rep.smooth) (fun a => (hc a).2) _ h₀ h₁ hτ hs
  · exact fun S hS => exists_surjective_jac (stdBlocks (fun a => (clx c a).1) hd) h₀ S hS
  · intro U _ _ Q hs hi hsub
    obtain ⟨e', he, h1⟩ := GlobalTheory.T.irreducible_subquotient_cuspidal_permutation hA _ hd hc Q hs hi hsub
    rcases GlobalTheory.CompanionTheory.SegFine2.perm_two e' with rfl | rfl
    · exact Or.inl (jhMult_ne_zero_iff.1 (ENat.one_le_iff_ne_zero.1 h1))
    · exact Or.inr (jhMult_ne_zero_iff.1 (ENat.one_le_iff_ne_zero.1 h1))
  · intro S hS
    exact (GlobalTheory.CompanionTheory.Published.bernsteinZelevinskyFiniteness k).2.1 _ _ _ _ _ _
      ((IsSubquotient.of_injective (incl S) (incl_injective S)).isSmooth hP) (hasFiniteLength_of_isIrreducible hS)
end GlobalTheory.CompanionTheory.SegTwo
