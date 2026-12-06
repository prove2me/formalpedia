-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.LocalParam.charpoly_eq_of_trace_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:46:13.94434+00:00
-- url     : https://prove2.me/submissions/8890bc0c-e616-4d15-97c1-2534945ac360

import Mathlib
import Definitions.hex_2e.hex_cb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_LocalGlobalCompatibility_TemperedLocalGlobal_LocalGlobalOfIwahori
import Definitions.hex_3d.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EsymmMemVirtualCharactersOfPowerSumEigenvalues
import Definitions.hex_5d.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RelationsOfExistenceOfSubgroup
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_30.hex_c1.Thm_GlobalTheory_CharpolyPow_roots_charpoly_pow
import Theorems.hex_89.hex_d0.Thm_GlobalTheory_EsymmVirt_esymm_eq_of_psum_eq
import Theorems.hex_fd.hex_09.Thm_GlobalTheory_GalOfCusp_IsConjDual_trace


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory GlobalTheory.GalOfCusp GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.Pst
open LocalGlobalAboveLAlt
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocalParam
namespace GlobalTheory.CompanionTheory.LocalParam
theorem _root_.solution {n : ℕ} (M M' : Matrix (Fin n) (Fin n) ℂ)
    (h : ∀ j : ℕ, 0 < j → (M ^ j).trace = (M' ^ j).trace) : M.charpoly = M'.charpoly := by
  have hr : ∀ (T : Matrix (Fin n) (Fin n) ℂ) (j : ℕ),
      (T ^ j).trace = (T.charpoly.roots.map (· ^ j)).sum := by
    intro T j
    rw [Matrix.trace_eq_sum_roots_charpoly, GlobalTheory.CharpolyPow.roots_charpoly_pow]
  have he : ∀ k, M.charpoly.roots.esymm k = M'.charpoly.roots.esymm k :=
    GlobalTheory.EsymmVirt.esymm_eq_of_psum_eq _ _ fun j hj => by rw [← hr, ← hr, h j hj]
  have hc : ∀ T : Matrix (Fin n) (Fin n) ℂ, Multiset.card T.charpoly.roots = T.charpoly.natDegree :=
    fun T => IsAlgClosed.card_roots_eq_natDegree
  ext k
  rcases Nat.lt_or_ge n k with hk | hk
  · rw [coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]),
      coeff_eq_zero_of_natDegree_lt (by rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])]
  · have hd : ∀ T : Matrix (Fin n) (Fin n) ℂ, T.charpoly.natDegree = n := fun T => by
      rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin]
    rw [coeff_eq_esymm_roots_of_card (hc M) (by rwa [hd]),
      coeff_eq_esymm_roots_of_card (hc M') (by rwa [hd]), hd, hd, he,
      (Matrix.charpoly_monic M).leadingCoeff, (Matrix.charpoly_monic M').leadingCoeff]
end GlobalTheory.CompanionTheory.LocalParam
