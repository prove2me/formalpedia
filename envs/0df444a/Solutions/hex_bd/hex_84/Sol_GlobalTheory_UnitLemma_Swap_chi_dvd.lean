-- Prove2me | solution 1 for GlobalTheory.UnitLemma.Swap.chi_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:13:56.933353+00:00
-- url     : https://prove2.me/submissions/e0bf838c-badc-4b5a-9120-384a5f5bd280

import Mathlib
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_e7.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ValIrreducible
import Definitions.hex_e6.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsLocalRingOfIdem
import Definitions.hex_14.hex_53.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AlgebraTools_DualLattice
import Definitions.hex_21.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeightedCountStableLatticesProductDescentGLStatement
import Definitions.hex_11.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LatticeCountAndGramDetSignNormClassStatement
import Definitions.hex_5a.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EtaGramDetEqOneOfSelfDualLatticeStatement
import Definitions.hex_a3.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvolutiveAlgebraProductIdentity
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Swap
open GlobalTheory.UnitLemma GlobalTheory.UnitLemma.Orbit Polynomial
variable {E : Type} [Field E] {C : Type} [CommRing C] [Algebra E C] [Module.Finite E C]
namespace GlobalTheory.UnitLemma.Swap
theorem _root_.solution (g : C) (hs : (LinearMap.mulLeft E g).charpoly.Separable) (f : E[X]) (hf : aeval g f = 0) :
    (LinearMap.mulLeft E g).charpoly ∣ f := by
  classical
  by_cases hf0 : f = 0
  · rw [hf0]
    exact dvd_zero _
  set T := LinearMap.mulLeft E g with hT
  have hlm : Algebra.lmul E C g = T := by
    ext x
    simp [hT]
  have hfT : aeval T f = 0 := by
    rw [← hlm, Polynomial.aeval_algHom_apply, hf, map_zero]

  let b := Module.finBasis E C
  let M := LinearMap.toMatrixAlgEquiv b T
  have hMχ : M.charpoly = T.charpoly := LinearMap.charpoly_toMatrix T b
  have hfM : aeval M f = 0 := by
    have hM : M = (LinearMap.toMatrixAlgEquiv b).toAlgHom T := rfl
    rw [hM, Polynomial.aeval_algHom_apply, hfT, map_zero]
  let L := AlgebraicClosure E
  let ML : Matrix (Fin (Module.finrank E C)) (Fin (Module.finrank E C)) L :=
    (AlgHom.mapMatrix (Algebra.ofId E L)) M
  have hmon : T.charpoly.Monic := LinearMap.charpoly_monic T
  have hcL : ML.charpoly = T.charpoly.map (algebraMap E L) := by
    rw [← hMχ]
    exact Matrix.charpoly_map M (algebraMap E L)
  have hfL : aeval ML (f.map (algebraMap E L)) = 0 := by
    rw [Polynomial.aeval_map_algebraMap, Polynomial.aeval_algHom_apply, hfM, map_zero]
  have hroot : ∀ x ∈ (T.charpoly.map (algebraMap E L)).roots, (f.map (algebraMap E L)).IsRoot x := by
    intro x hx
    have hx' : IsRoot ML.charpoly x := by
      rw [hcL]
      exact (Polynomial.mem_roots (hmon.map _).ne_zero).mp hx
    have : Nonempty (Fin (Module.finrank E C)) := by
      by_contra hne
      rw [not_nonempty_iff] at hne
      rw [Matrix.charpoly_isEmpty] at hx'
      simp at hx'
    have hsp : x ∈ spectrum L ML := Matrix.mem_spectrum_of_isRoot_charpoly hx'
    have h2 := spectrum.subset_polynomial_aeval ML (f.map (algebraMap E L)) ⟨x, hsp, rfl⟩
    rw [hfL, spectrum.zero_eq] at h2
    exact h2
  have hsplit : (T.charpoly.map (algebraMap E L)).Splits := IsAlgClosed.splits _
  have hnd : (T.charpoly.map (algebraMap E L)).roots.Nodup := Polynomial.nodup_roots (hs.map)
  have hfL0 : f.map (algebraMap E L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap E L).injective).mpr hf0
  have hdvd : T.charpoly.map (algebraMap E L) ∣ f.map (algebraMap E L) := by
    rw [hsplit.eq_prod_roots_of_monic (hmon.map _),
      Multiset.prod_X_sub_C_dvd_iff_le_roots hfL0, Multiset.le_iff_subset hnd]
    intro x hx
    exact (Polynomial.mem_roots hfL0).mpr (hroot x hx)
  exact (Polynomial.map_dvd_map (algebraMap E L) (algebraMap E L).injective hmon).mp hdvd
end GlobalTheory.UnitLemma.Swap
