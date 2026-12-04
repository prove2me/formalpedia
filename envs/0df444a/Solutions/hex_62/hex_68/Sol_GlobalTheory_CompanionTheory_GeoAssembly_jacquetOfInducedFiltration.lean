-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GeoAssembly.jacquetOfInducedFiltration
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T08:16:59.146114+00:00
-- url     : https://prove2.me/submissions/d04d9320-0be8-4495-b589-2785638bb754

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_26.hex_1e.Def_GroundTheory_AutomorphicForms_GeometricLemma
import Definitions.hex_cb.hex_99.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictBlockOrderStatement
import Definitions.hex_f1.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicEqBlockUpperStatement
import Definitions.hex_cc.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviBlockHomeomorphStatement
import Definitions.hex_69.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ParabolicLeviProjectionStatement
import Definitions.hex_c7.hex_01.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ModulusCharacterLeviStatement
import Definitions.hex_29.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleLeviTransportStatement
import Definitions.hex_13.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleDeterminantTwistStatement
import Definitions.hex_a6.hex_95.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetModuleEquivStatement
import Definitions.hex_a3.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationTransportEquivStatement
import Definitions.hex_12.hex_e3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BernsteinZelevinskyGeometricLemmaStatement
import Definitions.hex_9e.hex_64.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PermutationBlockCountsStatement
import Definitions.hex_8c.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DoubleCosetBlockMatrixStatement
import Definitions.hex_37.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPermBlockMatrixStatement
import Definitions.hex_99.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviIntersectionConjugateStatement
import Definitions.hex_75.hex_24.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CellLeviTensorDecompositionStatement
import Definitions.hex_80.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothCompContinuousStatement
import Definitions.hex_05.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InductionReindexEquivStatement
import Definitions.hex_bd.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JacquetOfInducedFiltration
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_7a.hex_87.Thm_Formalism_TwoAdicCyclotomicDecomposition_AdmissibleUnits_inj
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_c5.hex_1e.Thm_GlobalTheory_T_bernstein_zelevinsky_geometric_lemma
import Theorems.hex_ee.hex_24.Thm_GlobalTheory_T_cell_levi_tensor_decomposition
import Theorems.hex_d1.hex_b3.Thm_GlobalTheory_T_double_coset_block_matrix
import Theorems.hex_ca.hex_6e.Thm_GlobalTheory_T_exists_perm_block_matrix
import Theorems.hex_1a.hex_9c.Thm_GlobalTheory_T_exists_strict_block_order
import Theorems.hex_8c.hex_f3.Thm_GlobalTheory_T_filtration_transport_equiv
import Theorems.hex_18.hex_41.Thm_GlobalTheory_T_induction_reindex_equiv
import Theorems.hex_2e.hex_eb.Thm_GlobalTheory_T_isSmooth_comp_continuous
import Theorems.hex_3e.hex_04.Thm_GlobalTheory_T_jac_equiv_jacquetRep_comp_levi_equiv
import Theorems.hex_be.hex_19.Thm_GlobalTheory_T_jacquet_module_equiv
import Theorems.hex_0a.hex_17.Thm_GlobalTheory_T_levi_block_homeomorph
import Theorems.hex_9d.hex_5f.Thm_GlobalTheory_T_levi_intersection_conjugate
import Theorems.hex_5f.hex_50.Thm_GlobalTheory_T_parabolicInd_equiv_levi_transport
import Theorems.hex_2e.hex_7a.Thm_GlobalTheory_T_permutation_block_counts


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory.SmGL
open GroundTheory.Automorphic.Parabolic (levi parabolicInd jacquetRep JacquetModule sqrtModular leviIncl cellLeviSub normInducing unipotentRadical)
open GroundTheory.Automorphic.Iwasawa (blockUpper)
open GroundTheory.Automorphic (permGL indRep)
open DoubleCoset (doubleCoset)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GeoAssembly
set_option maxHeartbeats 1000000
namespace GlobalTheory.CompanionTheory.GeoAssembly
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k], GlobalTheory.SmGL.JacquetOfInducedFiltration k := by
  intro k _ _ _ _ α β n _ _ _ _ _ _ m _ _ m' _ _ e e'
  let N := Fintype.card n
  let ι : n ≃ Fin N := Fintype.equivFin n
  let E := e.trans ι
  let E' := e'.trans ι
  obtain ⟨βF, hβ⟩ := GlobalTheory.T.exists_strict_block_order m E
  obtain ⟨γF, hγ⟩ := GlobalTheory.T.exists_strict_block_order m' E'
  obtain ⟨φ, hφ, -, hφsc⟩ := GlobalTheory.T.levi_block_homeomorph k E βF hβ
  obtain ⟨φ', hφ', -, -⟩ := GlobalTheory.T.levi_block_homeomorph k E' γF hγ
  obtain ⟨K, w, hcov, hfilt⟩ := GlobalTheory.T.bernstein_zelevinsky_geometric_lemma k N βF γF
  let sz : Equiv.Perm (Fin N) → α → β → ℕ := fun v i j =>
    (Finset.univ.filter fun x : Fin N => blk E x = i ∧ blk E' (v.symm x) = j).card
  let toSM : Fin K → SizeMatrix m m' := fun t => ⟨sz (w t), GlobalTheory.T.permutation_block_counts E E' (w t)⟩
  have hsz : ∀ v v' : Equiv.Perm (Fin N), permGL k v' ∈ doubleCoset (permGL k v)
      (blockUpper k N βF : Set (GL (Fin N) k)) (blockUpper k N γF) ↔ sz v = sz v' := by
    intro v v'
    rw [GlobalTheory.T.double_coset_block_matrix k E βF hβ E' γF hγ v v']
    exact ⟨fun h => funext fun i => funext fun j => h i j, fun h i j => congrFun (congrFun h i) j⟩
  have hself : ∀ v : Equiv.Perm (Fin N), permGL k v ∈ doubleCoset (permGL k v)
      (blockUpper k N βF : Set (GL (Fin N) k)) (blockUpper k N γF) := fun v =>
    (hsz v v).2 rfl
  have inj : Function.Injective toSM := by
    intro t t' h
    have h1 : sz (w t) = sz (w t') := congrArg Subtype.val h
    obtain ⟨j, -, huniq⟩ := hcov (permGL k (w t'))
    exact (huniq t ((hsz _ _).2 h1)).trans (huniq t' (hself _)).symm
  have surj : Function.Surjective toSM := by
    intro B
    obtain ⟨v, hv⟩ := GlobalTheory.T.exists_perm_block_matrix E E' B
    obtain ⟨t, ht, -⟩ := hcov (permGL k v)
    refine ⟨t, Subtype.ext ?_⟩
    show sz (w t) = B.1
    rw [(hsz _ _).1 ht]
    exact funext fun i => funext fun j => hv i j
  refine ⟨K, Equiv.ofBijective toSM ⟨inj, surj⟩, ?_⟩
  intro W _ _ ρ hρ
  let σ := ρ.comp φ.symm.toMonoidHom
  have hσ : GroundTheory.Automorphic.IsSmooth σ := GlobalTheory.T.isSmooth_comp_continuous φ.symm.toMonoidHom hφsc ρ hρ
  have hF := hfilt W σ hσ
  obtain ⟨V, hF⟩ := hF
  obtain ⟨hV0, hF⟩ := hF
  obtain ⟨hVK, hF⟩ := hF
  obtain ⟨hVmono, hV, hΨ⟩ := hF
  have e1' := GlobalTheory.T.induction_reindex_equiv k e e' ι ρ
  obtain ⟨e1⟩ := e1'
  have e2' := GlobalTheory.T.jac_equiv_jacquetRep_comp_levi_equiv k E' γF hγ φ' hφ' (V := IndSp E ρ) (parInd E ρ)
  obtain ⟨e2⟩ := e2'
  have e3' := GlobalTheory.T.parabolicInd_equiv_levi_transport k E βF hβ φ hφ ρ
  obtain ⟨e3⟩ := e3'
  have e4' := GlobalTheory.T.jacquet_module_equiv k N γF (V := IndSp E ρ) (parInd E ρ) _ e3
  obtain ⟨e4⟩ := e4'
  have e12 := e1.trans e2
  have e45 := equivComp e4 φ'.toMonoidHom
  have e5 := e12.trans e45
  have hT := GlobalTheory.T.filtration_transport_equiv φ'.toMonoidHom _ _ e5 K _
    (fun j => indRep (cellLeviSub k βF γF (w j)) (normInducing σ γF (w j))) V hV0 hVK hVmono hV hΨ
  obtain ⟨S, hT⟩ := hT
  obtain ⟨hS1, hS2, hS3, hS4⟩ := hT
  refine ⟨S, hS1, hS2, hS3, fun t f g => ?_⟩
  have q1' := hS4 t
  obtain ⟨q1⟩ := q1'
  have c' := GlobalTheory.T.levi_intersection_conjugate k E βF hβ φ hφ E' γF hγ φ' hφ' ρ (w t)
  obtain ⟨f0, g0, c'⟩ := c'
  obtain ⟨q2⟩ := c'
  have q3' := GlobalTheory.T.cell_levi_tensor_decomposition (fun i j => by rw [Fintype.card_fin, Fintype.card_fin]; rfl) f0 g0 f g ρ
  obtain ⟨q3⟩ := q3'
  exact ⟨q1.trans (q2.trans q3)⟩
end GlobalTheory.CompanionTheory.GeoAssembly
