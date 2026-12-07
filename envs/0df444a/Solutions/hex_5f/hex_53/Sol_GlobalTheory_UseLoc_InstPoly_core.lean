-- Prove2me | solution 1 for GlobalTheory.UseLoc.InstPoly.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:03:12.058419+00:00
-- url     : https://prove2.me/submissions/6b151363-fd9c-429e-80ac-29452aa051c3

import Mathlib
import Definitions.hex_ab.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LiftQMk
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ScaleRootsProdIcc
import Theorems.hex_7a.hex_98.Thm_GlobalTheory_UseLoc_InstPoly_charpoly_smul_unit
import Theorems.hex_e5.hex_47.Thm_GlobalTheory_UseLoc_InstPoly_scaleRoots_prod_Icc
import Theorems.hex_4b.hex_ce.Thm_GlobalTheory_UseLoc_InstPoly_natDegree_blk
import Theorems.hex_dc.hex_c7.Thm_GlobalTheory_UseLoc_InstPoly_scale_mem
import Theorems.hex_1a.hex_f0.Thm_GlobalTheory_UseLoc_InstPoly_mod_ideal
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_fa.hex_ee.Thm_Formalism_L2_NG_AlgWt_Iso_symm
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_cb.hex_2a.Thm_Formalism_L2_NG_IsoRep_symm
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_80.hex_7f.Thm_GlobalTheory_NRows_Inputs_lam
import Theorems.hex_e4.hex_8b.Thm_GlobalTheory_Published_DeRhamPotSemistable_coeff
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pass GlobalTheory.Cut GlobalTheory.UseLoc Module Classical
noncomputable section
open GlobalTheory GlobalTheory.UseLoc GlobalTheory.UseLoc.InstPoly
open Polynomial
set_option synthInstance.maxHeartbeats 200000
namespace GlobalTheory.UseLoc.InstPoly
theorem _root_.solution {R O : Type} [CommRing R] [IsDomain R] [Infinite R] [CommRing O] [IsLocalRing O]
    (φ : O →+* R) (lam : R) (hφ : ∀ a ∈ IsLocalRing.maximalIdeal O, lam ∣ φ a) {n r : ℕ}
    (A : Matrix (Fin n) (Fin n) O) (B : Matrix (Fin r) (Fin r) O) (χ : ℕ → O) (t : ℕ)
    (h : (A.map (IsLocalRing.residue O)).charpoly = (B.map (IsLocalRing.residue O)).charpoly *
      ∏ c ∈ Finset.Icc 1 t, (X - C (IsLocalRing.residue O (χ c))))
    (s : R) (hs : IsUnit s) (k : ℕ) :
    ∃ y, ((s • A.map φ).charpoly - (s • B.map φ).charpoly *
      ∏ c ∈ Finset.Icc 1 t, (X - C (s * φ (χ c)))).coeff k = lam * y := by
  have hn : n = r + t := by
    have h1 := congrArg natDegree h
    have h2 := natDegree_blk (B.map (IsLocalRing.residue O)) (fun c => IsLocalRing.residue O (χ c)) t
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at h1
    exact h1.trans h2
  rw [charpoly_smul_unit _ hs, charpoly_smul_unit _ hs, ← scaleRoots_prod_Icc (fun c => φ (χ c)) s,
    ← mul_scaleRoots_of_noZeroDivisors]
  have hdeg : (A.map φ).charpoly.natDegree =
      ((B.map φ).charpoly * ∏ c ∈ Finset.Icc 1 t, (X - C (φ (χ c)))).natDegree := by
    rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, hn]
    exact (natDegree_blk (B.map φ) (fun c => φ (χ c)) t).symm
  have hmem := scale_mem (Ideal.span {lam}) _ _ hdeg s
    (mod_ideal φ (Ideal.span {lam}) (fun a ha => Ideal.mem_span_singleton.2 (hφ a ha)) A B χ t h) k
  obtain ⟨y, hy⟩ := Ideal.mem_span_singleton'.1 hmem
  exact ⟨y, by rw [← hy, mul_comm]⟩
end GlobalTheory.UseLoc.InstPoly
