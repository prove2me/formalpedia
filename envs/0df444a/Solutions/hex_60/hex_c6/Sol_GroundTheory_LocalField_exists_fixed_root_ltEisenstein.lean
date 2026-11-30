-- Prove2me | solution 1 for GroundTheory.LocalField.exists_fixed_root_ltEisenstein
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:33:51.696327+00:00
-- url     : https://prove2.me/submissions/45d41477-dcbb-4a3a-8b25-39f88e43f314

import Mathlib
import Definitions.hex_ff.hex_35.Def_GroundTheory_LocalFields_LubinTateReciprocity_TwistedPoint
import Definitions.hex_82.hex_ae.Def_GroundTheory_LocalFields_CompletedUnramified
import Definitions.hex_94.hex_bb.Def_GroundTheory_LocalFields_LubinTateTower
import Definitions.hex_40.hex_6f.Def_GroundTheory_LocalFields_UnramifiedExistence
import Definitions.hex_96.hex_ae.Def_GroundTheory_PowerSubgroups_CountableNeighbourhoods_DescentPowerSubgroups
import Definitions.hex_3b.hex_bf.Def_GroundTheory_LocalFields_LubinTateReciprocity_Descent
import Theorems.hex_cc.hex_e7.Thm_GroundTheory_LocalField_psEval_eq_aeval_of_sub_mem
import Theorems.hex_80.hex_9d.Thm_GroundTheory_LocalField_exists_sub_coe_mem_span_ltEisenstein
import Theorems.hex_29.hex_79.Thm_GroundTheory_LocalField_ltEisenstein_dvd_of_aeval_eq_zero
import Theorems.hex_47.hex_12.Thm_GroundTheory_LocalField_pow_apply_eq_psEval
import Theorems.hex_ee.hex_f9.Thm_GroundTheory_LocalField_exists_pow_apply_eq_self
import Theorems.hex_8a.hex_cd.Thm_GroundTheory_LocalField_map_sub_coe_mem_span
import Theorems.hex_09.hex_1c.Thm_GroundTheory_LocalField_adjoinRoot_ringHom_ext
import Theorems.hex_52.hex_2f.Thm_GroundTheory_LocalField_apply_coe_eq_frobenius
import Theorems.hex_75.hex_0f.Thm_GroundTheory_LocalField_exists_integerToCompleted_eq_of_iterate
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_LocalField_adjoinRoot_map_mk
import Theorems.hex_79.hex_64.Thm_GroundTheory_LocalField_adjoinRoot_map_injective
import Theorems.hex_86.hex_a0.Thm_GroundTheory_LocalField_exists_adjoinRoot_twist
import Theorems.hex_d4.hex_b4.Thm_GroundTheory_LocalField_exists_adjoinRoot_lift
import Theorems.hex_d5.hex_f3.Thm_GroundTheory_LocalField_exists_adjoinRoot_map_eq
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_42.hex_33.Thm_GroundTheory_LocalField_FormalGroup_ltEisenstein_monic
import Theorems.hex_f5.hex_8e.Thm_GroundTheory_LocalField_FormalGroup_valuation_lt_one_of_aeval_ltPolyIter_eq_zero
import Theorems.hex_f8.hex_4e.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_ramificationIndex_eq_one
import Theorems.hex_57.hex_73.Thm_GroundTheory_LocalField_completedFrobenius_integerToCompleted
import Theorems.hex_90.hex_00.Thm_GroundTheory_LocalField_existsUnique_isUnramifiedSubextension
import Theorems.hex_4e.hex_ff.Thm_GroundTheory_LocalField_exists_twistFrob_fixed_root
import Theorems.hex_65.hex_67.Thm_GroundTheory_LocalField_integerToCompleted_injective
import Theorems.hex_a4.hex_a7.Thm_GroundTheory_LocalField_repr_twistFrob_iterate
import Theorems.hex_82.hex_ae.Thm_GroundTheory_LocalField_rootEval_X
import Theorems.hex_c4.hex_a2.Thm_GroundTheory_LocalField_rootEval_coe
import Theorems.hex_50.hex_a3.Thm_GroundTheory_LocalField_rootEval_eq_rootEval_iff
import Theorems.hex_b2.hex_e4.Thm_GroundTheory_LocalField_twistFrob_iterate_root
import Theorems.hex_39.hex_e0.Thm_GroundTheory_LocalField_twistFrob_of
import Theorems.hex_d3.hex_28.Thm_GroundTheory_LocalField_twistFrob_root
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.rootEval_X



set_option autoImplicit false
noncomputable section
open PowerSeries IsLocalRing ValuativeRel GroundTheory.LocalField.FormalGroup
open scoped Topology
open GroundTheory GroundTheory.LocalField
variable {R : Type*} [CommRing R]
variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  {Ω : Type*} [Field Ω] [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω]
  [Algebra K Ω] [ValuativeExtension K Ω] [Algebra.IsAlgebraic K Ω] [HasUnramifiedRoots K Ω]
  [IsGalois K Ω] [IsSepClosed Ω]
  {π : 𝒪[K]} (hπ : Irreducible π) (u : 𝒪[K]ˣ) (m : ℕ)
set_option maxHeartbeats 1000000
include hπ
namespace GroundTheory.LocalField
theorem _root_.solution (σ : Ω ≃ₐ[K] Ω)
    (hσ : unramifiedDegree K Ω σ = Multiplicative.ofAdd 1) {l : Ω}
    (hl : Polynomial.aeval l ((ltEisenstein π m).map (algebraMap 𝒪[K] K)) = 0)
    (hσl : σ l = psEval (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π)
      ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K])).toPowerSeries fun _ => l) :
    ∃ x : Ω, Polynomial.aeval x ((ltEisenstein ((u : 𝒪[K]) * π) m).map (algebraMap 𝒪[K] K)) = 0 ∧
      σ x = x ∧ ∀ τ : Ω ≃ₐ[K] Ω, (∀ y ∈ maximalUnramifiedExtension K Ω, τ y = y) → τ l = l →
        τ x = x := by
  classical
  have hPmon : (ltEisenstein π m).Monic := (ltEisenstein_monic π m).1

  have hlv : valuation Ω l < 1 := by
    refine valuation_lt_one_of_aeval_ltPolyIter_eq_zero hπ (m + 1) ?_
    rw [ltPolyIter_succ_eq_mul, Polynomial.map_mul, map_mul, hl, mul_zero]

  obtain ⟨h, hh⟩ := exists_sub_coe_mem_span_ltEisenstein hπ m
    (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π) ((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K])).toPowerSeries
  have hσl' : σ l = Polynomial.aeval l (h.map (algebraMap 𝒪[K] K)) :=
    hσl.trans (psEval_eq_aeval_of_sub_mem hh hlv hl)

  obtain ⟨N, hN0, hNl⟩ := exists_pow_apply_eq_self σ ((hPmon.map (algebraMap 𝒪[K] K)).ne_zero) hl
  obtain ⟨hN', hhN'⟩ := exists_sub_coe_mem_span_ltEisenstein hπ m
    (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π) (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ N)).toPowerSeries
  have haevalN : Polynomial.aeval l (hN'.map (algebraMap 𝒪[K] K)) = l := by
    rw [← psEval_eq_aeval_of_sub_mem hhN' hlv hl, ← pow_apply_eq_psEval hπ σ _ hlv hσl N, hNl]
  have hdvdN : (ltEisenstein π m) ∣ hN' - Polynomial.X := by
    refine ltEisenstein_dvd_of_aeval_eq_zero hπ m hl ?_
    rw [Polynomial.map_sub, Polynomial.map_X, map_sub, haevalN, Polynomial.aeval_X, sub_self]
  have hGN : (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π) (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ N)).toPowerSeries -
      ((Polynomial.X : Polynomial 𝒪[K]) : 𝒪[K]⟦X⟧) ∈ Ideal.span {((ltEisenstein π m) : 𝒪[K]⟦X⟧)} := by
    obtain ⟨q, hq⟩ := hdvdN
    have e : (lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π) (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ N)).toPowerSeries -
        ((Polynomial.X : Polynomial 𝒪[K]) : 𝒪[K]⟦X⟧) =
        ((lubinTateHom hπ (isLubinTateSeries_ltPoly π) (isLubinTateSeries_ltPoly π) (((u⁻¹ : 𝒪[K]ˣ) : 𝒪[K]) ^ N)).toPowerSeries - (hN' : 𝒪[K]⟦X⟧)) +
          ((ltEisenstein π m) : 𝒪[K]⟦X⟧) * (q : 𝒪[K]⟦X⟧) := by
      rw [← Polynomial.coe_mul, ← hq, Polynomial.coe_sub]
      ring
    rw [e]
    exact add_mem hhN' (Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _))

  have hunr := map_maximalIdeal_completedUnramifiedIntegers K Ω
  obtain ⟨z, hzfix, hzroot⟩ := exists_twistFrob_fixed_root hπ hunr m
    (completedFrobenius K Ω).toAlgHom residue_completedFrobenius u
  set T := twistFrob hπ hunr m (completedFrobenius K Ω).toAlgHom u with hT
  have hP := isDistinguishedAt_ltEisB hπ hunr m
  have hTN : T^[N] (AdjoinRoot.root (ltEisB π (CompletedUnramifiedIntegers K Ω) m)) =
      AdjoinRoot.root (ltEisB π (CompletedUnramifiedIntegers K Ω) m) := by
    rw [hT, twistFrob_iterate_root, ← rootEval_X hP, rootEval_eq_rootEval_iff]
    have := map_sub_coe_mem_span (B := CompletedUnramifiedIntegers K Ω) hGN
    rwa [Polynomial.map_X, Polynomial.coe_X] at this

  have hzN : T^[N] z = z := Function.iterate_fixed hzfix N
  obtain ⟨L, ⟨hL, hLN⟩, -⟩ := existsUnique_isUnramifiedSubextension (K := K) (Ksep := Ω) hN0.ne'
  have := hL.1
  have hcoord : ∀ i, ∃ d : 𝒪[L], integerToCompleted K Ω hL.le_maximalUnramifiedExtension d =
      (AdjoinRoot.powerBasis' (monic_ltEisB π (CompletedUnramifiedIntegers K Ω) m)).basis.repr z i :=
      fun i => by
    refine exists_integerToCompleted_eq_of_iterate hL ?_
    rw [hLN]
    have := repr_twistFrob_iterate hπ hunr m (completedFrobenius K Ω).toAlgHom u hTN z i
    rw [← hT, hzN] at this
    exact this.symm
  choose d hd using hcoord

  have hPLmap : ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L])).map
      (integerToCompleted K Ω hL.le_maximalUnramifiedExtension : 𝒪[L] →+* _) =
      ltEisB π (CompletedUnramifiedIntegers K Ω) m := by
    rw [Polynomial.map_map, AlgHom.comp_algebraMap]
  have hdvd : ltEisB π (CompletedUnramifiedIntegers K Ω) m ∣ ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L])).map
      (integerToCompleted K Ω hL.le_maximalUnramifiedExtension : 𝒪[L] →+* _) := hPLmap ▸ dvd_rfl
  have hιinj : Function.Injective
      (integerToCompleted K Ω hL.le_maximalUnramifiedExtension : 𝒪[L] →+* CompletedUnramifiedIntegers K Ω) :=
    integerToCompleted_injective _
  have hinj := adjoinRoot_map_injective hιinj (hPmon.map (algebraMap 𝒪[K] 𝒪[L])) hdvd hPLmap
  obtain ⟨y, hy⟩ := exists_adjoinRoot_map_eq
    (integerToCompleted K Ω hL.le_maximalUnramifiedExtension : 𝒪[L] →+* CompletedUnramifiedIntegers K Ω)
    ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L])) hdvd (monic_ltEisB π (CompletedUnramifiedIntegers K Ω) m) z d hd
  generalize hiM : AdjoinRoot.map
    (integerToCompleted K Ω hL.le_maximalUnramifiedExtension : 𝒪[L] →+* CompletedUnramifiedIntegers K Ω)
    ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L])) (ltEisB π (CompletedUnramifiedIntegers K Ω) m) hdvd = iM at hinj hy
  have hiMof : ∀ c : 𝒪[L], iM (AdjoinRoot.of _ c) = AdjoinRoot.of _
      (integerToCompleted K Ω hL.le_maximalUnramifiedExtension c) := fun c => by
    rw [← hiM, AdjoinRoot.map_of]
    rfl
  have hiMroot : iM (AdjoinRoot.root _) = AdjoinRoot.root _ := by
    rw [← hiM, AdjoinRoot.map_root]
  have hiMmk : ∀ g : Polynomial 𝒪[L], iM (AdjoinRoot.mk _ g) = AdjoinRoot.mk _
      (g.map (integerToCompleted K Ω hL.le_maximalUnramifiedExtension : 𝒪[L] →+* _)) := fun g => by
    rw [← hiM, adjoinRoot_map_mk]

  have hPcomp : (ltEisenstein π m) ∣ (ltEisenstein π m).comp h := by
    refine ltEisenstein_dvd_of_aeval_eq_zero hπ m hl ?_
    rw [Polynomial.map_comp, Polynomial.aeval_comp, ← hσl']
    have e := Polynomial.aeval_algHom_apply (σ : Ω →ₐ[K] Ω) l ((ltEisenstein π m).map (algebraMap 𝒪[K] K))
    change Polynomial.aeval (σ l) _ = 0
    rw [show ((σ : Ω →ₐ[K] Ω) l) = σ l from rfl] at e
    rw [e, hl, map_zero]
  have hfrPL : ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L])).map
      (integerAlgEquiv K L (frobenius K L hL.ramificationIndex_eq_one)).toAlgHom.toRingHom =
      (ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L]) := by
    rw [Polynomial.map_map]
    congr 1
    exact RingHom.ext fun c => (integerAlgEquiv K L (frobenius K L hL.ramificationIndex_eq_one)).commutes c
  have hPcompL : (ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L]) ∣
      ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L])).comp (h.map (algebraMap 𝒪[K] 𝒪[L])) := by
    rw [← Polynomial.map_comp (f := algebraMap 𝒪[K] 𝒪[L])]
    exact Polynomial.map_dvd _ hPcomp
  obtain ⟨σL, hσLof, hσLroot⟩ := exists_adjoinRoot_twist ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L]))
    (integerAlgEquiv K L (frobenius K L hL.ramificationIndex_eq_one)).toAlgHom.toRingHom hfrPL
    (h.map (algebraMap 𝒪[K] 𝒪[L])) hPcompL

  have hφι : ∀ c : 𝒪[L], (completedFrobenius K Ω).toAlgHom
      (integerToCompleted K Ω hL.le_maximalUnramifiedExtension c) =
      integerToCompleted K Ω hL.le_maximalUnramifiedExtension
        ((integerAlgEquiv K L (frobenius K L hL.ramificationIndex_eq_one)).toAlgHom.toRingHom c) :=
    fun c => completedFrobenius_integerToCompleted hL c
  have hsq1 : iM.comp σL = T.comp iM := by
    refine adjoinRoot_ringHom_ext (fun c => ?_) ?_
    · change iM (σL _) = T (iM _)
      rw [hσLof, hiMof, hiMof, hT, twistFrob_of, hφι]
    · change iM (σL _) = T (iM _)
      rw [hσLroot, hiMmk, hiMroot, hT, twistFrob_root,
        Polynomial.map_map, AlgHom.comp_algebraMap, ← rootEval_coe hP]
      exact ((rootEval_eq_rootEval_iff hP _ _).mpr (map_sub_coe_mem_span hh)).symm

  have hσLy : σL y = y := by
    apply hinj
    change (iM.comp σL) y = iM y
    rw [hsq1]
    change T (iM y) = iM y
    rw [hy, hzfix]

  have hiMofc : iM.comp (AdjoinRoot.of ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L]))) =
      (AdjoinRoot.of (ltEisB π (CompletedUnramifiedIntegers K Ω) m)).comp
        (integerToCompleted K Ω hL.le_maximalUnramifiedExtension : 𝒪[L] →+* _) :=
    RingHom.ext hiMof
  have hy' : Polynomial.eval₂ (AdjoinRoot.of ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L]))) y
      ((ltEisenstein ((u : 𝒪[K]) * π) m).map (algebraMap 𝒪[K] 𝒪[L])) = 0 := by
    apply hinj
    rw [map_zero, Polynomial.hom_eval₂, hiMofc, hy, ← Polynomial.eval₂_map, Polynomial.map_map,
      AlgHom.comp_algebraMap]
    exact hzroot

  have hjc : ((algebraMap L Ω).comp (algebraMap 𝒪[L] L)).comp (algebraMap 𝒪[K] 𝒪[L]) =
      (algebraMap K Ω).comp (algebraMap 𝒪[K] K) := by
    refine RingHom.ext fun c => ?_
    change algebraMap L Ω (algebraMap K L (c : K)) = algebraMap K Ω (c : K)
    exact (IsScalarTower.algebraMap_apply K L Ω (c : K)).symm
  obtain ⟨j, hjof, hjroot, hjmk⟩ := exists_adjoinRoot_lift
    ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L])) ((algebraMap L Ω).comp (algebraMap 𝒪[L] L)) l
    (by rw [Polynomial.eval₂_map, hjc, ← Polynomial.eval₂_map]; exact hl)
  have hjc' : j.comp (AdjoinRoot.of ((ltEisenstein π m).map (algebraMap 𝒪[K] 𝒪[L]))) =
      (algebraMap L Ω).comp (algebraMap 𝒪[L] L) := RingHom.ext hjof

  have hsq2 : (σ : Ω →+* Ω).comp j = j.comp σL := by
    refine adjoinRoot_ringHom_ext (fun c => ?_) ?_
    · change σ (j _) = j (σL _)
      rw [hσLof, hjof, hjof]
      change σ ((c : L) : Ω) = (((integerAlgEquiv K L (frobenius K L hL.ramificationIndex_eq_one) c :
        𝒪[L]) : L) : Ω)
      rw [coe_integerAlgEquiv_apply]
      exact apply_coe_eq_frobenius σ hσ hL (c : L)
    · change σ (j _) = j (σL _)
      rw [hσLroot, hjmk, hjroot, hσl', Polynomial.eval₂_map, hjc, ← Polynomial.eval₂_map]
      rfl
  refine ⟨j y, ?_, ?_, ?_⟩
  · change Polynomial.eval₂ (algebraMap K Ω) (j y)
      ((ltEisenstein ((u : 𝒪[K]) * π) m).map (algebraMap 𝒪[K] K)) = 0
    rw [Polynomial.eval₂_map, ← hjc, ← Polynomial.eval₂_map, ← hjc', ← Polynomial.hom_eval₂, hy',
      map_zero]
  · change ((σ : Ω →+* Ω).comp j) y = j y
    rw [hsq2]
    change j (σL y) = j y
    rw [hσLy]
  · intro τ hτ hτl
    have hτj : (τ : Ω →+* Ω).comp j = j := by
      refine adjoinRoot_ringHom_ext (fun c => ?_) ?_
      · change τ (j _) = j _
        rw [hjof]
        exact hτ _ (hL.le_maximalUnramifiedExtension (c : L).2)
      · change τ (j _) = j _
        rw [hjroot]
        exact hτl
    change ((τ : Ω →+* Ω).comp j) y = j y
    rw [hτj]
end GroundTheory.LocalField
