-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_full_34f05d497a92
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T08:11:48.159839+00:00
-- url     : https://prove2.me/submissions/04323dfc-64be-4483-b300-c530aa2089e5

import Mathlib
import Definitions.hex_04.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_Imports
import Definitions.hex_33.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_HeightsOfSets_PCurveDivVertical
import Theorems.hex_c4.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_proj_apply_0a7cf4c3995d
import Theorems.hex_8d.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_proj_empty_70f1adaceec4
import Theorems.hex_fe.hex_e6.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_proj_proj_218dfd89dfeb
import Theorems.hex_fb.hex_ca.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_proj_univ_10c83e0b260e
import Theorems.hex_61.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_proj_X_of_mem_26186579d464
import Theorems.hex_c6.hex_32.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_proj_X_of_notMem_4cb09dadb7e5
import Theorems.hex_cd.hex_c5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_isHomogeneous_sup_a11a066662f4
import Theorems.hex_22.hex_af.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_HeightsSet_CurveDivVertical_isHomogeneous_of_mem_minimalPrimes_d77069b477f7

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
open CurveDivVertical
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
namespace CurveDivVertical
theorem _root_.solution : CurveDivVertical.Statement := by
  classical
  intro K _ ι _ W s a hW hs hsW V hV hhor
  obtain ⟨_, ⟨hWp, hWh, -⟩, -, hdim⟩ := hW
  obtain ⟨hVmin', hVrel⟩ := hV
  have hVmin : Minimal (fun q : Ideal (MRing ι) ↦ q.IsPrime ∧ W ⊔ Ideal.span {s} ≤ q) V := hVmin'
  have hVp : V.IsPrime := hVmin.prop.1
  have hWV : W ≤ V := le_trans le_sup_left hVmin.prop.2
  have hsV : s ∈ V := hVmin.prop.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self s))

  have hproj : ∀ (T : Finset K) f, f ∈ V → proj T f ∈ V := by
    intro T f hf
    rw [proj_apply]
    exact weightedHomogeneousComponent_mem_of_mem ℤ (wt T)
      (isHomogeneous_of_mem_minimalPrimes T (isHomogeneous_sup T hWh hs) hVmin') hf 0

  let Z := PrimeSpectrum.zeroLocus (R := MRing ι) (W : Set (MRing ι))
  let pt : (I : Ideal (MRing ι)) → I.IsPrime → W ≤ I → Z := fun I hI hWI ↦
    ⟨⟨I, hI⟩, (PrimeSpectrum.mem_zeroLocus _ _).mpr hWI⟩
  have pt_lt : ∀ (I J : Ideal (MRing ι)) hI hJ hWI hWJ, I < J → pt I hI hWI < pt J hJ hWJ :=
    fun _ _ _ _ _ _ h ↦ h
  have hPp : ∀ T : Finset K, (V.comap (proj T)).IsPrime := fun T ↦ hVp.comap _
  have hVP : ∀ T : Finset K, V ≤ V.comap (proj T) := fun T f hf ↦ hproj T f hf
  let P : Finset K → Z := fun T ↦ pt _ (hPp T) (hWV.trans (hVP T))

  have hstep : ∀ (T : Finset K) (k : K), k ∉ T → P T < P (insert k T) := by
    intro T k hk
    suffices key : V.comap (proj T) < V.comap (proj (insert k T)) from
      pt_lt _ _ (hPp T) (hPp _) (hWV.trans (hVP T)) (hWV.trans (hVP _)) key
    refine lt_of_le_of_ne (fun f hf ↦ ?_) fun h ↦ ?_
    · change proj _ f ∈ V
      rw [← proj_proj (Finset.subset_insert k T)]
      exact hproj _ _ hf
    · obtain ⟨i, hi⟩ := hVrel k
      have h1 : (X ⟨k, i⟩ : MRing ι) ∈ V.comap (proj (insert k T)) := by
        change proj _ _ ∈ V
        rw [proj_X_of_mem (Finset.mem_insert_self k T)]
        exact V.zero_mem
      rw [← h] at h1
      change proj _ _ ∈ V at h1
      rw [proj_X_of_notMem hk] at h1
      exact hi h1
  have hbot : pt W hWp le_rfl < P ∅ := by
    suffices key : W < V.comap (proj ∅) from
      pt_lt _ _ hWp (hPp ∅) le_rfl (hWV.trans (hVP ∅)) key
    refine lt_of_le_of_ne (hWV.trans (hVP ∅)) fun h ↦ hsW ?_
    rw [h]
    change proj ∅ s ∈ V
    rw [proj_empty]
    exact hsV
  have hchain : ∀ T : Finset K, ∃ l : LTSeries Z, l.last = P T ∧ l.length = T.card + 1 := by
    intro T
    induction T using Finset.induction_on with
    | empty => exact ⟨(RelSeries.singleton _ (pt W hWp le_rfl)).snoc (P ∅) hbot, RelSeries.last_snoc _ _ _, rfl⟩
    | insert k T hk ih =>
      obtain ⟨l, hl, hlen⟩ := ih
      refine ⟨l.snoc (P (insert k T)) (hl ▸ hstep T k hk), RelSeries.last_snoc _ _ _, ?_⟩
      show l.length + 1 = _
      rw [hlen, Finset.card_insert_of_notMem hk]

  have hQp : (Ideal.comap (constantCoeff : MRing ι →+* ℤ) (Ideal.span {(2 : ℤ)})).IsPrime :=
    ((Ideal.span_singleton_prime two_ne_zero).mpr Int.prime_two).comap _
  have hPQ : V.comap (proj Finset.univ) <
      Ideal.comap (constantCoeff : MRing ι →+* ℤ) (Ideal.span {(2 : ℤ)}) := by
    have hc : ∀ c : ℤ, C c ∈ V → c = 0 := fun c hc ↦ by
      have : c ∈ V.comap (C : ℤ →+* MRing ι) := hc
      rw [hhor] at this
      exact this
    refine lt_of_le_of_ne (fun f hf ↦ ?_) fun h ↦ ?_
    · change proj _ f ∈ V at hf
      rw [proj_univ] at hf
      rw [Ideal.mem_comap, hc _ hf]
      exact Ideal.zero_mem _
    · have h2 : (C 2 : MRing ι) ∈ Ideal.comap (constantCoeff : MRing ι →+* ℤ)
          (Ideal.span {(2 : ℤ)}) := by
        rw [Ideal.mem_comap, constantCoeff_C]
        exact Ideal.mem_span_singleton_self 2
      rw [← h] at h2
      change proj _ _ ∈ V at h2
      rw [proj_univ, constantCoeff_C] at h2
      exact two_ne_zero (hc 2 h2)
  let Q : Z := pt _ hQp ((hWV.trans (hVP Finset.univ)).trans hPQ.le)
  obtain ⟨l, hl, hlen⟩ := hchain Finset.univ
  have hlen' := Order.LTSeries.length_le_krullDim (l.snoc Q (by
    rw [hl]
    exact pt_lt _ _ (hPp _) hQp (hWV.trans (hVP _)) ((hWV.trans (hVP Finset.univ)).trans hPQ.le) hPQ))
  change ((l.length + 1 : ℕ) : WithBot ℕ∞) ≤ _ at hlen'
  rw [hlen, Finset.card_univ, ← ringKrullDim_quotient, hdim] at hlen'
  have : Fintype.card K + 1 + 1 ≤ 1 + Fintype.card K := by exact_mod_cast hlen'
  omega
end CurveDivVertical
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.HeightsSet
