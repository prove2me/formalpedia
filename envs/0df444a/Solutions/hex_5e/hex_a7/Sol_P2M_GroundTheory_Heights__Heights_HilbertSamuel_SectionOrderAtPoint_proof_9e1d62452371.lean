-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_proof_9e1d62452371
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:07:09.605991+00:00
-- url     : https://prove2.me/submissions/d5f71d77-d7a1-46a6-a14e-26a21c72dbe6

import Mathlib
import Definitions.hex_87.hex_7f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionOrderAtPoint
import Definitions.hex_a8.hex_ee.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PLocalRep
import Definitions.hex_b2.hex_d3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals_MemMCoordIdealOfAevalEqZero
import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_33.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionOrderAtPoint
import Theorems.hex_4b.hex_0b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_locLen_le_of_rel_43ab9390cc95
import Theorems.hex_91.hex_21.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_mem_of_rel_485bc2d573ca
import Theorems.hex_f6.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionOrderAtPoint_exists_rel_09a8bbb3f88f
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_7a.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_X_a3004688179a
import Theorems.hex_c1.hex_c4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_chartMono_3e4635141f83
import Theorems.hex_0b.hex_ed.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_LocalRep_isMultiHomog_mul_3515ad386550
import Theorems.hex_a5.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isMultiHomog_X_ea0bbc06efc1
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_21.hex_41.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isMultiHomog_mul_0d39b8f19b1f
import Theorems.hex_07.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_mem_mCoordIdeal_of_aeval_eq_zero_09693c41a4b2
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_2f.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_eq_of_le_of_mem_minimalPrimes
import Theorems.hex_62.hex_93.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_locLen_mul
import Theorems.hex_42.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_locLen_ne_top
import Theorems.hex_7c.hex_3c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_locLen_quot_eq_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SectionOrderAtPoint
theorem _root_.solution : SectionOrderAtPoint.Statement := by
  intro K _ ι _ Ω _ y a τ s W G H dg dh hW hyW hs hG hH hdeg heval hGW hHW V hV
  classical
  have hWp : W.IsPrime := hW.2.1.1
  obtain ⟨hVmin, hVrel⟩ := hV
  have hVp : V.IsPrime := hVmin.1.1
  have hWV : W ≤ V := le_sup_left.trans hVmin.1.2
  have hHV : H ∈ V := hVmin.1.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self H))
  choose c hc using hVrel
  have hyc : ∀ k, y ⟨k, c k⟩ ≠ 0 := by
    intro k h0
    refine hc k (hWV (hyW ?_))
    exact LowerBoundFree.mem_mCoordIdeal_of_aeval_eq_zero y (LocalRep.isMultiHomog_X k (c k))
      (by simp [h0])
  have hmono : ∀ f : K → ℕ, (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ f k) ∉ V := by
    intro f h
    obtain ⟨k, -, hk⟩ := (hVp.prod_mem_iff).mp h
    exact hc k (hVp.mem_of_pow_mem _ hk)
  set ep : K → ℕ := fun k => ((τ : ℤ) * a k).toNat
  set em : K → ℕ := fun k => (-((τ : ℤ) * a k)).toNat
  have hdeg' : em + dg = ep + dh := by
    funext k
    have := hdeg k
    simp only [Pi.add_apply, ep, em]
    omega
  set A : MRing ι := (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ em k) * G
  set B : MRing ι := (∏ k, (X ⟨k, c k⟩ : MRing ι) ^ ep k) * H
  have hA : IsMultiHomog A (em + dg) :=
    LocalRep.isMultiHomog_mul (LocalRep.isMultiHomog_chartMono c em) hG
  have hB : IsMultiHomog B (em + dg) :=
    hdeg' ▸ LocalRep.isMultiHomog_mul (LocalRep.isMultiHomog_chartMono c ep) hH
  set t := s * ∏ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * a k))
  have ht : IsIntegral (chartRingZ y c) t := hs c hyc
  have hexp : ∀ k, y ⟨k, c k⟩ ^ (-((τ : ℤ) * a k)) * y ⟨k, c k⟩ ^ ep k = y ⟨k, c k⟩ ^ em k := by
    intro k
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (hyc k)]
    congr 1
    simp only [ep, em]
    omega
  have htB : t * aeval y B = aeval y A := by
    simp only [t, A, B, map_mul, map_prod, map_pow, aeval_X, heval]
    rw [show ∀ u v x : Ω, s * u * (v * x) = (u * v) * (s * x) by intros; ring,
      ← Finset.prod_mul_distrib, Finset.prod_congr rfl fun k _ => hexp k]
  obtain ⟨N, n, c', hQ⟩ := SectionOrderAtPoint.exists_rel y c hyc ht hA hB htB
  have hQW := hyW hQ
  have hAW : A ∉ W := fun h => (hWp.mem_or_mem h).elim (fun h => hmono em (hWV h)) hGW
  have hBW : B ∉ W := fun h => (hWp.mem_or_mem h).elim (fun h => hmono ep (hWV h)) hHW
  have hBV : B ∈ V := V.mul_mem_left _ hHV
  have hAV : A ∈ V := SectionOrderAtPoint.mem_of_rel hVp hBV (hmono N) c' (hWV hQW)
  have hGV : G ∈ V := (hVp.mem_or_mem hAV).resolve_left (hmono em)
  have hVG : V ∈ (W ⊔ Ideal.span {G}).minimalPrimes := by
    refine ⟨⟨hVp, sup_le hWV ((Ideal.span_singleton_le_iff_mem _).mpr hGV)⟩, fun Q hQ hQV => ?_⟩
    exact (eq_of_le_of_mem_minimalPrimes hWp hVmin hQ.1 (le_sup_left.trans hQ.2)
      (hQ.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self G))) hGW hQV).ge
  refine ⟨⟨hVG, fun k => ⟨c k, hc k⟩⟩, ?_⟩
  let pV : PrimeSpectrum (MRing ι) := ⟨V, hVp⟩
  have hHfin : locLen (MRing ι ⧸ (W ⊔ Ideal.span {H})) pV ≠ ⊤ := locLen_ne_top hVmin
  have hGfin : locLen (MRing ι ⧸ (W ⊔ Ideal.span {G})) pV ≠ ⊤ := locLen_ne_top hVG
  have eA : locLen (MRing ι ⧸ (W ⊔ Ideal.span {A})) pV =
      locLen (MRing ι ⧸ (W ⊔ Ideal.span {G})) pV := by
    rw [locLen_mul hWp (fun h => hmono em (hWV h)) G, locLen_quot_eq_zero pV (hmono em), add_zero]
  have eB : locLen (MRing ι ⧸ (W ⊔ Ideal.span {B})) pV =
      locLen (MRing ι ⧸ (W ⊔ Ideal.span {H})) pV := by
    rw [locLen_mul hWp (fun h => hmono ep (hWV h)) H, locLen_quot_eq_zero pV (hmono ep), add_zero]
  have key := SectionOrderAtPoint.locLen_le_of_rel hWp hAW hBW pV hWV (hmono N) c' hQW
    (eB ▸ hHfin)
  rw [eA, eB] at key
  have := ENat.toNat_le_toNat key hGfin
  simpa [multAt, hVp, locLen] using this
end SectionOrderAtPoint
end GroundTheory.Heights₂.Heights.HilbertSamuel
