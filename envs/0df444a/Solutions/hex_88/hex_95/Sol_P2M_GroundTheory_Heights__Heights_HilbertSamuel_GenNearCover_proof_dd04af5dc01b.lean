-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_proof_dd04af5dc01b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:40:45.253132+00:00
-- url     : https://prove2.me/submissions/379a8890-17d8-470c-99a3-f42c69237504

import Mathlib
import Definitions.hex_06.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGenNearCover
import Definitions.hex_6a.hex_3f.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsGradedSubmodules
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_03.hex_f1.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGenNearCover
import Theorems.hex_da.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isWeightedHomogeneous_iff_9b8ca56eb27f
import Theorems.hex_ad.hex_25.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_component_mul_0373f2950594
import Theorems.hex_87.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_component_mem_dabefc8cccf1
import Theorems.hex_48.hex_97.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isMultiHomogIdeal_of_mem_minimalPrimes_f6f94f175699
import Theorems.hex_91.hex_24.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_cellProd_mem_24edd1d170cd
import Theorems.hex_65.hex_5e.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_cellProd_isWeightedHomogeneous_cbe0ebef3140
import Theorems.hex_9f.hex_65.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_isRelevant_of_cellProd_notMem_eca7f8387ab1
import Theorems.hex_22.hex_cc.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_exists_isClosedMultiPt_ge_c896caaaa1f7
import Theorems.hex_2b.hex_f4.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenNearCover_smul_eq_zero_of_mem_annihilator_d18b274a89e3
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GenNearCover
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace GenNearCover
theorem _root_.solution (hG : GradedSubmodules.Statement) : GenNearCover.Statement := by
  intro S _ K _ _ ι _ _ V M _ _ _ _ 𝓜 deg hS hgr hV hP
  classical
  have := hS
  let Pt := {P : Ideal (MRingOver S ι) // IsClosedMultiPt P ∧ V ≤ P}
  choose F δ c₀ hFδ hFP hgen using fun P : Pt => hP P.1 P.2.1 P.2.2
  have hA : IsMultiHomogIdeal (Module.annihilator (MRingOver S ι) M) := (hG S K ι M 𝓜 hgr).1
  have hJ : IsMultiHomogIdeal (Module.annihilator (MRingOver S ι) M ⊔ Ideal.span (Set.range F)) := by
    obtain ⟨SA, hSA, hSAe⟩ := id hA
    refine ⟨SA ∪ Set.range F, ?_, ?_⟩
    · rintro f (hf | ⟨P, rfl⟩)
      · exact hSA f hf
      · exact ⟨δ P, hFδ P⟩
    · rw [Ideal.span_union, ← hSAe]

  have key : ∀ I : KH.Cell K ι 0, ∃ T : Finset Pt, cellProd S I.1 ∈
      (Module.annihilator (MRingOver S ι) M ⊔ Ideal.span (Set.range fun P : T => F P.1)).radical := by
    intro I
    have hrad : cellProd S I.1 ∈ (Module.annihilator (MRingOver S ι) M ⊔ Ideal.span (Set.range F)).radical := by
      rw [← Ideal.sInf_minimalPrimes, Submodule.mem_sInf]
      intro W hW
      by_contra hX
      have hWm : IsMultiProjPrime W :=
        ⟨hW.1.1, isMultiHomogIdeal_of_mem_minimalPrimes hJ hW, isRelevant_of_cellProd_notMem I.2.1 hX⟩
      obtain ⟨Q, hQ, hWQ⟩ := exists_isClosedMultiPt_ge hWm
      have hVQ : V ≤ Q := hV.trans ((le_sup_left.trans hW.1.2).trans hWQ)
      exact hFP ⟨Q, hQ, hVQ⟩
        (hWQ (hW.1.2 (Ideal.mem_sup_right (Ideal.subset_span ⟨⟨Q, hQ, hVQ⟩, rfl⟩))))
    obtain ⟨k, hk⟩ := hrad
    obtain ⟨y, hy, z, hz, hyz⟩ := Submodule.mem_sup.1 hk
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hz
    refine ⟨c.support, k, ?_⟩
    rw [← hyz]
    refine Ideal.add_mem _ (Ideal.mem_sup_left hy) (Ideal.mem_sup_right ?_)
    rw [← hc, Finsupp.sum]
    exact Ideal.sum_mem _ fun P hP => Submodule.smul_mem _ _ (Ideal.subset_span ⟨⟨P, hP⟩, rfl⟩)
  choose Tf hTf using key
  let : Fintype (KH.Cell K ι 0) := by unfold KH.Cell; infer_instance
  refine ⟨Finset.univ.sup fun I => (Tf I).sup c₀, fun c hc I x hx => ?_⟩
  have hcP : ∀ P : Tf I, c₀ P.1 ≤ c := fun P =>
    (Finset.le_sup (f := c₀) P.2).trans
      ((Finset.le_sup (f := fun I => (Tf I).sup c₀) (Finset.mem_univ I)).trans hc)
  choose n t a r p z ht hta hp hz he using fun P : Tf I => hgen P.1 c (hcP P) I x hx
  obtain ⟨N, hnN⟩ : ∃ N, ∀ P, n P ≤ N := ⟨Finset.univ.sup n, fun P => Finset.le_sup (Finset.mem_univ P)⟩

  have hrad : cellProd S I.1 ∈
      (Module.annihilator (MRingOver S ι) M ⊔ Ideal.span (Set.range fun P : Tf I => F P.1 ^ N)).radical := by
    refine (Ideal.radical_le_radical_iff.2 (sup_le (le_sup_left.trans Ideal.le_radical) ?_)) (hTf I)
    rw [Ideal.span_le]
    rintro _ ⟨P, rfl⟩
    exact ⟨N, Ideal.mem_sup_right (Ideal.subset_span ⟨P, rfl⟩)⟩
  obtain ⟨k, hk⟩ := hrad
  obtain ⟨v, hv, y, hy, hvy⟩ := Submodule.mem_sup.1 hk
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.1 hy
  obtain ⟨D, hXk⟩ : ∃ D, IsWeightedHomogeneous (blockDeg (ι := ι)) (cellProd S I.1 ^ k) D :=
    ⟨_, (cellProd_isWeightedHomogeneous I.1).pow k⟩
  have hFN : ∀ P : Tf I, IsWeightedHomogeneous (blockDeg (ι := ι)) (F P.1 ^ N) (N • δ P.1) := fun P =>
    (isWeightedHomogeneous_iff.2 (hFδ P.1)).pow N
  let gc : Tf I → MRingOver S ι := fun P =>
    if N • δ P.1 ≤ D then weightedHomogeneousComponent (blockDeg (ι := ι)) (D - N • δ P.1) (g P) else 0
  have hdec : cellProd S I.1 ^ k =
      weightedHomogeneousComponent (blockDeg (ι := ι)) D v + ∑ P, gc P * F P.1 ^ N := by
    calc cellProd S I.1 ^ k = weightedHomogeneousComponent (blockDeg (ι := ι)) D (cellProd S I.1 ^ k) := by
          rw [weightedHomogeneousComponent_of_mem ((mem_weightedHomogeneousSubmodule _ _ _ _).2 hXk), if_pos rfl]
      _ = weightedHomogeneousComponent (blockDeg (ι := ι)) D (v + ∑ P, g P * F P.1 ^ N) := by rw [hg, hvy]
      _ = _ := by
          rw [map_add, map_sum]
          congr 1
          refine Finset.sum_congr rfl fun P _ => ?_
          rw [component_mul (hFN P) D]
          simp only [gc]
          split_ifs <;> simp

  have hann : ∀ w : LocalizedModule (KH.cellMon S I.1) M,
      weightedHomogeneousComponent (blockDeg (ι := ι)) D v • w = 0 :=
    smul_eq_zero_of_mem_annihilator (component_mem hA hv D)
  have hsplit : ∀ P : Tf I, gc P * F P.1 ^ N * ∏ Q, t Q =
      (gc P * F P.1 ^ (N - n P) * ∏ Q ∈ Finset.univ.erase P, t Q) * (F P.1 ^ n P * t P) := by
    intro P
    have e1 : F P.1 ^ N = F P.1 ^ (N - n P) * F P.1 ^ n P := by rw [← pow_add, Nat.sub_add_cancel (hnN P)]
    rw [← Finset.mul_prod_erase Finset.univ t (Finset.mem_univ P), e1]
    ring
  have heq : (cellProd S I.1 ^ k * ∏ Q, t Q) • x =
      ∑ P, ∑ j, (gc P * F P.1 ^ (N - n P) * (∏ Q ∈ Finset.univ.erase P, t Q) * p P j) • z P j I := by
    rw [hdec, add_mul, add_smul, mul_smul, hann, zero_add, Finset.sum_mul, Finset.sum_smul]
    refine Finset.sum_congr rfl fun P _ => ?_
    rw [hsplit P, mul_smul, he P, Finset.smul_sum]
    simp only [smul_smul]
  have hq : ∀ P j, IsMultiHomog (gc P * F P.1 ^ (N - n P) * (∏ Q ∈ Finset.univ.erase P, t Q) * p P j)
      (D + ∑ Q, a Q) := by
    intro P j
    rw [← isWeightedHomogeneous_iff]
    by_cases hle : N • δ P.1 ≤ D
    · have h1 : IsWeightedHomogeneous (blockDeg (ι := ι)) (gc P) (D - N • δ P.1) := by
        simp only [gc, if_pos hle]
        exact weightedHomogeneousComponent_isWeightedHomogeneous _ _
      have h2 := ((h1.mul ((isWeightedHomogeneous_iff.2 (hFδ P.1)).pow (N - n P))).mul
        (IsWeightedHomogeneous.prod (Finset.univ.erase P) t a fun Q _ => isWeightedHomogeneous_iff.2 (hta Q))).mul
        (isWeightedHomogeneous_iff.2 (hp P j))
      convert h2 using 1
      rw [← Finset.add_sum_erase Finset.univ a (Finset.mem_univ P)]
      funext q
      have e2 : (N - n P) * δ P.1 q + n P * δ P.1 q = N * δ P.1 q := by
        rw [← add_mul, Nat.sub_add_cancel (hnN P)]
      have hleq := hle q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Finset.sum_apply] at hleq ⊢
      generalize (N - n P) * δ P.1 q = u₁ at e2 ⊢
      generalize n P * δ P.1 q = u₂ at e2 ⊢
      generalize N * δ P.1 q = u₃ at e2 hleq ⊢
      omega
    · have h0 : gc P = 0 := by simp only [gc, if_neg hle]
      rw [h0, zero_mul, zero_mul, zero_mul]
      exact isWeightedHomogeneous_zero (R := S) _ _
  let σ := Σ P : Tf I, Fin (r P)
  let e := Fintype.equivFin σ
  refine ⟨cellProd S I.1 ^ k * ∏ Q, t Q, D + ∑ Q, a Q, Fintype.card σ,
    fun j => gc (e.symm j).1 * F (e.symm j).1.1 ^ (N - n (e.symm j).1) *
      (∏ Q ∈ Finset.univ.erase (e.symm j).1, t Q) * p (e.symm j).1 (e.symm j).2,
    fun j => z (e.symm j).1 (e.symm j).2,
    Submonoid.mul_mem _ (Submonoid.pow_mem _ (cellProd_mem I.1) k) (Submonoid.prod_mem _ fun Q _ => ht Q),
    isWeightedHomogeneous_iff.1
      (hXk.mul (IsWeightedHomogeneous.prod _ _ _ fun Q _ => isWeightedHomogeneous_iff.2 (hta Q))),
    fun j => hq _ _, fun j => hz _ _, ?_⟩
  rw [heq]
  refine (Fintype.sum_sigma (fun s : σ => (gc s.1 * F s.1.1 ^ (N - n s.1) *
    (∏ Q ∈ Finset.univ.erase s.1, t Q) * p s.1 s.2) • z s.1 s.2 I)).symm.trans ?_
  exact (Equiv.sum_comp e.symm (fun s : σ => (gc s.1 * F s.1.1 ^ (N - n s.1) *
    (∏ Q ∈ Finset.univ.erase s.1, t Q) * p s.1 s.2) • z s.1 s.2 I)).symm
end GenNearCover
end GroundTheory.Heights₂.Heights.HilbertSamuel
