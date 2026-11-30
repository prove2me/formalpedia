-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_proof_36e8f1c35a30
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:42:31.418759+00:00
-- url     : https://prove2.me/submissions/fbb2fc67-9d64-4887-9a4c-43705efbf446

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
import Theorems.hex_56.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_prod_pow_mem_chartLat_113a099839a4
import Theorems.hex_20.hex_02.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_mul_monomial_mem_a45e68cc94e3
import Theorems.hex_e1.hex_f2.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_secM_le_chartLat_51afa36f3a08
import Theorems.hex_07.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_gen_mem_secM_c9e45d750c1c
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open PowerBlockVeronese
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace PowerBlockVeronese
theorem _root_.solution (hFin : SectionRingFinite.Statement) : PowerBlockVeronese.Statement := by
  intro K _ _ ι _ Ω _ y a q w hy hw hgen
  obtain ⟨r, d, e, he, hspan⟩ := hFin K ι Ω y a q w hy hw hgen
  refine ⟨Finset.univ.sup d, fun m hm => ?_⟩
  have hd : ∀ i, d i ≤ m := fun i => (Finset.le_sup (f := d) (Finset.mem_univ i)).trans hm
  set E := Fintype.equivFin ((Fin m → Fin q) ⊕ (Fin r × (Fin q → Fin (m + 1))))
  set v := fam w d e m ∘ E.symm with hvdef
  have hrange : Set.range v = Set.range (fam w d e m) := E.symm.surjective.range_comp _
  have hF1 : ∀ x, fam w d e m x ∈ chartLat y a m := by
    rintro (σ | ⟨i, ν⟩)
    · have h := prod_pow_mem_chartLat (y := y) (a := a) Finset.univ (fun l => w (σ l)) (fun _ => 1) 1
        (fun l _ _ => hw (σ l))
      simpa [fam] using h
    · simp only [fam, Sum.elim_inr]
      split_ifs with h
      · have h' := mul_monomial_mem (he i) hw (fun j => (ν j : ℕ))
        rwa [h] at h'
      · exact zero_mem _
  have hv : ∀ t, v t ∈ chartLat y a m := fun t => hF1 _
  have hbase : ∀ i (μ : Fin q → ℕ), d i + ∑ j, μ j = m → e i * ∏ j, w j ^ μ j ∈ Set.range v := by
    intro i μ h
    rw [hrange]
    have hlt : ∀ j, μ j < m + 1 := fun j => by
      have := Finset.single_le_sum (f := μ) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
      omega
    refine ⟨Sum.inr (i, fun j => ⟨μ j, hlt j⟩), ?_⟩
    simp [fam, h]
  have hfull : chartLat y a m ≤ AddSubgroup.closure (Set.range v) := by
    intro s hs
    refine (AddSubgroup.closure_le _).mpr ?_ (hspan m hs)
    rintro _ ⟨i, μ, h, rfl⟩
    exact AddSubgroup.subset_closure (hbase i μ h)
  refine ⟨Fintype.card ((Fin m → Fin q) ⊕ (Fin r × (Fin q → Fin (m + 1)))), v,
    le_antisymm ((AddSubgroup.closure_le _).mpr (by rintro _ ⟨t, rfl⟩; exact hv t)) hfull, ?_, ?_⟩
  ·
    intro c hc
    obtain ⟨u, hu, hsum⟩ := hgen c hc
    set Y := ∏ k, y ⟨k, c k⟩ ^ (-a k) with hY
    have hYm : Y ^ m = ∏ k, y ⟨k, c k⟩ ^ (-((m : ℤ) * a k)) := by
      rw [hY, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [← zpow_natCast, ← zpow_mul]
      congr 1
      ring
    let u' : (Fin m → Fin q) ⊕ (Fin r × (Fin q → Fin (m + 1))) → Ω :=
      Sum.elim (fun σ => ∏ l, u (σ l)) (fun _ => 0)
    refine ⟨u' ∘ E.symm, fun t => ?_, ?_⟩
    · show u' (E.symm t) ∈ _
      rcases E.symm t with σ | p
      · exact prod_mem fun l _ => hu (σ l)
      · exact zero_mem _
    · rw [← hYm]
      have hsum' : ∑ t, (u' ∘ E.symm) t * (v t * Y ^ m) =
          ∑ x, u' x * (fam w d e m x * Y ^ m) :=
        E.symm.sum_comp (fun x => u' x * (fam w d e m x * Y ^ m))
      rw [hsum', Fintype.sum_sum_type]
      simp only [u', fam, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero]
      have hpow := congrArg (· ^ m) hsum
      simp only [one_pow] at hpow
      rw [← hpow, Fintype.sum_pow]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
  · intro n hn
    refine le_antisymm ?_ (secM_le_chartLat hv n)
    intro s hs
    refine (AddSubgroup.closure_le _).mpr ?_ (hspan (m * n) hs)
    rintro _ ⟨i, μ, h, rfl⟩
    exact gen_mem_secM hw hd hbase hfull n hn i μ h
end PowerBlockVeronese
end GroundTheory.Heights₂.Heights.HilbertSamuel
