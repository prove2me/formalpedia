-- Prove2me | solution 1 for GlobalTheory.DownLift.ShapeOff.rel_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:05:20.2373+00:00
-- url     : https://prove2.me/submissions/469f971d-34df-4c1d-aab2-43c1412d55ec

import Mathlib
import Definitions.hex_a0.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DropPlInsert
import Definitions.hex_b4.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalThetaPairExistence
import Definitions.hex_87.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFinsetOfMemNhds
import Definitions.hex_9d.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiVNeOneOfTrace
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_bb.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulEqZeroOfInf
import Definitions.hex_cd.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsCartanInvOneOfOnb
import Definitions.hex_91.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPlacesThetaFunctionFixedVectorShape
import Theorems.hex_26.hex_b0.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_Fnl_sum
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_ad.hex_26.Thm_GlobalTheory_Hk3_eig_indep
import Theorems.hex_58.hex_0f.Thm_GlobalTheory_IsSymplecticFamily_sum
import Theorems.hex_bd.hex_a3.Thm_GlobalTheory_MultMem_LinOn_sum
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.Links
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.DownLift
open GlobalTheory.DownLift.GenFinite
noncomputable section
open GlobalTheory GlobalTheory.DownLift GlobalTheory.DownLift.ShapeOff
namespace GlobalTheory.DownLift.ShapeOff
theorem _root_.solution {G M : Type} [AddCommGroup G] [AddCommGroup M] [Module ℂ M] (ρ : G → Module.End ℂ M) (κ γ : G → G → ℂ)
    (hκ : ∀ x y, κ x y ≠ 0) (h0 : ∀ s, ρ 0 s = s) (hρ : ∀ x y s, ρ x (ρ y s) = κ x y • ρ (x + y) s)
    (hγ : ∀ x y s, ρ x (ρ y s) = γ x y • ρ y (ρ x s)) (X L : AddSubgroup G) (hLX : L ≤ X)
    (hdist : ∀ x ∈ X, ∀ y ∈ X, (∀ u ∈ L, γ u x = γ u y) → x - y ∈ L) (c : G →₀ ℂ) (hc : ∀ x ∈ c.support, x ∈ X)
    {s s' : M} (hs : s ≠ 0) (hvac : ∀ u ∈ L, ρ u s = s) (hvac' : ∀ u ∈ L, ρ u s' = s')
    (hsum : (c.sum fun x z => z • ρ x s) = 0) : (c.sum fun x z => z • ρ x s') = 0 := by
  classical
  have hnz : ∀ x, ρ x s ≠ 0 := by
    intro x h
    have := hρ (-x) x s
    rw [h, map_zero, neg_add_cancel, h0] at this
    exact hs ((smul_eq_zero.mp this.symm).resolve_left (hκ _ _))
  have hmem : ∀ x : G, -(QuotientAddGroup.mk x : G ⧸ L).out + x ∈ L := by
    intro x
    rw [← QuotientAddGroup.eq, QuotientAddGroup.out_eq']
  set k : G → ℂ := fun x => (κ (QuotientAddGroup.mk x : G ⧸ L).out (-(QuotientAddGroup.mk x : G ⧸ L).out + x))⁻¹ with hk
  have hdec1 : ∀ t, (∀ u ∈ L, ρ u t = t) → ∀ x, ρ x t = k x • ρ (QuotientAddGroup.mk x : G ⧸ L).out t := by
    intro t ht x
    have := hρ (QuotientAddGroup.mk x : G ⧸ L).out (-(QuotientAddGroup.mk x : G ⧸ L).out + x) t
    rw [ht _ (hmem x), add_neg_cancel_left] at this
    rw [this, smul_smul, hk, inv_mul_cancel₀ (hκ _ _), one_smul]
  set I : Finset (G ⧸ L) := c.support.image (fun x => (QuotientAddGroup.mk x : G ⧸ L)) with hI
  set C : (G ⧸ L) → ℂ := fun y => ∑ x ∈ c.support with (QuotientAddGroup.mk x : G ⧸ L) = y, c x * k x with hC
  have hdec : ∀ t, (∀ u ∈ L, ρ u t = t) → (c.sum fun x z => z • ρ x t) = ∑ y ∈ I, C y • ρ y.out t := by
    intro t ht
    unfold Finsupp.sum
    have e1 : ∑ x ∈ c.support, c x • ρ x t = ∑ x ∈ c.support, (c x * k x) • ρ (QuotientAddGroup.mk x : G ⧸ L).out t := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [hdec1 t ht x, smul_smul]
    rw [e1, ← Finset.sum_fiberwise_of_maps_to (s := c.support) (t := I) (g := fun x => (QuotientAddGroup.mk x : G ⧸ L))
      (fun x hx => Finset.mem_image_of_mem _ hx)]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [hC, Finset.sum_smul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [(Finset.mem_filter.mp hx).2]
  have hout : ∀ y ∈ I, y.out ∈ X := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
    have := sub_mem (hc x hx) (hLX (hmem x))
    rwa [neg_add_eq_sub, sub_sub_cancel] at this
  have hC0 : ∀ y ∈ I, C y = 0 := by
    have hind := GlobalTheory.Hk3.eig_indep (fun u : L => ρ (u : G)) (fun (y : G ⧸ L) (u : L) => γ u y.out)
      (fun y => ρ y.out s) (fun y u => by rw [hγ, hvac u u.2]) I
      (by
        intro y hy y' hy' hyy
        by_contra hcon
        push Not at hcon
        apply hyy
        have hm := hdist y.out (hout y hy) y'.out (hout y' hy') (fun u hu => hcon ⟨u, hu⟩)
        rw [← QuotientAddGroup.out_eq' y, ← QuotientAddGroup.out_eq' y', QuotientAddGroup.eq_iff_sub_mem]
        exact hm)
      C (by rw [← hdec s hvac]; exact hsum)
    intro y hy
    exact (smul_eq_zero.mp (hind y hy)).resolve_right (hnz _)
  rw [hdec s' hvac']
  exact Finset.sum_eq_zero fun y hy => by rw [hC0 y hy, zero_smul]
end GlobalTheory.DownLift.ShapeOff
