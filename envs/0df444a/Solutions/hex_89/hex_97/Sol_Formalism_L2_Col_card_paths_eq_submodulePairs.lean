-- Prove2me | solution 1 for Formalism.L2.Col.card_paths_eq_submodulePairs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T09:35:22.60982+00:00
-- url     : https://prove2.me/submissions/b026107e-0de3-4c2e-a379-5c224e936485

import Definitions.hex_52.hex_a7.Def_Formalism_LocalToGlobal_Columns_CardFilterNeighboursEqPaths
import Definitions.hex_b7.hex_6e.Def_Formalism_LocalToGlobal_Columns_CardPathsEqSubmodulePairs
import Theorems.hex_c6.hex_53.Thm_Formalism_L2_Col_one_lt_card_residue
import Theorems.hex_51.hex_53.Thm_Formalism_L2_Col_inf_toAddSubgroup
import Theorems.hex_1d.hex_2f.Thm_Formalism_L2_Col_split_inf_le
import Theorems.hex_59.hex_bd.Thm_Formalism_L2_Col_split_sup_inf_eq
import Theorems.hex_d0.hex_30.Thm_Formalism_L2_Col_relIndex_of_sup_eq
import Theorems.hex_a3.hex_4b.Thm_Formalism_L2_Col_card_quotient_relIndex
import Theorems.hex_92.hex_7f.Thm_Formalism_L2_Col_card_of_equiv_fin
import Theorems.hex_76.hex_9d.Thm_Formalism_L2_Col_ideal_sq_smul_le
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_74.hex_63.Thm_Formalism_L2_Col_Deco_Ok_replN
import Theorems.hex_27.hex_ec.Thm_Formalism_L2_Col_IsHeckeNbr_eq_glue
import Theorems.hex_13.hex_a8.Thm_Formalism_L2_Col_exists_heckeNbr_ker
import Theorems.hex_b7.hex_ed.Thm_Formalism_L2_Col_isHeckeNbr_iff
import Theorems.hex_4c.hex_6c.Thm_Formalism_L2_Col_wmp_card_quot
import Theorems.hex_a4.hex_e1.Thm_Formalism_L2_Col_wmp_quot_equiv_of_card
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open NumberField IsDedekindDomain Formalism.HermitianLatticesTheory Module
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
theorem _root_.solution (P : HeightOneSpectrum (𝓞 E)) (hne : conjPrime₂ P ≠ P)
    (hST : ∀ R : ST, R.1 ≠ P ∧ R.1 ≠ conjPrime₂ P) (hSG : ∀ w : SG, w.1 ≠ P ∧ w.1 ≠ conjPrime₂ P)
    (d f : DecoSet E n ST SG) (hf : f.1.f = d.1.f) (hb : f.1.be = d.1.be)
    (hPM : ∀ p ∈ P.asIdeal, ∀ p' ∈ P.asIdeal, ∀ x ∈ f.1.N, p • p' • x ∈ d.1.N) (i j : ℕ) :
    Nat.card {e : DecoSet E n ST SG // e ∈ d.heckeSet P.asIdeal i ∧ f ∈ e.heckeSet P.asIdeal j} =
      Nat.card (submoduleChainSet (conjPrime₂ P) (d.1.N ⧸ (f.1.N ⊓ d.1.N).comap d.1.N.subtype) i j) := by
  classical
  set N := d.1.N with hNdef
  set M := f.1.N with hMdef
  set C' := (M ⊓ N).comap N.subtype with hC'
  have hq0 : 0 < Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) := by have := one_lt_card_residue (conjPrime₂ P); omega

  have hmem : ∀ e : {e : DecoSet E n ST SG // e ∈ d.heckeSet P.asIdeal i ∧ f ∈ e.heckeSet P.asIdeal j},
      ((e.1.1.N ⊓ N).comap N.subtype).map C'.mkQ ∈ submoduleChainSet (conjPrime₂ P) (N ⧸ C') i j := by
    rintro ⟨e, ⟨hn1, -, -⟩, ⟨hn2, -, -⟩⟩
    obtain ⟨i11, i12, ⟨i13⟩⟩ := (isHeckeNbr_iff P i _ _).1 hn1
    obtain ⟨i21, i22, ⟨i23⟩⟩ := (isHeckeNbr_iff P j _ _).1 hn2
    have hCB : M ⊓ N ≤ e.1.N ⊓ N := le_inf (split_inf_le hne i21 i12) inf_le_right
    obtain ⟨c1, c2⟩ := card_quotient_relIndex (N := N) hCB
    have hBN : (e.1.N ⊓ N).toAddSubgroup.relIndex N.toAddSubgroup = Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) ^ i := by
      rw [← wmp_card_quot]
      exact card_of_equiv_fin ⟨i13⟩
    refine ⟨?_, ?_, by rw [c1, hBN], ?_⟩
    · rw [Submodule.smul_le]
      intro p hp y _
      induction y using Submodule.Quotient.induction_on with
      | _ x =>
        rw [← Submodule.Quotient.mk_smul]
        exact Submodule.mem_map_of_mem (f := C'.mkQ)
          (show p • x ∈ (e.1.N ⊓ N).comap N.subtype from ⟨i12 (Submodule.smul_mem_smul hp x.2), N.smul_mem p x.2⟩)
    · rw [eq_bot_iff, Submodule.smul_le]
      intro p hp y hy
      obtain ⟨x, hx, rfl⟩ := Submodule.mem_map.1 hy
      rw [Submodule.mem_bot, Submodule.mkQ_apply, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact ⟨i22 (Submodule.smul_mem_smul hp hx.1), N.smul_mem p x.2⟩
    · have hglue := split_sup_inf_eq hne i11 i22
      have hg : (e.1.N.toAddSubgroup ⊓ N.toAddSubgroup) ⊔ (M.toAddSubgroup ⊓ e.1.N.toAddSubgroup) = e.1.N.toAddSubgroup := by
        rw [← inf_toAddSubgroup, ← inf_toAddSubgroup, ← Submodule.sup_toAddSubgroup, hglue]
      have hj : M.toAddSubgroup.relIndex e.1.N.toAddSubgroup = Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) ^ j := by
        rw [← AddSubgroup.inf_relIndex_right, ← inf_toAddSubgroup, ← wmp_card_quot]
        exact card_of_equiv_fin ⟨i23⟩
      have hmul := AddSubgroup.relIndex_mul_relIndex (H := (M ⊓ N).toAddSubgroup) (K := (e.1.N ⊓ N).toAddSubgroup)
        (L := N.toAddSubgroup) (fun x hx => hCB hx) (fun x hx => hx.2)
      rw [inf_toAddSubgroup M N, inf_toAddSubgroup e.1.N N, ← relIndex_of_sup_eq hg, hj,
        ← inf_toAddSubgroup e.1.N N, hBN, ← inf_toAddSubgroup M N] at hmul
      rw [hBN, ← hmul] at c2
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hq0 i) c2
  let Φ : {e : DecoSet E n ST SG // e ∈ d.heckeSet P.asIdeal i ∧ f ∈ e.heckeSet P.asIdeal j} →
      submoduleChainSet (conjPrime₂ P) (N ⧸ C') i j := fun e => ⟨_, hmem e⟩
  refine Nat.card_eq_of_bijective Φ ⟨?_, ?_⟩
  ·
    rintro ⟨e₁, ⟨hn1, hf1, hb1⟩, h1⟩ ⟨e₂, ⟨hn2, hf2, hb2⟩, h2⟩ h
    have h' := congrArg (fun Y : submoduleChainSet (conjPrime₂ P) (N ⧸ C') i j => (Y.1.comap C'.mkQ).map N.subtype) h
    have hC1 : C' ≤ (e₁.1.N ⊓ N).comap N.subtype :=
      Submodule.comap_mono (le_inf (split_inf_le hne ((isHeckeNbr_iff P j _ _).1 h1.1).1
        ((isHeckeNbr_iff P i _ _).1 hn1).2.1) inf_le_right)
    have hC2 : C' ≤ (e₂.1.N ⊓ N).comap N.subtype :=
      Submodule.comap_mono (le_inf (split_inf_le hne ((isHeckeNbr_iff P j _ _).1 h2.1).1
        ((isHeckeNbr_iff P i _ _).1 hn2).2.1) inf_le_right)
    simp only [Φ, Submodule.comap_map_mkQ, sup_eq_right.2 hC1, sup_eq_right.2 hC2, Submodule.map_comap_subtype] at h'
    have hB : e₁.1.N ⊓ N = e₂.1.N ⊓ N := by
      rw [inf_eq_right.2 (inf_le_right : e₁.1.N ⊓ N ≤ N), inf_eq_right.2 (inf_le_right : e₂.1.N ⊓ N ≤ N)] at h'
      exact h'
    have g₁ := hn1.eq_glue d.2.lat d.2.uni e₁.2.uni P hne
    have g₂ := hn2.eq_glue d.2.lat d.2.uni e₂.2.uni P hne
    exact Subtype.ext (Subtype.ext (Deco.ext (by rw [g₁, g₂, hB]) (hf1.trans hf2.symm) (hb1.trans hb2.symm)))
  ·
    rintro ⟨Y, hY1, hY2, hY3, hY4⟩
    set B' := Y.comap C'.mkQ with hB'
    set B := B'.map N.subtype with hBdef
    have hYB : B'.map C'.mkQ = Y := Submodule.map_comap_eq_of_surjective (Submodule.mkQ_surjective C') Y
    have hC'B' : C' ≤ B' := fun x hx => by
      rw [hB', Submodule.mem_comap, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C').2 hx]
      exact Y.zero_mem
    have hB'eq : B.comap N.subtype = B' := Submodule.comap_map_eq_of_injective N.injective_subtype B'
    have hCB : M ⊓ N ≤ B := fun x hx => ⟨⟨x, hx.2⟩, hC'B' hx, rfl⟩
    have hBN : B ≤ N := Submodule.map_subtype_le _ _

    have hkillB : ∀ p ∈ (conjPrime₂ P).asIdeal, ∀ z : N ⧸ B', p • z = 0 := by
      intro p hp z
      induction z using Submodule.Quotient.induction_on with
      | _ x =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hB', Submodule.mem_comap, map_smul]
        exact hY1 (Submodule.smul_mem_smul hp Submodule.mem_top)
    have hcardB : Nat.card (N ⧸ B') = Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) ^ i := by
      rw [← Nat.card_congr (Submodule.quotientQuotientEquivQuotient C' B' hC'B').toEquiv, hYB]
      exact hY3
    obtain ⟨ψ⟩ := wmp_quot_equiv_of_card (conjPrime₂ P) (N ⧸ B') hkillB hcardB
    let φ : N →ₗ[𝓞 E] (Fin i → 𝓞 E ⧸ (conjPrime₂ P).asIdeal) := (ψ : (N ⧸ B') →ₗ[𝓞 E] _) ∘ₗ B'.mkQ
    have hφ : Function.Surjective φ := ψ.surjective.comp (Submodule.mkQ_surjective B')
    have hkφ : LinearMap.ker φ = B' := by
      rw [LinearMap.ker_comp, LinearEquiv.ker, Submodule.comap_bot, Submodule.ker_mkQ]
    obtain ⟨N', hl, hu, hnb, hsame, hinf⟩ := exists_heckeNbr_ker d.2.lat d.2.uni P hne φ hφ
    rw [hkφ] at hinf

    have hglue := hnb.eq_glue d.2.lat d.2.uni hu P hne
    rw [hinf] at hglue
    obtain ⟨n11, n12, -⟩ := (isHeckeNbr_iff P i _ _).1 hnb

    have hPbB : (conjPrime₂ P).asIdeal • B ≤ M := by
      rw [Submodule.smul_le]
      intro p hp x hx
      obtain ⟨x', hx', rfl⟩ := Submodule.mem_map.1 hx
      have h5 : p • C'.mkQ x' ∈ (conjPrime₂ P).asIdeal • Y := Submodule.smul_mem_smul hp hx'
      rw [hY2, Submodule.mem_bot, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h5
      exact h5.1
    have hsq : (P.asIdeal * P.asIdeal) • M ≤ B := ideal_sq_smul_le hPM hCB
    have hPbar : (conjPrime₂ P).asIdeal • N' ≤ M := by
      rw [hglue, Submodule.smul_sup]
      refine sup_le hPbB ?_
      rw [Submodule.smul_le]
      intro t ht z hz
      refine Submodule.smul_induction_on (p := fun z => t • z ∈ M) hz (fun r hr u hu' => ?_) (fun a b ha hb => ?_)
      · rw [smul_smul]
        refine conj_smul_dual_mem f.2.uni hsq ?_ hu'
        rw [map_mul]
        exact Ideal.mul_mem_mul ht hr
      · rw [smul_add]; exact M.add_mem ha hb
    have hPM' : P.asIdeal • M ≤ N' := by
      rw [Submodule.smul_le]
      intro p hp x hx
      refine conj_smul_dual_mem hu hPbar ?_ ?_
      · rw [mem_conjP, cO_cO]
        exact hp
      · rw [show dual (hStd E n) M = M from f.2.uni]
        exact hx

    have hkill' : ∀ p ∈ (conjPrime₂ P).asIdeal, ∀ z : N' ⧸ (M ⊓ N').comap N'.subtype, p • z = 0 := by
      intro p hp z
      induction z using Submodule.Quotient.induction_on with
      | _ y =>
        rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
        exact ⟨hPbar (Submodule.smul_mem_smul hp y.2), N'.smul_mem p y.2⟩
    have hcard' : Nat.card (N' ⧸ (M ⊓ N').comap N'.subtype) = Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) ^ j := by
      obtain ⟨c1, c2⟩ := card_quotient_relIndex (N := N) hCB
      have hBNi : B.toAddSubgroup.relIndex N.toAddSubgroup = Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) ^ i := by
        rw [← wmp_card_quot, hB'eq]
        exact hcardB
      have hYc : Nat.card ((B.comap N.subtype).map C'.mkQ) = Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) ^ j := by
        rw [hB'eq, hYB]
        exact hY4
      have hmul := AddSubgroup.relIndex_mul_relIndex (H := (M ⊓ N).toAddSubgroup) (K := B.toAddSubgroup)
        (L := N.toAddSubgroup) (fun x hx => hCB hx) (fun x hx => hBN hx)
      rw [hYc, hBNi] at c2
      rw [hBNi, ← c2] at hmul
      have hMB : (M ⊓ N).toAddSubgroup.relIndex B.toAddSubgroup = Nat.card (𝓞 E ⧸ (conjPrime₂ P).asIdeal) ^ j :=
        Nat.eq_of_mul_eq_mul_right (pow_pos hq0 i) hmul
      have hglue2 := split_sup_inf_eq hne n11 hPbar
      have hg : (N'.toAddSubgroup ⊓ N.toAddSubgroup) ⊔ (M.toAddSubgroup ⊓ N'.toAddSubgroup) = N'.toAddSubgroup := by
        rw [← inf_toAddSubgroup, ← inf_toAddSubgroup, ← Submodule.sup_toAddSubgroup, hglue2]
      rw [wmp_card_quot, inf_toAddSubgroup, AddSubgroup.inf_relIndex_right, relIndex_of_sup_eq hg,
        ← inf_toAddSubgroup, ← inf_toAddSubgroup, hinf]
      exact hMB
    obtain ⟨ψ'⟩ := wmp_quot_equiv_of_card (conjPrime₂ P) _ hkill' hcard'
    let e : DecoSet E n ST SG := ⟨{ N := N', f := d.1.f, be := d.1.be },
      d.2.replN hl hu (fun R => hsame R.1 (hST R).1 (hST R).2) (fun w => hsame w.1 (hSG w).1 (hSG w).2)⟩
    have he1 : e ∈ d.heckeSet P.asIdeal i := ⟨hnb, rfl, rfl⟩
    have he2 : f ∈ e.heckeSet P.asIdeal j := ⟨(isHeckeNbr_iff P j _ _).2 ⟨hPM', hPbar, ⟨ψ'⟩⟩, hf, hb⟩
    refine ⟨⟨e, he1, he2⟩, Subtype.ext ?_⟩
    change ((N' ⊓ N).comap N.subtype).map C'.mkQ = Y
    rw [hinf, hB'eq, hYB]
end Formalism.L2.Col
