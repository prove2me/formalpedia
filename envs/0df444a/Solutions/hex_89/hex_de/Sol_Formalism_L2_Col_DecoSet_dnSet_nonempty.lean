-- Prove2me | solution 1 for Formalism.L2.Col.DecoSet.dnSet_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T07:01:31.706402+00:00
-- url     : https://prove2.me/submissions/92b6b232-4d16-4d82-8294-81ca9bd3d23e

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_83.hex_61.Thm_Formalism_L2_Col_hStd_mem_one_symm
import Theorems.hex_2e.hex_66.Thm_Formalism_L2_Col_Deco_Ok_smul_mem_kerAt
import Theorems.hex_29.hex_d7.Thm_Formalism_L2_Col_inv_smul_mem
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_c9.hex_a7.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_key
import Theorems.hex_e3.hex_e6.Thm_Formalism_HermitianLatticesTheory_neighbourConstruct_mem_inv
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact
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
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {E : Type} [Field E] [NumberField E] [StarRing E] {n : ℕ}
  {ST SG : Finset (HeightOneSpectrum (𝓞 E))}
namespace Formalism.L2.Col
namespace DecoSet
theorem _root_.solution (d : DecoSet E n ST SG) (P : ST) (hP : MoveHyp ST SG P) {q : 𝓞 E}
    (hq : q ∈ P.1.asIdeal) (hq2 : q ∉ P.1.asIdeal ^ 2) : (d.dnSet P q).Nonempty := by
  classical
  have hd := d.2
  have hmax := P.1.isMaximal

  obtain ⟨x0, hx0, hne⟩ := hd.f_ne P
  obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv hne
  obtain ⟨t0, rfl⟩ := Ideal.Quotient.mk_surjective b
  set e1 := t0 • x0 with he1def
  have he1 : e1 ∈ d.1.N := Submodule.smul_mem _ t0 hx0
  have hfe1 : d.1.f P e1 = 1 := by
    rw [hd.f_smul P t0 x0 (le_locP _ _ hx0), mul_comm, hb]
  have hBlat : Submodule.IsLattice E (d.1.kerAt P) := by
    obtain ⟨p, hp, hp0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot P.1.ne_bot
    exact lattice_of_smul hd.lat hd.lat (fun x hx => ((hd.mem_kerAt P x).1 hx).1) hp0
      fun x hx => hd.smul_mem_kerAt P hp hx
  have hqe : q • e1 ∈ d.1.kerAt P := hd.smul_mem_kerAt P hq he1
  have hpair : ∀ w ∈ dual (hStd E n) (d.1.kerAt P), ∀ y ∈ d.1.kerAt P,
      hStd E n w y ∈ (1 : Submodule (𝓞 E) E) := fun w hw y hy =>
    hStd_mem_one_symm ((mem_dual _ w).1 hw y hy)

  have hex : ∃ w ∈ dual (hStd E n) (d.1.kerAt P), ∃ r : 𝓞 E, r ∉ P.1.asIdeal ∧
      algebraMap (𝓞 E) E r = hStd E n w (q • e1) := by
    by_contra H
    push Not at H
    have hkey : q • e1 ∈ P.1.asIdeal • d.1.kerAt P := by
      refine neighbourConstruct_key (K := E) P.1.asIdeal P.1.ne_bot _ _ fun a ha => ?_
      rw [← dual_dual hBlat, mem_dual]
      intro w hw
      obtain ⟨r, hr⟩ := Submodule.mem_one.1 (hpair w hw _ hqe)
      have hrP : r ∈ P.1.asIdeal := by
        by_contra hrP
        exact H w hw r hrP hr
      rw [LinearMap.map_smul, smul_eq_mul, ← hr, mul_comm]
      exact Submodule.mem_one.2 (neighbourConstruct_mem_inv.1 ha r hrP)
    obtain ⟨a, ha, r, hr, har⟩ := exists_inv_unif P.1 hq hq2
    have h1 := inv_smul_mem ha hkey
    have e2 : a • (q • e1) = r • e1 := by
      rw [← algebraMap_smul E q e1, smul_smul, mul_comm, har, algebraMap_smul]
    rw [e2] at h1
    have h2 := ((hd.mem_kerAt P _).1 h1).2
    rw [hd.f_smul P r e1 (le_locP _ _ he1), hfe1, mul_one] at h2
    exact hr (Ideal.Quotient.eq_zero_iff_mem.1 h2)
  obtain ⟨w0, hw0, r, hr, hrw⟩ := hex
  obtain ⟨b, hb⟩ := Ideal.Quotient.exists_inv (mk_ne_zero hr)
  obtain ⟨t, rfl⟩ := Ideal.Quotient.mk_surjective b
  set w := cO E t • w0 with hwdef
  have hw : w ∈ dual (hStd E n) (d.1.kerAt P) := Submodule.smul_mem _ _ hw0
  have hwq : hStd E n w (q • e1) = algebraMap (𝓞 E) E (t * r) := by
    rw [hwdef, hStd_osmul_left, cO_cO, LinearMap.map_smul_of_tower, ← hrw, Algebra.smul_def, map_mul]
  obtain ⟨-, -, -, hloc⟩ := hd.dnN_spec P hP.ne
  have hint : ∀ y ∈ localization₂ P.1.asIdeal (d.1.dnN P), IntAt P.1 (hStd E n w y) := by
    intro y hy
    rw [hloc] at hy
    obtain ⟨s, hs, hsy⟩ := (mem_locP _ _ _).1 hy
    obtain ⟨r', hr'⟩ := Submodule.mem_one.1 (hpair w hw _ hsy)
    exact ⟨r', s, hs, by rw [hr', LinearMap.map_smul_of_tower, Algebra.smul_def]⟩
  let f' : Sp E n → 𝓞 E ⧸ P.1.asIdeal := fun y =>
    if y ∈ localization₂ P.1.asIdeal (d.1.dnN P) then redP P.1 (hStd E n w y) else 0
  have hf' : ∀ y ∈ localization₂ P.1.asIdeal (d.1.dnN P), f' y = redP P.1 (hStd E n w y) := fun y hy =>
    if_pos hy
  have hBle : d.1.kerAt P ≤ localization₂ P.1.asIdeal (d.1.dnN P) := fun y hy =>
    le_locP _ _ ((le_sup_left : d.1.kerAt P ≤ d.1.dnN P) hy)
  have hf'q : f' (q • e1) = 1 := by
    rw [hf' _ (hBle hqe), hwq, reduction_coe, map_mul, mul_comm, hb]
  have f_add : ∀ x ∈ localization₂ P.1.asIdeal (d.1.dnN P), ∀ y ∈ localization₂ P.1.asIdeal (d.1.dnN P),
      f' (x + y) = f' x + f' y := by
    intro x hx y hy
    rw [hf' _ hx, hf' _ hy, hf' _ (Submodule.add_mem _ hx hy), map_add]
    exact reduction_add (hint x hx) (hint y hy)
  have f_smul : ∀ (a : 𝓞 E), ∀ x ∈ localization₂ P.1.asIdeal (d.1.dnN P),
      f' (a • x) = Ideal.Quotient.mk P.1.asIdeal a * f' x := by
    intro a x hx
    rw [hf' _ hx, hf' _ (Submodule.smul_mem _ a hx), LinearMap.map_smul_of_tower]
    exact redP_osmul a (hint x hx)
  have hok : (d.1.dn P f').Ok := hd.dn P hP f_add f_smul (fun x hx => if_neg hx)
    ⟨q • e1, (le_sup_left : d.1.kerAt P ≤ d.1.dnN P) hqe, by rw [hf'q]; exact one_ne_zero⟩
  have hfP : (d.1.dn P f').f P = f' := by simp [Deco.dn]
  refine ⟨⟨d.1.dn P f', hok⟩, ?_, ?_⟩
  · change d.1.dn P f' = d.1.dn P ((d.1.dn P f').f P)
    rw [hfP]
  · intro e he hfe
    change (d.1.dn P f').f P (q • e) = 1
    rw [hfP]
    have hb' : e - e1 ∈ d.1.kerAt P := by
      rw [hd.mem_kerAt]
      refine ⟨Submodule.sub_mem _ he he1, ?_⟩
      have e3 : e - e1 = e + (-1 : 𝓞 E) • e1 := by rw [neg_smul, one_smul, sub_eq_add_neg]
      rw [e3, hd.f_add P e (le_locP _ _ he) _ (le_locP _ _ (Submodule.smul_mem _ _ he1)),
        hd.f_smul P _ e1 (le_locP _ _ he1), hfe, hfe1]
      simp
    have e4 : q • e = q • (e - e1) + q • e1 := by rw [← smul_add, sub_add_cancel]
    rw [e4, f_add _ (Submodule.smul_mem _ q (hBle hb')) _ (hBle hqe), f_smul q _ (hBle hb'), hf'q,
      Ideal.Quotient.eq_zero_iff_mem.2 hq, zero_mul, zero_add]
end DecoSet
end Formalism.L2.Col
