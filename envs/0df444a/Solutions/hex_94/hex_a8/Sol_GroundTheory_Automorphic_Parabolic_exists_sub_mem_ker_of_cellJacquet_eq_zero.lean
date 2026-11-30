-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_sub_mem_ker_of_cellJacquet_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T07:38:43.229051+00:00
-- url     : https://prove2.me/submissions/6658c090-2b8c-413a-ae5e-812fb0ea0518

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_b5.hex_eb.Def_GroundTheory_AutomorphicForms_InductionJacquet
import Definitions.hex_b8.hex_fe.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellKernel
import Theorems.hex_6a.hex_e6.Thm_GroundTheory_Automorphic_Parabolic_exists_avgOver_cellFun_eq_zero
import Theorems.hex_a6.hex_3f.Thm_GroundTheory_Automorphic_Parabolic_avgOver_mul_right_of_normalizes
import Theorems.hex_15.hex_a3.Thm_GroundTheory_Automorphic_Parabolic_avgOver_permGL_mul_mul
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_df.hex_64.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_le
import Theorems.hex_dc.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_hasBasis_nhds_one
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_36.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_EntryBound_leviProj
import Theorems.hex_64.hex_fb.Thm_GroundTheory_Automorphic_Parabolic_avgFinite_of_isOpen
import Theorems.hex_3f.hex_c8.Thm_GroundTheory_Automorphic_Parabolic_avgOver_eq_sum_translates
import Theorems.hex_17.hex_1b.Thm_GroundTheory_Automorphic_Parabolic_avgOver_eq_zero_of_forall
import Theorems.hex_53.hex_16.Thm_GroundTheory_Automorphic_Parabolic_avgOver_eq_zero_of_le
import Theorems.hex_8c.hex_8e.Thm_GroundTheory_Automorphic_Parabolic_avgOver_mem
import Theorems.hex_b3.hex_12.Thm_GroundTheory_Automorphic_Parabolic_avgOver_mul_left_eq
import Theorems.hex_88.hex_d6.Thm_GroundTheory_Automorphic_Parabolic_avgOver_mul_right
import Theorems.hex_5a.hex_a0.Thm_GroundTheory_Automorphic_Parabolic_cellLeviParabolic_le_levi
import Theorems.hex_08.hex_1f.Thm_GroundTheory_Automorphic_Parabolic_conj_mem_unipotentCompactG
import Theorems.hex_a2.hex_91.Thm_GroundTheory_Automorphic_Parabolic_conj_mem_unipotentRadical
import Theorems.hex_6c.hex_53.Thm_GroundTheory_Automorphic_Parabolic_conj_permGL_mem_blockUpper_iff
import Theorems.hex_2a.hex_73.Thm_GroundTheory_Automorphic_Parabolic_exists_finset_levi_eq_mul
import Theorems.hex_a2.hex_98.Thm_GroundTheory_Automorphic_Parabolic_isCompact_unipotentCompactG
import Theorems.hex_19.hex_46.Thm_GroundTheory_Automorphic_Parabolic_leviProj_leviIncl
import Theorems.hex_7b.hex_cf.Thm_GroundTheory_Automorphic_Parabolic_mem_parabolicIndSpace
import Theorems.hex_23.hex_78.Thm_GroundTheory_Automorphic_Parabolic_mem_rightStab
import Theorems.hex_a6.hex_7c.Thm_GroundTheory_Automorphic_Parabolic_mem_unipotentRadical_iff_leviProj
import Theorems.hex_2e.hex_bd.Thm_GroundTheory_Automorphic_Parabolic_unipotentCompactG_le
import Theorems.hex_26.hex_39.Thm_GroundTheory_Automorphic_Parabolic_unipotentCompactG_mono
import Theorems.hex_2f.hex_a3.Thm_GroundTheory_Automorphic_Parabolic_unipotentRadical_le_blockUpper
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Parabolic
open Matrix Iwasawa GLnLocal ValuativeRel Topology Set DoubleCoset Filter
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ} {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)}
variable {W : Type*} [AddCommGroup W] [Module ℂ W] (σ : Representation ℂ (levi F n β) W)
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (hσ : IsSmooth σ) {Y : Set (GL (Fin n) F)}
    (hYo : IsOpen Y)
    (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
      (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
      (blockUpper F n γ))
    (hYQ : ∀ g ∈ Y, ∀ q ∈ blockUpper F n γ, g * q ∈ Y)
    {f : parabolicIndSpace F n β σ} (hf : f ∈ supportedIn σ Y)
    (h0 : ∀ m ∈ levi F n γ, cellJacquet γ w σ f m = 0) :
    ∃ g : parabolicIndSpace F n β σ,
      g ∈ supportedIn σ (Y \ doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
        (blockUpper F n γ)) ∧
      f - g ∈ Representation.Coinvariants.ker
        ((parabolicInd F n β σ).comp (unipotentRadical F n γ).subtype) := by
  classical
  obtain ⟨U, hU, hUf⟩ := exists_rightStab_parabolicInd σ f
  obtain ⟨j, -, hj⟩ := (hasBasis_nhds_one F n).mem_iff.1 (hU.mem_nhds U.one_mem)
  obtain ⟨T, hT, hTcov⟩ := exists_finset_levi_eq_mul (F := F) (β := β) (γ := γ) (w := w) j
  have hTe : ∀ t ∈ T, ∃ e, CellSupp γ w σ f t (unipotentCompactG (F := F) γ e) ∧
      avgOver (unipotentCompactG (F := F) γ e) (cellFun w σ f t) 1 = 0 := fun t ht =>
    exists_avgOver_cellFun_eq_zero σ hσ hYo hCY hf (hT t ht).1 (h0 t (hT t ht).1)
  choose! et het using hTe
  set E := T.sup et
  set NE := unipotentCompactG (F := F) γ E
  have hNEc : IsCompact (NE : Set (GL (Fin n) F)) := isCompact_unipotentCompactG E
  have hffin : AvgFinite NE (f : GL (Fin n) F → W) :=
    avgFinite_of_isOpen hNEc hU (fun k hk => mem_rightStab.2 fun y => hUf k hk y)
  have hconj : ∀ k, k ∈ levi F n γ → k ∈ integralGL F n →
      NE.map (MulAut.conj k).toMonoidHom = NE := by
    intro k hk hk'
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      exact conj_mem_unipotentCompactG hk hk' hu
    · intro u hu
      refine ⟨k⁻¹ * u * k, ?_, by show k * (k⁻¹ * u * k) * k⁻¹ = u; group⟩
      have := conj_mem_unipotentCompactG ((levi F n γ).inv_mem hk) ((integralGL F n).inv_mem hk') hu
      simpa using this
  set gfun := avgOver NE (f : GL (Fin n) F → W)
  have hgmem : gfun ∈ parabolicIndSpace F n β σ := avgOver_mem hffin (fun k hk => by
    have : (fun y => (f : GL (Fin n) F → W) (y * k)) =
        ((parabolicInd F n β σ k f : parabolicIndSpace F n β σ) : GL (Fin n) F → W) := by
      funext y
      rw [coe_indRep_apply]
    rw [this]
    exact (parabolicInd F n β σ k f).2)
  set g : parabolicIndSpace F n β σ := ⟨gfun, hgmem⟩
  have hgP := ((mem_parabolicIndSpace σ).1 hgmem).1

  have hvanT : ∀ t ∈ T, ∀ u ∈ unipotentRadical F n γ, gfun (permGL F w * u * t) = 0 := by
    intro t ht u hu
    have htM := (hT t ht).1
    have htK := (hT t ht).2
    show avgOver NE (f : GL (Fin n) F → W) (permGL F w * u * t) = 0
    rw [avgOver_permGL_mul_mul σ f hffin (hconj t htM htK) u]
    obtain ⟨hsupp, hzero⟩ := het t ht
    have hle : unipotentCompactG (F := F) γ (et t) ≤ NE := unipotentCompactG_mono (Finset.le_sup ht)
    have hK1 := isCellCompact_unipotentCompactG (F := F) (γ := γ) (et t)
    have hKE := isCellCompact_unipotentCompactG (F := F) (γ := γ) E
    have hfin1 : AvgFinite (unipotentCompactG γ (et t)) (cellFun w σ f t) :=
      avgFinite_cellFun σ f t hK1.2.1
    have hz : avgOver NE (cellFun w σ f t) 1 = 0 :=
      avgOver_eq_zero_of_le (fun a => cellRepA β γ w σ a) (cellFun_mul_left σ f t) hle hfin1
        (hK1.relIndex_ne_zero hKE) (fun y hy hy0 => hsupp y (hKE.1 hy) hy0) hzero
    have hfinE : AvgFinite NE (cellFun w σ f t) := avgFinite_cellFun σ f t hKE.2.1
    by_cases hAN : ∃ a ∈ cellUnipotent F β γ w, ∃ k ∈ NE, u = a * k
    · obtain ⟨a, ha, k, hk, rfl⟩ := hAN
      rw [avgOver_mul_right hfinE hk, show a = a * 1 by group,
        avgOver_mul_left_eq (fun a => cellRepA β γ w σ a) (cellFun_mul_left σ f t) hfinE ⟨a, ha⟩ 1,
        hz, map_zero]
    · apply avgOver_eq_zero_of_forall
      intro k hk
      by_contra hne
      obtain ⟨a, ha, k₁, hk₁, he⟩ := hsupp (u * k)
        ((unipotentRadical F n γ).mul_mem hu (unipotentCompactG_le E hk)) hne
      exact hAN ⟨a, ha, k₁ * k⁻¹, NE.mul_mem (hle hk₁) (NE.inv_mem hk), by
        rw [← mul_assoc, ← he]; group⟩

  have hvanC : ∀ x ∈ doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
      (blockUpper F n γ), gfun x = 0 := by
    intro x hx
    obtain ⟨p, hp, q, hq, rfl⟩ := mem_doubleCoset.1 hx
    set m₀ := leviProj F n γ ⟨q, hq⟩
    have hn₀ : q * ((m₀ : levi F n γ) : GL (Fin n) F)⁻¹ ∈ unipotentRadical F n γ := by
      rw [show q * ((m₀ : levi F n γ) : GL (Fin n) F)⁻¹ =
        ((⟨q, hq⟩ * (leviIncl m₀)⁻¹ : blockUpper F n γ) : GL (Fin n) F) from rfl,
        mem_unipotentRadical_iff_leviProj, map_mul, map_inv, leviProj_leviIncl, mul_inv_cancel]
    obtain ⟨b, hb, t, htT, k, hk, hm₀⟩ := hTcov _ m₀.2
    set n₀ := q * ((m₀ : levi F n γ) : GL (Fin n) F)⁻¹
    have hq' : q = n₀ * (b * t * k) := by
      rw [← hm₀]
      simp only [n₀]
      group
    have hbM : b ∈ levi F n γ := cellLeviParabolic_le_levi hb
    set n₁ := b⁻¹ * n₀ * b
    have hn₁ : n₁ ∈ unipotentRadical F n γ := by
      have := conj_mem_unipotentRadical ((blockUpper F n γ).inv_mem (levi_le_blockUpper hbM)) hn₀
      simpa [n₁] using this
    have hkM : k ∈ levi F n γ := (Subgroup.mem_inf.1 hk).1
    have hkK : k ∈ congruenceSubgroup F n j := (Subgroup.mem_inf.1 hk).2
    have hxeq : p * permGL F w * q =
        (p * (permGL F w * b * (permGL F w)⁻¹)) * (permGL F w * n₁ * t) * k := by
      rw [hq']
      simp only [n₁]
      group
    have hpb : p * (permGL F w * b * (permGL F w)⁻¹) ∈ blockUpper F n β :=
      (blockUpper F n β).mul_mem hp ((conj_permGL_mem_blockUpper_iff w).2
        (cellLeviParabolic_le_blockUpper hb))
    rw [hxeq]
    show avgOver NE (f : GL (Fin n) F → W) _ = 0
    rw [avgOver_mul_right_of_normalizes hffin
      (hconj k hkM (congruenceSubgroup_le F n j hkK)) (fun y => hUf k (hj hkK) y)]
    show gfun (((⟨_, hpb⟩ : blockUpper F n β) : GL (Fin n) F) * (permGL F w * n₁ * t)) = 0
    rw [hgP ⟨_, hpb⟩, hvanT t htT n₁ hn₁, map_zero, smul_zero]
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    show gfun x = 0
    by_cases hxY : x ∈ Y
    · exact hvanC x (by by_contra hxC; exact hx ⟨hxY, hxC⟩)
    · apply avgOver_eq_zero_of_forall
      intro k hk
      apply hf
      intro hxk
      apply hxY
      have := hYQ _ hxk k⁻¹ ((blockUpper F n γ).inv_mem
        (unipotentRadical_le_blockUpper (unipotentCompactG_le E hk)))
      simpa using this
  ·
    have : ((rightStab (f : GL (Fin n) F → W)).subgroupOf NE).FiniteIndex := ⟨hffin⟩
    let _ := Fintype.ofFinite (NE ⧸ (rightStab (f : GL (Fin n) F → W)).subgroupOf NE)
    have hI : (((rightStab (f : GL (Fin n) F → W)).relIndex NE : ℕ) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.2 hffin
    have hcard : Fintype.card (NE ⧸ (rightStab (f : GL (Fin n) F → W)).subgroupOf NE) =
        (rightStab (f : GL (Fin n) F → W)).relIndex NE := by
      rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
    have hkN : ∀ q : NE ⧸ (rightStab (f : GL (Fin n) F → W)).subgroupOf NE,
        ((Quotient.out q : NE) : GL (Fin n) F) ∈ unipotentRadical F n γ :=
      fun q => unipotentCompactG_le E (Quotient.out q).2
    have key : f - g = (((rightStab (f : GL (Fin n) F → W)).relIndex NE : ℂ)⁻¹) •
        ∑ q : NE ⧸ (rightStab (f : GL (Fin n) F → W)).subgroupOf NE,
          -(((parabolicInd F n β σ).comp (unipotentRadical F n γ).subtype) ⟨_, hkN q⟩ f - f) := by
      apply Subtype.ext
      simp only [Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum, neg_sub]
      show (f : GL (Fin n) F → W) - gfun = _
      simp only [gfun]
      rw [avgOver_eq_sum_translates]
      have e1 : ∀ q : NE ⧸ (rightStab (f : GL (Fin n) F → W)).subgroupOf NE,
          ((((parabolicInd F n β σ).comp (unipotentRadical F n γ).subtype) ⟨_, hkN q⟩ f :
            parabolicIndSpace F n β σ) : GL (Fin n) F → W) =
          fun y => (f : GL (Fin n) F → W) (y * ((Quotient.out q : NE) : GL (Fin n) F)) := by
        intro q
        funext y
        exact coe_indRep_apply _ _ _ _ _
      simp only [e1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, hcard,
        ← Nat.cast_smul_eq_nsmul ℂ, smul_sub, smul_smul, inv_mul_cancel₀ hI, one_smul]
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.sum_mem _ fun q _ =>
      Submodule.neg_mem _ (Representation.Coinvariants.sub_mem_ker
        (ρ := (parabolicInd F n β σ).comp (unipotentRadical F n γ).subtype) ⟨_, hkN q⟩ f))
end GroundTheory.Automorphic.Parabolic
