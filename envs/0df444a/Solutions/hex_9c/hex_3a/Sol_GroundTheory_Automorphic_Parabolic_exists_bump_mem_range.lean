-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_bump_mem_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:34:12.956417+00:00
-- url     : https://prove2.me/submissions/ff312726-c587-4702-b635-09b9a28ae6bd

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_6a.hex_a6.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellSurjective
import Theorems.hex_41.hex_ed.Thm_GroundTheory_Automorphic_Parabolic_exists_cellJacquet_bump
import Theorems.hex_f5.hex_dc.Thm_GroundTheory_Automorphic_Parabolic_indRep_mem_range_cellJacquetMap
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_eb.hex_c8.Thm_GroundTheory_Automorphic_GLnLocal_conj_mem_congruenceSubgroup
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_10.hex_cb.Thm_GroundTheory_Automorphic_Parabolic_coe_cellJacquetMap_apply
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
  {n : ℕ}
variable {β γ : Fin n → ℕ} {w : Equiv.Perm (Fin n)} {W : Type*} [AddCommGroup W] [Module ℂ W]
  {σ : Representation ℂ (levi F n β) W}
variable {Y : Set (GL (Fin n) F)} (hYo : IsOpen Y)
  (hCY : closure (doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ)) ∩ Y = doubleCoset (permGL F w) (blockUpper F n β : Set (GL (Fin n) F))
    (blockUpper F n γ))
  (hYQ : ∀ g ∈ Y, ∀ q ∈ blockUpper F n γ, g * q ∈ Y)
include hYo hCY hYQ
variable (hYP : ∀ p ∈ blockUpper F n β, ∀ g ∈ Y, p * g ∈ Y)
include hYP
namespace GroundTheory.Automorphic.Parabolic
theorem _root_.solution (J : ℕ) {v : W}
    (hv : ∀ p : blockUpper F n β, (p : GL (Fin n) F) ∈ congruenceSubgroup F n J →
      inflateTwist F n β σ p v = v)
    {s : GL (Fin n) F} (hs : s ∈ levi F n γ ⊓ integralGL F n) :
    ∃ χ ∈ LinearMap.range (cellJacquetMap γ w σ hYo hCY),
      (∀ m : levi F n γ, (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) m ≠ 0 →
        ∃ b ∈ cellLeviParabolic F β γ w, ∃ k ∈ levi F n γ ⊓ congruenceSubgroup F n J,
          (m : GL (Fin n) F) = b * s * k) ∧
      (∀ k : levi F n γ, (k : GL (Fin n) F) ∈ congruenceSubgroup F n J →
        (χ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (⟨s, hs.1⟩ * k) = Representation.Coinvariants.mk _ v) := by
  obtain ⟨f, hf, hP1, hP2, c, hc, hP3⟩ := exists_cellJacquet_bump hYo hCY hYP hYQ J hv
  set sM : levi F n γ := ⟨s, hs.1⟩
  refine ⟨c⁻¹ • indRep (cellLeviSub F β γ w) (cellInducing β γ w σ) sM⁻¹
    (cellJacquetMap γ w σ hYo hCY ⟨f, hf⟩), Submodule.smul_mem _ _
      (indRep_mem_range_cellJacquetMap hYo hCY hYQ _ ⟨_, rfl⟩), ?_, ?_⟩
  · intro m hm
    have hm' : cellJacquet γ w σ f ((m : GL (Fin n) F) * s⁻¹) ≠ 0 := by
      intro h0
      apply hm
      show c⁻¹ • (cellJacquetMap γ w σ hYo hCY ⟨f, hf⟩ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (m * sM⁻¹) = 0
      rw [coe_cellJacquetMap_apply]
      show c⁻¹ • cellJacquet γ w σ f ((m : GL (Fin n) F) * s⁻¹) = 0
      rw [h0, smul_zero]
    obtain ⟨b, hb, k, hk, he⟩ := hP1 _ ((levi F n γ).mul_mem m.2 ((levi F n γ).inv_mem hs.1)) hm'
    refine ⟨b, hb, s⁻¹ * k * s, ⟨?_, ?_⟩, ?_⟩
    · exact (levi F n γ).mul_mem ((levi F n γ).mul_mem ((levi F n γ).inv_mem hs.1)
        (Subgroup.mem_inf.1 hk).1) hs.1
    · have := conj_mem_congruenceSubgroup F n ((integralGL F n).inv_mem hs.2)
        (Subgroup.mem_inf.1 hk).2
      simpa using this
    · calc (m : GL (Fin n) F) = ((m : GL (Fin n) F) * s⁻¹) * s := by group
        _ = _ := by rw [he]; group
  · intro k hk
    show c⁻¹ • (cellJacquetMap γ w σ hYo hCY ⟨f, hf⟩ : levi F n γ → Representation.Coinvariants (cellRepA β γ w σ)) (sM * k * sM⁻¹) = _
    rw [coe_cellJacquetMap_apply]
    have hkk : s * (k : GL (Fin n) F) * s⁻¹ ∈ levi F n γ ⊓ congruenceSubgroup F n J :=
      ⟨(levi F n γ).mul_mem ((levi F n γ).mul_mem hs.1 k.2) ((levi F n γ).inv_mem hs.1),
        conj_mem_congruenceSubgroup F n hs.2 hk⟩
    have := hP2 1 _ hkk
    rw [one_mul] at this
    show c⁻¹ • cellJacquet γ w σ f (s * (k : GL (Fin n) F) * s⁻¹) = _
    rw [this, hP3, smul_smul, inv_mul_cancel₀ hc, one_smul]
end GroundTheory.Automorphic.Parabolic
