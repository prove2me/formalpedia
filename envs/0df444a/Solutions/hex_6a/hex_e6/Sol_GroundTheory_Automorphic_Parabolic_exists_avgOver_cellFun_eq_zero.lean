-- Prove2me | solution 1 for GroundTheory.Automorphic.Parabolic.exists_avgOver_cellFun_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T08:19:50.264483+00:00
-- url     : https://prove2.me/submissions/e0e61b1f-acc5-4973-ac97-81c07de82327

import Mathlib
import Definitions.hex_61.hex_4f.Def_GroundTheory_AutomorphicForms_GeometricLemmaJacquetCell
import Definitions.hex_b5.hex_eb.Def_GroundTheory_AutomorphicForms_InductionJacquet
import Definitions.hex_b8.hex_fe.Def_GroundTheory_AutomorphicForms_GeometricLemmaCellKernel
import Theorems.hex_5a.hex_f9.Thm_GroundTheory_Automorphic_Parabolic_isCompact_subgroupOf_cellUnipotent
import Theorems.hex_09.hex_3b.Thm_GroundTheory_Automorphic_Parabolic_isOpen_subgroupOf_cellUnipotent
import Theorems.hex_a0.hex_a4.Thm_GroundTheory_Automorphic_Parabolic_coinvariantsKer_mono
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_24.hex_23.Thm_GroundTheory_Automorphic_Parabolic_avgOver_comp_linearMap
import Theorems.hex_a9.hex_e2.Thm_GroundTheory_Automorphic_Parabolic_avgOver_comp_mul_left
import Theorems.hex_70.hex_25.Thm_GroundTheory_Automorphic_Parabolic_avgOver_eq_smul_avgOver_inf
import Theorems.hex_b3.hex_12.Thm_GroundTheory_Automorphic_Parabolic_avgOver_mul_left_eq
import Theorems.hex_88.hex_d6.Thm_GroundTheory_Automorphic_Parabolic_avgOver_mul_right
import Theorems.hex_45.hex_6f.Thm_GroundTheory_Automorphic_Parabolic_cellUnipotent_le_unipotentRadical
import Theorems.hex_5b.hex_96.Thm_GroundTheory_Automorphic_Parabolic_exists_compactOpen_subgroupOf
import Theorems.hex_32.hex_71.Thm_GroundTheory_Automorphic_Parabolic_exists_unipotentCompactG_of_isCompact
import Theorems.hex_f7.hex_95.Thm_GroundTheory_Automorphic_Parabolic_isClosed_cellUnipotent
import Theorems.hex_dc.hex_59.Thm_GroundTheory_Automorphic_Parabolic_isSmooth_cellRepA
import Theorems.hex_d7.hex_fb.Thm_GroundTheory_Automorphic_Parabolic_le_rightStab_avgOver
import Theorems.hex_96.hex_05.Thm_GroundTheory_Automorphic_Parabolic_relIndex_inf_ne_zero
import Theorems.hex_a8.hex_9d.Thm_GroundTheory_Automorphic_Parabolic_sub_avgOver_mem_span
import Theorems.hex_26.hex_39.Thm_GroundTheory_Automorphic_Parabolic_unipotentCompactG_mono
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_74.hex_d2.Thm_GroundTheory_Automorphic_exists_mem_coinvariantsKer
import Theorems.hex_5a.hex_e1.Thm_GroundTheory_Automorphic_fixedProj_apply_of_mem_coinvariantsKer
import Theorems.hex_36.hex_23.Thm_GroundTheory_Automorphic_fixedProj_eq_iff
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
    {f : parabolicIndSpace F n β σ} (hf : f ∈ supportedIn σ Y) {t : GL (Fin n) F}
    (ht : t ∈ levi F n γ) (h0 : cellJacquet γ w σ f t = 0) :
    ∃ e : ℕ, CellSupp γ w σ f t (unipotentCompactG γ e) ∧
      avgOver (unipotentCompactG γ e) (cellFun w σ f t) 1 = 0 := by
  set A := cellUnipotent F β γ w
  set θ := cellRepA β γ w σ
  set h := cellFun w σ f t
  obtain ⟨e, he⟩ := exists_cellSupp σ hYo hCY hf ht
  have hK := isCellCompact_unipotentCompactG (F := F) (γ := γ) e
  set v := avgOver (unipotentCompactG γ e) h 1

  have hv : v ∈ Representation.Coinvariants.ker θ := by
    have h1 := cellJacquet_eq_cellEv σ hYo hCY hf ht hK he
    rw [h0] at h1
    unfold cellEv at h1
    have hc : ((cellNorm F β γ w (unipotentCompactG γ e) : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (cellNorm_pos (w := w) (β := β) hK).ne'
    have h2 : Representation.Coinvariants.mk θ v = 0 :=
      (smul_eq_zero.1 h1.symm).resolve_left hc
    exact (Representation.Coinvariants.mk_eq_zero _).1 h2
  obtain ⟨A', hA'c, hA'o, hvA'⟩ := exists_mem_coinvariantsKer θ
    (fun s => exists_compactOpen_subgroupOf isClosed_cellUnipotent
      cellUnipotent_le_unipotentRadical s) hv

  obtain ⟨e₁, he₁⟩ := exists_unipotentCompactG_of_isCompact (γ := γ)
    (hA'c.image continuous_subtype_val)
    (by rintro _ ⟨x, -, rfl⟩; exact cellUnipotent_le_unipotentRadical x.2)
  set e' := max e e₁
  have hK' := isCellCompact_unipotentCompactG (F := F) (γ := γ) e'
  have hKK' : unipotentCompactG (F := F) γ e ≤ unipotentCompactG γ e' :=
    unipotentCompactG_mono (le_max_left _ _)
  have hf' : AvgFinite (unipotentCompactG γ e) h := avgFinite_cellFun σ f t hK.2.1
  have hhA : ∀ a : A, ∀ y, h ((a : GL (Fin n) F) * y) = θ a (h y) := cellFun_mul_left σ f t
  refine ⟨e', he.mono hKK', ?_⟩
  rw [avgOver_eq_smul_avgOver_inf (A := A) hKK' hf' (hK.relIndex_ne_zero hK')
    (fun y hy hy0 => he y (hK'.1 hy) hy0)]

  set B : Subgroup A := (unipotentCompactG (F := F) γ e').subgroupOf A
  have hBc : IsCompact (B : Set A) := isCompact_subgroupOf_cellUnipotent e'
  have hBo : IsOpen (B : Set A) := isOpen_subgroupOf_cellUnipotent e'
  set h' := avgOver (unipotentCompactG γ e) h
  have hh' : ∀ a : A, ∀ y, h' ((a : GL (Fin n) F) * y) = θ a (h' y) :=
    fun a y => avgOver_mul_left_eq (fun a => θ a) hhA hf' a y
  have hfin' : AvgFinite (unipotentCompactG γ e' ⊓ A) h' := by
    have h2 : (unipotentCompactG (F := F) γ e ⊓ A).relIndex (unipotentCompactG γ e' ⊓ A) ≠ 0 :=
      relIndex_inf_ne_zero (hK.relIndex_ne_zero hK')
    intro h0
    exact h2 (Nat.eq_zero_of_zero_dvd (h0 ▸ Subgroup.relIndex_dvd_of_le_left _
      (le_trans inf_le_left (le_rightStab_avgOver hf'))))
  have : LocallyCompactSpace A := isClosed_cellUnipotent.isClosedEmbedding_subtypeVal.locallyCompactSpace
  set u := avgOver (unipotentCompactG γ e' ⊓ A) h' 1
  have hu : u ∈ fixedVectors θ B := by
    intro b hb
    have hbK : (b : GL (Fin n) F) ∈ unipotentCompactG γ e' ⊓ A :=
      ⟨Subgroup.mem_subgroupOf.1 hb, b.2⟩
    show θ b (avgOver (unipotentCompactG γ e' ⊓ A) h' 1) = avgOver (unipotentCompactG γ e' ⊓ A) h' 1
    rw [← avgOver_comp_linearMap hfin']
    have : (fun y => θ b (h' y)) = fun y => h' ((b : GL (Fin n) F) * y) := by
      funext y
      rw [hh']
    rw [this, avgOver_comp_mul_left, show (b : GL (Fin n) F) * 1 = 1 * (b : GL (Fin n) F) by group,
      avgOver_mul_right hfin' hbK]
  have hsub : v - u ∈ coinvariantsKer θ B := by
    have hspan := sub_avgOver_mem_span hfin'
    have hev := Submodule.mem_map_of_mem (f := LinearMap.proj (R := ℂ) (φ := fun _ : GL (Fin n) F => W) 1) hspan
    rw [Submodule.map_span] at hev
    refine Submodule.span_le.2 ?_ hev
    rintro _ ⟨g, ⟨k, hk, rfl⟩, rfl⟩
    have hkA : (k : GL (Fin n) F) ∈ A := (Subgroup.mem_inf.1 hk).2
    have hkB : (⟨k, hkA⟩ : A) ∈ B := Subgroup.mem_subgroupOf.2 (Subgroup.mem_inf.1 hk).1
    simp only [LinearMap.proj_apply, Pi.sub_apply, one_mul]
    have : h' k = θ ⟨k, hkA⟩ (h' 1) := by
      have := hh' ⟨k, hkA⟩ 1
      rwa [mul_one] at this
    rw [this]
    exact sub_mem_coinvariantsKer hkB _
  have hproj : (fixedProj θ (isSmooth_cellRepA hσ) hBc hBo v : W) = u := by
    have := (fixedProj_eq_iff (isSmooth_cellRepA hσ) hBc hBo (w := ⟨u, hu⟩)).2 hsub
    rw [this]
  have hA'B : A' ≤ B := fun x hx => Subgroup.mem_subgroupOf.2
    (unipotentCompactG_mono (le_max_right _ _) (he₁ ⟨x, hx, rfl⟩))
  have hzero := fixedProj_apply_of_mem_coinvariantsKer (isSmooth_cellRepA hσ) hBc hBo
    (coinvariantsKer_mono hA'B hvA')
  rw [← hproj, hzero]
  simp
end GroundTheory.Automorphic.Parabolic
