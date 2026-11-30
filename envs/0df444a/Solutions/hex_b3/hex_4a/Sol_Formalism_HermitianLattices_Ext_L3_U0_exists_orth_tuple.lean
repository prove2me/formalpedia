-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.U0.exists_orth_tuple
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:40:40.01721+00:00
-- url     : https://prove2.me/submissions/2a59b67b-2edc-4500-9aa2-fa4ab06f4be4

import Definitions.hex_96.hex_93.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsPrimitiveNorm
import Definitions.hex_c9.hex_39.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LinearIndependentOfGramDetNeZero
import Definitions.hex_6a.hex_27.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_SpanSInduction
import Definitions.hex_ec.hex_ae.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsOrthTuple
import Theorems.hex_9f.hex_58.Thm_Formalism_HermitianLattices_Ext_L3_U0_mem_spanS
import Theorems.hex_d8.hex_43.Thm_Formalism_HermitianLattices_Ext_L3_U0_smul_mem_spanS
import Theorems.hex_56.hex_92.Thm_Formalism_HermitianLattices_Ext_L3_U0_spanS_induction
import Theorems.hex_fd.hex_ec.Thm_Formalism_HermitianLattices_Ext_L3_U0_int_spanS
import Theorems.hex_b0.hex_39.Thm_Formalism_HermitianLattices_Ext_L3_U0_gram_det_of_le
import Theorems.hex_93.hex_5f.Thm_Formalism_HermitianLattices_Ext_L3_U0_gram_det_cons
import Theorems.hex_56.hex_dd.Thm_Formalism_HermitianLattices_Ext_L3_U0_gram_det_dv
import Theorems.hex_1f.hex_7c.Thm_Formalism_HermitianLattices_Ext_L3_U0_exists_pivot
import Theorems.hex_b0.hex_11.Thm_Formalism_HermitianLattices_Ext_L3_U0_spanS_cons
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_9d.hex_cf.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_eq
import Theorems.hex_c4.hex_c2.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mul_left
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply



set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.U0
open WA
variable {K V : Type*} [Field K] [StarRing K] [AddCommGroup V] [Module K V]
variable {S : Subring K} {π : K} {h : V →ₗ⋆[K] V →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.U0
theorem _root_.solution (hS : IsHermSemilocal S) (hπ : IsUnif S π) (hs : h.IsSymm) :
    ∀ (n : ℕ) (x : Fin n → V), (∀ i j, h (x i) (x j) ∈ S) →
      ¬ Dv S π ((gram h x).det * π⁻¹) →
      ∃ y : Fin n → V, (∀ i j, i ≠ j → h (y i) (y j) = 0) ∧ spanS S y = spanS S x := by
  intro n
  induction n with
  | zero => exact fun x _ _ => ⟨x, fun i => i.elim0, rfl⟩
  | succ n ih =>
    intro x hx hdet
    by_cases hnd : ∃ i j, ¬ Dv S π (h (x i) (x j))
    · obtain ⟨i₀, r, hr, hu⟩ := exists_pivot hS hπ hs x hx hnd
      have hrx : r ∈ spanS S x :=
        Submodule.span_mono (Set.range_comp_subset_range _ _) hr
      have hint := int_spanS hS hx
      generalize hfdef : x i₀ + r = f at hu
      have hf : f ∈ spanS S x := by
        rw [← hfdef]; exact (spanS S x).add_mem (mem_spanS x i₀) hrx
      have hc : ∀ k, h f (x (i₀.succAbove k)) * (h f f)⁻¹ ∈ S := fun k =>
        S.mul_mem (hint f hf _ (mem_spanS x _)) hu.2.2
      let x' : Fin n → V := fun k =>
        x (i₀.succAbove k) - (h f (x (i₀.succAbove k)) * (h f f)⁻¹) • f
      have hx'mem : ∀ k, x' k ∈ spanS S x := fun k =>
        (spanS S x).sub_mem (mem_spanS x _) (smul_mem_spanS (hc k) hf)
      have hfx' : ∀ k, h f (x' k) = 0 := by
        intro k
        have := hu.1
        simp only [x', map_sub, map_smul, smul_eq_mul]
        field_simp
        ring
      have hf0 : f ∈ spanS S (Fin.cons f x' : Fin (n + 1) → V) :=
        mem_spanS (Fin.cons f x' : Fin (n + 1) → V) 0
      have hge1 : ∀ k, x (i₀.succAbove k) ∈ spanS S (Fin.cons f x' : Fin (n + 1) → V) := by
        intro k
        have h1 : x' k ∈ spanS S (Fin.cons f x' : Fin (n + 1) → V) :=
          mem_spanS (Fin.cons f x' : Fin (n + 1) → V) k.succ
        have h2 := Submodule.add_mem _ h1 (smul_mem_spanS (hc k) hf0)
        simpa only [x', sub_add_cancel] using h2
      have hge : ∀ i, x i ∈ spanS S (Fin.cons f x' : Fin (n + 1) → V) := by
        intro i
        rcases Fin.eq_self_or_eq_succAbove i₀ i with rfl | ⟨k, rfl⟩
        · have h1 : r ∈ spanS S (Fin.cons f x' : Fin (n + 1) → V) := by
            refine (Submodule.span_le.mpr ?_) hr
            rintro _ ⟨k, rfl⟩
            exact hge1 k
          have h2 := Submodule.sub_mem _ hf0 h1
          have e : f - r = x i := by rw [← hfdef, add_sub_cancel_right]
          rwa [e] at h2
        · exact hge1 k
      have hspan : spanS S (Fin.cons f x' : Fin (n + 1) → V) = spanS S x := by
        apply le_antisymm
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨i, rfl⟩
          refine Fin.cases ?_ (fun k => ?_) i
          · exact hf
          · exact hx'mem k
        · refine Submodule.span_le.mpr ?_
          rintro _ ⟨i, rfl⟩
          exact hge i
      obtain ⟨c, hcS, hcdet⟩ := gram_det_of_le (h := h) hS hge
      rw [gram_det_cons hs f x' hfx'] at hcdet
      obtain ⟨y', horth, hspan'⟩ := ih x' (fun i j => hint _ (hx'mem i) _ (hx'mem j)) (by
        intro hd
        apply hdet
        have e : (gram h x).det * π⁻¹ = c * h f f * ((gram h x').det * π⁻¹) := by
          rw [hcdet]; ring
        rw [e]
        exact hd.mul_left (S.mul_mem hcS hu.2.1))
      have hfy : ∀ k, h f (y' k) = 0 := by
        intro k
        have h1 : y' k ∈ spanS S x' := by rw [← hspan']; exact mem_spanS y' k
        exact spanS_induction (p := fun v => h f v = 0) (by simp)
          (fun a b ha hb => by rw [map_add, ha, hb, add_zero])
          (fun c _ a ha => by rw [map_smul, ha, smul_zero]) hfx' _ h1
      refine ⟨Fin.cons f y', ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun k => ?_) i <;> refine Fin.cases ?_ (fun l => ?_) j
        · intro hne; exact absurd rfl hne
        · intro _; simpa using hfy l
        · intro _
          simp only [Fin.cons_succ, Fin.cons_zero]
          rw [← show star (h f (y' k)) = h (y' k) f from hs.eq _ _, hfy, star_zero]
        · intro hne
          simp only [Fin.cons_succ]
          exact horth k l fun hkl => hne (by rw [hkl])
      · rw [← hspan, spanS_cons, spanS_cons, hspan']
    · push Not at hnd
      cases n with
      | zero => exact ⟨x, fun i j hij => absurd (by omega : i = j) hij, rfl⟩
      | succ m => exact absurd (gram_det_dv hπ x hnd) hdet
end Formalism.HermitianLattices.Ext.L3.U0
