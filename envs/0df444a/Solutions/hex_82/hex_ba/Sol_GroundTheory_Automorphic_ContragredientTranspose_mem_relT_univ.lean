-- Prove2me | solution 1 for GroundTheory.Automorphic.ContragredientTranspose.mem_relT_univ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T07:56:34.746462+00:00
-- url     : https://prove2.me/submissions/20dcb510-d99e-429e-8a63-8db4e1534535

import Mathlib
import Definitions.hex_3b.hex_3a.Def_GroundTheory_AutomorphicForms_WhittakerOrbit
import Definitions.hex_1d.hex_13.Def_GroundTheory_AutomorphicForms_WhittakerCriterion
import Definitions.hex_1d.hex_7b.Def_GroundTheory_AutomorphicForms_WhittakerGroups
import Definitions.hex_52.hex_94.Def_GroundTheory_AutomorphicForms_WhittakerDistribution
import Definitions.hex_90.hex_e1.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_MatrixSimilarity
import Definitions.hex_05.hex_8a.Def_GroundTheory_AutomorphicForms_ContragredientTranspose_GelfandKazhdan
import Theorems.hex_1b.hex_c3.Thm_GroundTheory_Automorphic_ContragredientTranspose_transposeHomeo_apply
import Theorems.hex_61.hex_b1.Thm_GroundTheory_Automorphic_ContragredientTranspose_mem_relT_sup_vanishingOn
import Theorems.hex_ca.hex_5f.Thm_GroundTheory_Automorphic_ContragredientTranspose_continuous_charCoeffs
import Theorems.hex_5d.hex_ed.Thm_GroundTheory_Automorphic_ContragredientTranspose_charCoeffs_smul
import Theorems.hex_ea.hex_70.Thm_GroundTheory_Automorphic_ContragredientTranspose_charCoeffs_transposeGL
import Theorems.hex_ed.hex_60.Thm_GroundTheory_Automorphic_ContragredientTranspose_charpoly_eq_of_charCoeffs_eq
import Theorems.hex_2e.hex_a9.Thm_GroundTheory_Automorphic_ContragredientTranspose_exists_countable_conj_charpoly
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_6a.hex_a7.Thm_GroundTheory_Automorphic_Whittaker_indicator_mul_mem
import Theorems.hex_5b.hex_b2.Thm_GroundTheory_Automorphic_Whittaker_mem_of_forall_fiber
import Theorems.hex_df.hex_e6.Thm_GroundTheory_Automorphic_Whittaker_sub_mem_relSpan
import Theorems.hex_f1.hex_31.Thm_GroundTheory_Automorphic_Whittaker_transl_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Whittaker.transl_apply


attribute [local simp] GroundTheory.Automorphic.ContragredientTranspose.transposeHomeo_apply

set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ContragredientTranspose
open Set Filter Topology MulAction Matrix GroundTheory.Automorphic.Whittaker
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
namespace GroundTheory.Automorphic.ContragredientTranspose
theorem _root_.solution {g : GL (Fin n) F → ℂ}
    (hg : g ∈ locallyConstantCompactSupport (GL (Fin n) F) ℂ ℂ) :
    g ∈ relT (univ : Set (GL (Fin n) F)) := by
  classical
  have : TotallyDisconnectedSpace F := totallyDisconnectedSpace_localField
  refine mem_of_forall_fiber isClosed_univ continuous_charCoeffs ?_ ?_ ⟨hg, subset_univ _⟩ ?_
  · rintro j ⟨-, hj⟩
    have : j = 0 := funext fun x => hj x (mem_univ x)
    rw [this]
    exact zero_mem _
  · intro V hV w hw
    set φ : GL (Fin n) F → ℂ := (charCoeffs ⁻¹' V).indicator 1 with hφ
    have hφc : IsClopen (charCoeffs ⁻¹' V : Set (GL (Fin n) F)) := hV.preimage continuous_charCoeffs
    let m : (GL (Fin n) F → ℂ) →ₗ[ℂ] (GL (Fin n) F → ℂ) :=
      { toFun := fun w x => φ x * w x
        map_add' := fun a b => funext fun x => mul_add _ _ _
        map_smul' := fun c a => by
          funext x
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
          ring }
    have hφs : ∀ (h : ConjAct (GL (Fin n) F)) x, φ (h • x) = φ x := fun h x => by
      simp only [hφ, Set.indicator, mem_preimage, charCoeffs_smul, Pi.one_apply]
    have hφτ : ∀ x, φ (transposeGL x) = φ x := fun x => by
      simp only [hφ, Set.indicator, mem_preimage, charCoeffs_transposeGL, Pi.one_apply]
    suffices relT (univ : Set (GL (Fin n) F)) ≤ (relT univ).comap m from this hw
    refine sup_le (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
    · rintro _ ⟨k, f, hf, rfl⟩
      have hf' : (fun x => φ x * f x) ∈ supportedIn (univ : Set (GL (Fin n) F)) :=
        indicator_mul_mem hφc hf
      have e : m (transl k f - (1 : ConjAct (GL (Fin n) F) →* ℂ) k • f) =
          transl k (fun x => φ x * f x) - (1 : ConjAct (GL (Fin n) F) →* ℂ) k •
            (fun x => φ x * f x) := by
        funext x
        simp only [m, LinearMap.coe_mk, AddHom.coe_mk, Pi.sub_apply,
          transl_apply, MonoidHom.one_apply, one_smul, hφs]
        ring
      show m _ ∈ relT univ
      rw [e]
      exact le_sup_left (b := tauSpan univ) (sub_mem_relSpan _ k hf')
    · rintro _ ⟨f, hf, rfl⟩
      have hf' : (fun x => φ x * f x) ∈ supportedIn (univ : Set (GL (Fin n) F)) :=
        indicator_mul_mem hφc hf
      have e : m (f + fun x => f (transposeGL x)) =
          (fun x => φ x * f x) + fun x => (fun x => φ x * f x) (transposeGL x) := by
        funext x
        simp only [m, LinearMap.coe_mk, AddHom.coe_mk, Pi.add_apply, hφτ]
        ring
      show m _ ∈ relT univ
      rw [e]
      exact le_sup_right (a := relSpan (1 : ConjAct (GL (Fin n) F) →* ℂ) univ)
        (Submodule.subset_span ⟨_, hf', rfl⟩)
  · intro y
    have hZ : IsClosed ((univ : Set (GL (Fin n) F)) ∩ charCoeffs ⁻¹' {y}) :=
      isClosed_univ.inter (isClosed_singleton.preimage continuous_charCoeffs)
    by_cases hne : ((univ : Set (GL (Fin n) F)) ∩ charCoeffs ⁻¹' {y}).Nonempty
    · obtain ⟨x₁, -, hx₁⟩ := hne
      obtain ⟨s, hs, hsx⟩ :=
        exists_countable_conj_charpoly (n := n) (x₁ : Matrix (Fin n) (Fin n) F).charpoly
      refine mem_relT_sup_vanishingOn hZ (fun h x hx => ⟨mem_univ _, ?_⟩)
        (fun x => ?_) hs ?_ ⟨hg, subset_univ _⟩
      · have : charCoeffs (h • x) = y := (charCoeffs_smul h x).trans hx.2
        exact this
      · simp only [mem_inter_iff, mem_univ, true_and, mem_preimage, mem_singleton_iff,
          charCoeffs_transposeGL]
      · rintro x ⟨-, hx⟩
        have hxy : charCoeffs x = charCoeffs x₁ := (hx : charCoeffs x = y).trans hx₁.symm
        obtain ⟨y', hy's, g', hg'⟩ := hsx x (charpoly_eq_of_charCoeffs_eq hxy)
        refine mem_iUnion₂.2 ⟨y', hy's, ConjAct.toConjAct g', ?_⟩
        show ConjAct.toConjAct g' • y' = x
        rw [ConjAct.toConjAct_smul, hg']
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne]
      refine mem_relT_sup_vanishingOn isClosed_empty (fun _ _ hx => hx.elim) (fun x => ?_)
        countable_empty (empty_subset _) ⟨hg, subset_univ _⟩
      simp
end GroundTheory.Automorphic.ContragredientTranspose
