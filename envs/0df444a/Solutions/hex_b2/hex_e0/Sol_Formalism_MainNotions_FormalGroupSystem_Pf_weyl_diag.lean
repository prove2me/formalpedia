-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.weyl_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T20:56:17.716236+00:00
-- url     : https://prove2.me/submissions/bd6e6008-ba5c-4a9e-9f58-497759e70259

import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_b1.hex_c5.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Wlocal
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_8e.hex_f4.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_GShiftRowGenMonomial
import Theorems.hex_bb.hex_3b.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_g_applyWord
import Theorems.hex_87.hex_c0.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_dom_dualWeyl
import Theorems.hex_84.hex_ff.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_weight_ind
import Theorems.hex_a0.hex_5d.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_diag_const
import Theorems.hex_61.hex_57.Thm_Formalism_G0_AllButLESmithP_key
import Theorems.hex_89.hex_2b.Thm_Formalism_G0_TopsConditionalProbabilityWindows_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_44.hex_78.Thm_Formalism_GradedWeylDivisibility_weylLeDual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility MvPolynomial Formalism.MainNotions.G.LatticeSystems
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (O Kf : Type) [CommRing O] [IsDomain O] [Field Kf] [Algebra O Kf] (k r : ℕ) (ν : Fin k → ℕ)
    (hν : Antitone ν) (w : O) (hw : algebraMap O Kf w ≠ 0) (f : MvPolynomial (Fin k × Fin k) O)
    (hf : f ∈ weyl O k k le_rfl ν) :
    (algebraMap O Kf w) ^ (∑ t : Fin k with t.val < r, ν t) •
        rowAct Kf (lb_D k r (algebraMap O Kf w)) (map (algebraMap O Kf) f) ∈
      Submodule.map (mapAlgHom (Algebra.ofId O Kf)).toLinearMap (weyl O k k le_rfl ν) := by
  classical
  set c : Kf := algebraMap O Kf w with hc
  set N : ℕ := ∑ t : Fin k with t.val < r, ν t with hN
  have hmap : ∀ f : MvPolynomial (Fin k × Fin k) O,
      (mapAlgHom (Algebra.ofId O Kf)).toLinearMap f = map (algebraMap O Kf) f := fun f => rfl
  let T : MvPolynomial (Fin k × Fin k) O →ₗ[O] MvPolynomial (Fin k × Fin k) Kf :=
    ((LinearMap.lsmul Kf _ (c ^ N)).restrictScalars O) ∘ₗ
      ((rowAct Kf (n := k) (lb_D k r c)).toLinearMap.restrictScalars O) ∘ₗ
      (mapAlgHom (Algebra.ofId O Kf)).toLinearMap
  have key : weyl O k k le_rfl ν ≤
      (Submodule.map (mapAlgHom (Algebra.ofId O Kf)).toLinearMap (weyl O k k le_rfl ν)).comap T := by
    unfold weyl
    rw [Submodule.span_le]
    rintro _ ⟨wd, rfl⟩
    set Wd := applyWord O wd (Formalism.GradedWeylDivisibility.hw O (le_refl k) ν) with hWd
    have hWmem : Wd ∈ weyl O k k le_rfl ν := Submodule.subset_span ⟨wd, rfl⟩
    show c ^ N • rowAct Kf (lb_D k r c) (map (algebraMap O Kf) Wd) ∈
      Submodule.map (mapAlgHom (Algebra.ofId O Kf)).toLinearMap (weyl O k k le_rfl ν)
    by_cases h0 : Wd = 0
    · rw [h0, map_zero, map_zero, smul_zero]
      exact Submodule.zero_mem _
    · obtain ⟨d, hd⟩ := ne_zero_iff.mp h0
      obtain ⟨z, hz⟩ := g_applyWord (ht := fun a : Fin k => if a.val < r then (1 : ℤ) else 0) O (le_refl k) ν hν wd
      have hπ : ∀ d' ∈ (map (algebraMap O Kf) Wd).support, piR r d' = piR r d := by
        intro d' hd'
        have h1 : coeff d' Wd ≠ 0 := by
          intro h
          rw [mem_support_iff, coeff_map, h, map_zero] at hd'
          exact hd' rfl
        have e1 := hz h1
        have e2 := hz hd
        rw [weight_ind] at e1 e2
        exact_mod_cast e1.trans e2.symm
      have hle : piR r d ≤ N :=
        dom_dualWeyl O k k ν Wd (weylLeDual O k k le_rfl ν hν hWmem) r d (mem_support_iff.2 hd)
      rw [diag_const r c _ _ hπ, smul_smul]
      refine ⟨w ^ (N - piR r d) • Wd, Submodule.smul_mem _ _ hWmem, ?_⟩
      rw [map_smul, hmap, ← algebraMap_smul Kf (w ^ (N - piR r d)), map_pow, ← hc]
      congr 1
      have h4 : c ^ N = c ^ (N - piR r d) * c ^ (piR r d) := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [h4, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hw), mul_one]
  exact key hf
end Formalism.MainNotions.FormalGroupSystem.Pf
