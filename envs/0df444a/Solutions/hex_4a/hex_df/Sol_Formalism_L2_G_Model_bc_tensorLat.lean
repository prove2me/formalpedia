-- Prove2me | solution 1 for Formalism.L2.G.Model.bc_tensorLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T18:27:19.578135+00:00
-- url     : https://prove2.me/submissions/4cd8a7d0-7ab9-4601-89f3-362edd4990c8

import Definitions.hex_e5.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_MkP
import Definitions.hex_3f.hex_11.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_NablaLTwEqMap
import Theorems.hex_25.hex_ba.Thm_Formalism_L2_G_Model_BC_mem
import Theorems.hex_9b.hex_2f.Thm_Formalism_L2_G_Model_bc_span
import Theorems.hex_b7.hex_8b.Thm_Formalism_L2_G_Model_muS_coe
import Theorems.hex_d9.hex_dc.Thm_Formalism_L2_G_Model_map_blockEmb
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_ab.hex_80.Thm_Formalism_MainNotions_G_LatticeSystems_fn_prod_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems
variable {R K R' K' : Type} [CommRing R] [Field K] [Algebra R K] [CommRing R'] [IsDomain R'] [Field K']
  [Algebra R' K'] (φ : R →+* R') (φK : K →+* K')
  (hφ : ∀ x : R, φK (algebraMap R K x) = algebraMap R' K' (φ x))
include hφ
namespace Formalism.L2.G.Model
theorem _root_.solution {S : Type} [Fintype S] {k n : ℕ} (M : S → Submodule R (MvPolynomial (Fin k × Fin n) K))
    (M' : S → Submodule R' (MvPolynomial (Fin k × Fin n) K'))
    (h : ∀ s, BC (MvPolynomial.map φK) (M s) (M' s)) :
    BC (MvPolynomial.map φK) (tensorLat R K M) (tensorLat R' K' M') := by
  classical
  have h0 := bc_span (muS φ φK hφ (S × (Fin k × Fin n)))
    {P | ∃ F : S → MvPolynomial (Fin k × Fin n) K, (∀ s, F s ∈ M s) ∧ P = ∏ s, blockEmb K s (F s)}
  rw [muS_coe] at h0
  unfold BC at h0 ⊢
  unfold tensorLat
  rw [← h0]
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨F', hF', rfl⟩
    set T : S → Set (MvPolynomial (S × (Fin k × Fin n)) K') :=
      fun s => (fun F => blockEmb K' s (MvPolynomial.map φK F)) '' (M s : Set _) with hT
    have h1 : ∀ s, blockEmb K' s (F' s) ∈ Submodule.span R' (T s) := by
      intro s
      have h2 : M' s ≤ (Submodule.span R' (T s)).comap ((blockEmb K' (k := k) (n := n) s).toLinearMap.restrictScalars R') := by
        rw [h s, Submodule.span_le]
        rintro _ ⟨F, hF, rfl⟩
        exact Submodule.subset_span ⟨F, hF, rfl⟩
      exact h2 (hF' s)
    have h3 := fn_prod_mem (R := R') Finset.univ (fun s => Submodule.span R' (T s))
      (fun s => blockEmb K' s (F' s)) (fun s _ => h1 s)
    rw [Submodule.prod_span] at h3
    refine Submodule.span_mono ?_ h3
    intro P hP
    rw [Set.mem_finsetProd] at hP
    obtain ⟨gf, hgf, rfl⟩ := hP
    have h4 : ∀ s, ∃ F, F ∈ M s ∧ blockEmb K' s (MvPolynomial.map φK F) = gf s := by
      intro s
      obtain ⟨F, hF, hFe⟩ := hgf (Finset.mem_univ s)
      exact ⟨F, hF, hFe⟩
    choose F hF hFe using h4
    refine ⟨∏ s, blockEmb K s (F s), ⟨F, hF, rfl⟩, ?_⟩
    rw [map_prod]
    exact Finset.prod_congr rfl fun s _ => by rw [map_blockEmb, hFe]
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨F, hF, rfl⟩, rfl⟩
    apply Submodule.subset_span
    refine ⟨fun s => MvPolynomial.map φK (F s), fun s => (h s).mem (hF s), ?_⟩
    rw [map_prod]
    exact Finset.prod_congr rfl fun s _ => map_blockEmb φK s (F s)
end Formalism.L2.G.Model
