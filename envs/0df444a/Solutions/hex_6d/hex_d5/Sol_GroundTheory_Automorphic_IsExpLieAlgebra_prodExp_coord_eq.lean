-- Prove2me | solution 1 for GroundTheory.Automorphic.IsExpLieAlgebra.prodExp_coord_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-24T23:55:20.933942+00:00
-- url     : https://prove2.me/submissions/1fda015b-dd03-4241-b8d2-aa784997563b

import Mathlib
import Definitions.hex_2e.hex_b6.Def_GroundTheory_AutomorphicForms_DixmierMalliavinBasic
import Definitions.hex_d2.hex_be.Def_GroundTheory_AutomorphicForms_DixmierMalliavinHaarCoord
import Theorems.hex_c4.hex_ac.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_val_prodExp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open scoped Manifold ContDiff Topology
open NormedSpace Set Filter
set_option linter.unusedSectionVars false
variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
variable {𝔤 : Submodule ℝ 𝔸}
open GroundTheory.Automorphic.IsExpLieAlgebra
variable {G : Subgroup 𝔸ˣ} (h : IsExpLieAlgebra G 𝔤)
namespace GroundTheory.Automorphic.IsExpLieAlgebra
theorem _root_.solution {d : ℕ} (b : Module.Basis (Fin d) ℝ 𝔤) {T : Set (Fin d → ℝ)}
    {ψ : (Fin d → ℝ) → (Fin d → ℝ)} (hψT : ∀ w ∈ T, prodExpCoord b (ψ w) = w)
    (hN : ∀ w ∈ T, prodExpVal (fun i => (b i : 𝔸)) (ψ w) ∈ h.nhdOne) {y : G}
    (hy : ((y : 𝔸ˣ) : 𝔸) ∈ h.nhdOne) (hyT : logCoord b ((y : 𝔸ˣ) : 𝔸) ∈ T) :
    h.prodExp (⇑b) (ψ (logCoord b ((y : 𝔸ˣ) : 𝔸))) = y := by
  set w := logCoord b ((y : 𝔸ˣ) : 𝔸)
  set z := ψ w
  have hz : logCoord b (prodExpVal (fun i => (b i : 𝔸)) z) = w := hψT w hyT
  have hPz : (((h.prodExp (⇑b) z : G) : 𝔸ˣ) : 𝔸) = prodExpVal (fun i => (b i : 𝔸)) z :=
    h.val_prodExp _ z
  have hzN : (((h.prodExp (⇑b) z : G) : 𝔸ˣ) : 𝔸) ∈ h.nhdOne := hPz ▸ hN w hyT
  have h1 := h.symm_mem_lie hzN
  have h2 := h.symm_mem_lie hy
  have e1 : subspaceProj 𝔤 ((expPartialHomeomorph ℝ 𝔸).symm
      (((h.prodExp (⇑b) z : G) : 𝔸ˣ) : 𝔸)) =
      subspaceProj 𝔤 ((expPartialHomeomorph ℝ 𝔸).symm ((y : 𝔸ˣ) : 𝔸)) := by
    apply b.equivFun.toContinuousLinearEquiv.injective
    rw [hPz]; exact hz
  have e2 := congrArg Subtype.val e1
  rw [subspaceProj_of_mem h1, subspaceProj_of_mem h2] at e2
  have e3 := congrArg exp e2
  rw [h.exp_symm hzN, h.exp_symm hy] at e3
  exact Subtype.ext (Units.ext e3)
end GroundTheory.Automorphic.IsExpLieAlgebra
