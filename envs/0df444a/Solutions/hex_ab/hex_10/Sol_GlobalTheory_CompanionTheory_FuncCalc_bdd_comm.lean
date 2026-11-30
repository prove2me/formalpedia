-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FuncCalc.bdd_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T23:38:11.787148+00:00
-- url     : https://prove2.me/submissions/79920005-d1f2-4bbc-9c37-916ec69949ba

import Mathlib
import Definitions.hex_e5.hex_53.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_FriedrichsKernels_Friedrichs
import Definitions.hex_8b.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteFourierCoefficients
import Theorems.hex_20.hex_7b.Thm_GlobalTheory_CompanionTheory_FuncCalc_res_val
import Theorems.hex_74.hex_de.Thm_GlobalTheory_CompanionTheory_FuncCalc_bdd_adjoint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ZeroAtInfty InnerProductSpace ComplexConjugate
open Complex Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FuncCalc
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : Submodule ℂ H} {Ω : M →ₗ[ℂ] M} {T : H →L[ℂ] H}
namespace GlobalTheory.CompanionTheory.FuncCalc
theorem _root_.solution (hd : Dense (M : Set H)) (hs : ∀ x y : M, ⟪(Ω x : H), y⟫_ℂ = ⟪(x : H), Ω y⟫_ℂ)
    (h3 : ∀ x : M, ∃ v : M, (v : H) = T x ∧ (v : H) + (Ω (Ω v) : H) = x)
    (h4 : ∀ x : M, T ((x : H) + (Ω (Ω x) : H)) = x) (Z : H →L[ℂ] H)
    (hZ : ∀ x v : M, (v : H) = T x → Z x = (Ω v : H) - I • (v : H)) (S : H →L[ℂ] H)
    (hS : ∀ x : M, ∃ v : M, (v : H) = S x ∧ (Ω v : H) = S (Ω x)) :
    Commute Z S ∧ Commute (ContinuousLinearMap.adjoint Z) S := by
  have hA := bdd_adjoint hd hs h3 h4 Z hZ
  have hST : ∀ (x p v s : M), (p : H) = S x → (v : H) = T x → (s : H) = S v → (s : H) = T p := by
    intro x p v s hp hv hs'
    obtain ⟨s', hs1, hs2⟩ := hS v
    have hss : s' = s := Subtype.ext (hs1.trans hs'.symm)
    subst hss
    obtain ⟨t, ht1, ht2⟩ := hS (Ω v)
    have hts : t = Ω s' := Subtype.ext (ht1.trans hs2.symm)
    subst hts
    have hx := res_val h3 x v hv
    have : (p : H) = (s' : H) + Ω (Ω s') := by
      rw [hp, ← hx, map_add, ← hs1, ht2]
    have h5 := h4 s'
    rw [← this] at h5
    exact h5.symm
  have key : ∀ (A B : H →L[ℂ] H), (∀ x : M, A x = B x) → A = B := fun A B h =>
    ContinuousLinearMap.coeFn_injective (Continuous.ext_on hd A.continuous B.continuous
      (fun x hx => h ⟨x, hx⟩))
  constructor
  · refine key _ _ fun x => ?_
    obtain ⟨v, hv, -⟩ := h3 x
    obtain ⟨p, hp, -⟩ := hS x
    obtain ⟨s, hs1, hs2⟩ := hS v
    have := hST x p v s hp hv hs1
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← hp, hZ _ _ this, hZ _ _ hv,
      map_sub, map_smul, hs2, hs1]
  · refine key _ _ fun x => ?_
    obtain ⟨v, hv, -⟩ := h3 x
    obtain ⟨p, hp, -⟩ := hS x
    obtain ⟨s, hs1, hs2⟩ := hS v
    have := hST x p v s hp hv hs1
    rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ← hp, hA _ _ this, hA _ _ hv,
      map_add, map_smul, hs2, hs1]
end GlobalTheory.CompanionTheory.FuncCalc
