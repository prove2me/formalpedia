-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Crv.SplitProj.split_proj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T10:38:33.062387+00:00
-- url     : https://prove2.me/submissions/0f0c71dd-6869-4acf-a92c-93ee029795b1

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_e6.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigenProjectorsSplitAction
import Theorems.hex_a3.hex_56.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_exists_sum_tmul
import Theorems.hex_96.hex_3b.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_splitMap_tmul
import Theorems.hex_17.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_actMap_tmul
import Theorems.hex_5c.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SplitProj_smul_mem_of_isBun

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
open GlobalTheory.CompanionTheory.Ar.Crv
namespace GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
theorem _root_.solution : ∀ (K : Type) [Field K] (C : ACurve K) (V : Type) [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (L : C.I → AddSubgroup V) (O k S : Type) [CommRing O] [Field k]
    [Algebra k K] [Fintype S] [DecidableEq S] (χ : S → (O →+* k)), IsSplit χ →
    (∀ i (c : k), C.v i (algebraMap k K c) ≤ 1) → ∀ ρ : O →+* Module.End K V, IsBun C L →
    (∀ a, IsHom C L L (ρ a)) →
    ∃ e : S → Module.End K V, (∀ s, IsHom C L L (e s)) ∧
      (∀ s x, e s x ∈ (eig (fun a => ρ a) (fun a => algebraMap k K (χ s a)))) ∧
      (∀ s, ∀ x ∈ (eig (fun a => ρ a) (fun a => algebraMap k K (χ s a))), e s x = x) ∧
      (∀ x, ∑ s, e s x = x) ∧
      ∀ s, ∃ (m : ℕ) (c : Fin m → k) (a : Fin m → O),
        (∀ t, ∑ j, c j * χ t (a j) = if t = s then 1 else 0) ∧
        e s = ∑ j, algebraMap k K (c j) • ρ (a j) := by
  intro K _ C V _ _ _ L O k S _ _ _ _ _ χ hχ hk ρ hL hρ
  have hinj : Function.Injective (splitMap χ) := hχ.1
  have hsurj : Function.Surjective (splitMap χ) := hχ.2
  choose z hz using fun s : S => hsurj (Pi.single s 1)
  choose m c a hza using fun s : S => exists_sum_tmul (z s)
  have he : ∀ s, actMap (k := k) ρ (z s) = ∑ j, algebraMap k K (c s j) • ρ (a s j) := by
    intro s
    rw [hza s, map_sum]
    exact Finset.sum_congr rfl fun j _ => actMap_tmul ρ _ _
  have hcoef : ∀ s t, ∑ j, c s j * χ t (a s j) = if t = s then 1 else 0 := by
    intro s t
    have h := congrFun (hz s) t
    rw [hza s, map_sum, Finset.sum_apply] at h
    simp only [splitMap_tmul] at h
    rw [h, Pi.single_apply]
  have hmul : ∀ s b, ρ b * actMap (k := k) ρ (z s) =
      algebraMap k K (χ s b) • actMap (k := k) ρ (z s) := by
    intro s b
    have h : ((1 : k) ⊗ₜ[ℤ] b) * z s = (χ s b ⊗ₜ[ℤ] (1 : O)) * z s := by
      apply hinj
      rw [map_mul, map_mul, hz s]
      funext t
      simp only [Pi.mul_apply, splitMap_tmul, Pi.single_apply]
      by_cases hts : t = s
      · subst hts; simp
      · simp [hts]
    have h' := congrArg (actMap (k := k) ρ) h
    rw [map_mul, map_mul, actMap_tmul, actMap_tmul] at h'
    simpa using h'
  have hsum : ∑ s, actMap (k := k) ρ (z s) = 1 := by
    have h : ∑ s, z s = 1 := by
      apply hinj
      rw [map_sum, map_one]
      simp only [hz]
      funext t
      simp [Finset.sum_apply, Pi.single_apply]
    rw [← map_sum, h, map_one]
  refine ⟨fun s => actMap (k := k) ρ (z s), ?_, ?_, ?_, ?_, ?_⟩
  · intro s i x hx
    show actMap (k := k) ρ (z s) x ∈ L i
    rw [he s, LinearMap.sum_apply]
    exact sum_mem fun j _ => smul_mem_of_isBun C hL i (hk i _) (hρ _ i x hx)
  · intro s x
    simp only [eig, Submodule.mem_iInf, LinearMap.mem_ker]
    intro b
    have h := congrArg (fun f : Module.End K V => f x) (hmul s b)
    simpa [sub_eq_zero] using h
  · intro s x hx
    simp only [eig, Submodule.mem_iInf, LinearMap.mem_ker] at hx
    have hx' : ∀ b, ρ b x = algebraMap k K (χ s b) • x := fun b => by
      simpa [sub_eq_zero] using hx b
    show actMap (k := k) ρ (z s) x = x
    rw [he s, LinearMap.sum_apply]
    have : ∀ j, (algebraMap k K (c s j) • ρ (a s j)) x =
        algebraMap k K (c s j * χ s (a s j)) • x := fun j => by
      rw [LinearMap.smul_apply, hx', smul_smul, map_mul]
    simp only [this]
    rw [← Finset.sum_smul, ← map_sum, hcoef s s]
    simp
  · intro x
    have h := congrArg (fun f : Module.End K V => f x) hsum
    simpa [LinearMap.sum_apply] using h
  · intro s
    exact ⟨m s, c s, a s, hcoef s, he s⟩
end GlobalTheory.CompanionTheory.Ar.Crv.SplitProj
