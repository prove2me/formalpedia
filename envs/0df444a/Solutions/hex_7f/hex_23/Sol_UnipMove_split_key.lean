-- Prove2me | solution 1 for UnipMove.split_key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:03:48.655796+00:00
-- url     : https://prove2.me/submissions/4e87611c-a547-4b8b-a5cf-7ee4a9bae3ae

import Definitions.hex_26.hex_7f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_KatoClassHeckeEulerFactorRelation
import Definitions.hex_ad.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_LminorSubmatrixCastSucc
import Definitions.hex_a1.hex_c5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FundamentalDomainExtension_UnipotentMoves_AprojEqZeroOfUz
import Theorems.hex_f9.hex_a1.Thm_UnipMove_AffineProjectionSplitting_lineV_mem_Iperp
import Theorems.hex_96.hex_37.Thm_UnipMove_AffineProjectionSplitting_Iperp_sub
import Theorems.hex_51.hex_27.Thm_UnipMove_AffineProjectionSplitting_Iperp_smul
import Theorems.hex_55.hex_8e.Thm_UnipMove_AffineProjectionSplitting_aproj_eq_zero_of_Uz
import Theorems.hex_07.hex_ed.Thm_UnipMove_AffineProjectionSplitting_ucomp_smul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UnipMove
open ReciprocityTheory.ChartRestriction.G.FD NumberField Complex
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace UnipMove
theorem _root_.solution {r : ℕ} {X : DataX E r} {ξ : Fin r → E} (hξ : herm X.Gm ξ ξ = 0)
    {z1 z : Frame X.Ψ r} {δ : X.Ψ → (Fin r → ℂ) →ₗ[ℂ] ℂ}
    (hap : ∀ u ∈ X.Iperp ξ, X.aproj z ξ u = X.aproj z1 ξ u - X.lineV ξ (fun τ => δ τ (X.ucomp z1 ξ u τ)))
    (hJ : ∀ u ∈ X.Uz z1 ξ, X.ucomp z ξ (X.Jz z1 u) = X.Jz z (X.ucomp z ξ u))
    {v : X.Ψ → Fin r → ℂ} (hv : v ∈ X.Iperp ξ) (c : ℂ)
    (h1 : X.Jz z1 (X.ucomp z1 ξ v) = c • X.ucomp z1 ξ v) :
    X.Jz z (X.ucomp z ξ v) = c • X.ucomp z ξ v := by
  have hwI : X.ucomp z1 ξ v ∈ X.Iperp ξ :=
    AffineProjectionSplitting.Iperp_sub X.toData ξ hv (AffineProjectionSplitting.lineV_mem_Iperp X.toData ξ hξ _)
  have hUz : X.ucomp z1 ξ v ∈ X.Uz z1 ξ := by
    simp only [Data.Uz, Set.mem_setOf_eq]
    refine ⟨hwI, ?_⟩
    rw [h1]
    exact AffineProjectionSplitting.Iperp_smul X.toData ξ c hwI
  have h0 : X.aproj z1 ξ (X.ucomp z1 ξ v) = 0 := AffineProjectionSplitting.aproj_eq_zero_of_Uz X.toData ξ hUz
  have hu1 : X.ucomp z1 ξ (X.ucomp z1 ξ v) = X.ucomp z1 ξ v := by
    show X.ucomp z1 ξ v - X.aproj z1 ξ (X.ucomp z1 ξ v) = _
    rw [h0, sub_zero]
  have hEq : X.ucomp z ξ (X.ucomp z1 ξ v) = X.ucomp z ξ v := by
    have e1 := hap _ hwI
    have e2 := hap _ hv
    show X.ucomp z1 ξ v - X.aproj z ξ (X.ucomp z1 ξ v) = v - X.aproj z ξ v
    rw [e1, e2, h0, hu1]
    show v - X.aproj z1 ξ v - (0 - _) = v - (X.aproj z1 ξ v - _)
    abel
  have hJ1 := hJ _ hUz
  rw [h1, AffineProjectionSplitting.ucomp_smul, hEq] at hJ1
  exact hJ1.symm
end UnipMove
