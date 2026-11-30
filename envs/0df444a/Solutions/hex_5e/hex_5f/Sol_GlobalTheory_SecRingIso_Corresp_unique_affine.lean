-- Prove2me | solution 1 for GlobalTheory.SecRingIso.Corresp.unique_affine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T17:12:03.26338+00:00
-- url     : https://prove2.me/submissions/6c8e8c75-5e17-4a64-b36f-173ca9d307f9

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_f6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SecExtendOfNonzeroLocus
import Definitions.hex_aa.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsIsoOfSectionRingEquiv
import Theorems.hex_c0.hex_84.Thm_GlobalTheory_SecRingIso_hom_ext_affine
import Theorems.hex_86.hex_7b.Thm_GlobalTheory_SecRingIso_mem_iff
import Theorems.hex_4f.hex_15.Thm_GlobalTheory_SecRingIso_exists_ch
import Theorems.hex_b0.hex_fd.Thm_GlobalTheory_SecRingIso_mem_pow
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_38.hex_b2.Thm_GlobalTheory_SecRingIso_presMul_refl
import Theorems.hex_d6.hex_91.Thm_GlobalTheory_SecRingIso_PresMul_exists_pow
import Theorems.hex_01.hex_25.Thm_GlobalTheory_SecRingIso_exists_numerator
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.SecRingIso
open ReciprocityTheory.ChartRestriction.G.Geo.Tor LBGerm TopologicalSpace
variable {X X' Y Z : Scheme.{0}} {L : LB X} {L' : LB X'} {n m k : ℕ}
variable {θ : ∀ n : ℕ, 1 ≤ n → (H0 L' n ≃ H0 L n)} {φ φ₁ φ₂ : Z ⟶ X} {ψ : Z ⟶ X'}
namespace GlobalTheory.SecRingIso
namespace Corresp
theorem _root_.solution [CompactSpace X] [QuasiSeparatedSpace X] (hL : L.IsLB) (h₁ : Corresp θ φ₁ ψ)
    (h₂ : Corresp θ φ₂ ψ) (hn : 1 ≤ n) (σ : H0 L n) (hσ : IsAffineOpen (nonzeroLocus σ))
    (hφ : ∀ z, φ₁ z ∈ nonzeroLocus σ) : φ₁ = φ₂ := by
  obtain ⟨s, rfl⟩ := (θ n hn).surjective σ
  have hφ₂ : ∀ z, φ₂ z ∈ nonzeroLocus (θ n hn s) := fun z => (h₂ n hn s s z).1.2 ((h₁ n hn s s z).1.1 (hφ z))
  refine hom_ext_affine hσ hφ hφ₂ fun f z => ?_
  obtain ⟨m, t, ht⟩ := exists_numerator hL _ f
  have hk : 1 ≤ n * (m + 1) := Nat.mul_pos hn (Nat.succ_pos m)
  obtain ⟨u, hu, -⟩ := presMul_refl.exists_pow hn (θ n hn s) m _ hk rfl
  have hq := ht u hu
  obtain ⟨a, rfl⟩ := (θ _ hk).surjective t
  obtain ⟨b, rfl⟩ := (θ _ hk).surjective u
  have hb : ψ z ∈ nonzeroLocus b := (h₁ _ hk a b z).1.1 (mem_pow hu (hφ z))
  obtain ⟨j', hj'⟩ := exists_ch hb
  have key : ∀ χ : Z ⟶ X, Corresp θ χ ψ → χ z ∈ nonzeroLocus (θ n hn s) →
      sv ψ z b j' * gs χ z _ f = sv ψ z a j' := fun χ h hχ => by
    obtain ⟨j, hj⟩ := exists_ch hχ
    have e := (h _ hk a b z).2 j j' hb hj hj'
    rw [hq.pull χ z hχ hj, _root_.mul_assoc] at e
    rw [mul_comm]
    exact ((mem_iff _ χ z hj).1 (mem_pow hu hχ)).mul_left_cancel e
  exact ((mem_iff b ψ z hj').1 hb).mul_left_cancel ((key φ₁ h₁ (hφ z)).trans (key φ₂ h₂ (hφ₂ z)).symm)
end Corresp
end GlobalTheory.SecRingIso
