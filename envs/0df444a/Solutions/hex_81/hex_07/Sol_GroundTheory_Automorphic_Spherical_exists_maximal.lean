-- Prove2me | solution 1 for GroundTheory.Automorphic.Spherical.exists_maximal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-30T15:30:34.61024+00:00
-- url     : https://prove2.me/submissions/34961802-5f3b-4b10-9d83-49577be66660

import Mathlib
import Definitions.hex_a8.hex_28.Def_GroundTheory_AutomorphicForms_SatakeNormalized
import Definitions.hex_ea.hex_ec.Def_GroundTheory_AutomorphicForms_SatakeTriangular
import Theorems.hex_20.hex_87.Thm_GroundTheory_Automorphic_Spherical_DomLE_refl
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_22.hex_51.Thm_GroundTheory_Automorphic_Spherical_DomLE_ell_le
import Theorems.hex_f4.hex_75.Thm_GroundTheory_Automorphic_Spherical_DomLE_eq_of_ell_eq
import Theorems.hex_8b.hex_fb.Thm_GroundTheory_Automorphic_Spherical_cartanType_out
import Theorems.hex_d6.hex_1e.Thm_GroundTheory_Automorphic_Spherical_mk_mem_cosetSupport
import Theorems.hex_5b.hex_ae.Thm_GroundTheory_Automorphic_Spherical_apply_out


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open MeasureTheory GLnLocal Iwasawa HeckeAlgebra AddMonoidAlgebra
open GroundTheory.Automorphic.Spherical
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {n : ℕ}
variable [MeasurableSpace (GL (Fin n) F)] [BorelSpace (GL (Fin n) F)]
  {μ : Measure (GL (Fin n) F)} [μ.IsHaarMeasure]
namespace GroundTheory.Automorphic.Spherical
theorem _root_.solution {h : SphericalHecke μ (F := F) (n := n)} {g₀ : GL (Fin n) F}
    (h₀ : (h : HeckeAlgebra μ) g₀ ≠ 0) :
    ∃ g₁, (h : HeckeAlgebra μ) g₁ ≠ 0 ∧ DomLE (cartanType F n g₀) (cartanType F n g₁) ∧
      ∀ g, (h : HeckeAlgebra μ) g ≠ 0 → DomLE (cartanType F n g₁) (cartanType F n g) →
        cartanType F n g = cartanType F n g₁ := by
  classical
  set X := (cosetSupport h).filter fun x =>
    (h : HeckeAlgebra μ) x.out ≠ 0 ∧ DomLE (cartanType F n g₀) (cartanType F n x.out)
  have hX : ∀ g, (h : HeckeAlgebra μ) g ≠ 0 → DomLE (cartanType F n g₀) (cartanType F n g) →
      (QuotientGroup.mk g : GL (Fin n) F ⧸ integralGL F n) ∈ X := fun g hg hd =>
    Finset.mem_filter.2 ⟨mk_mem_cosetSupport hg, by rw [apply_out]; exact hg,
      by rw [cartanType_out]; exact hd⟩
  obtain ⟨x₁, hx₁, hmin⟩ := X.exists_min_image (fun x => ell (cartanType F n x.out))
    ⟨_, hX g₀ h₀ (DomLE.refl _)⟩
  obtain ⟨-, hx₁h, hx₁d⟩ := Finset.mem_filter.1 hx₁
  refine ⟨x₁.out, hx₁h, hx₁d, fun g hg hd => ?_⟩
  have h1 := hmin _ (hX g hg (hx₁d.trans hd))
  rw [cartanType_out] at h1
  exact (hd.eq_of_ell_eq (le_antisymm h1 hd.ell_le)).symm
end GroundTheory.Automorphic.Spherical
