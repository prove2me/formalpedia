-- Prove2me | solution 1 for GlobalTheory.HermDiagCM.matrix_eq_zero_of_im_form
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T05:24:40.579891+00:00
-- url     : https://prove2.me/submissions/a257cc40-4e9d-4db6-8eb1-d2da011e0c89

import Mathlib
import Definitions.hex_32.hex_dc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PeriodComparison_70ce16d2ffafd38f
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmLatticeSpansRealSpace
import Theorems.hex_f4.hex_45.Thm_ReciprocityTheory_PGsh_IsIntegralMat_mulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.LatticeNormTransport (upIdele IsLatOf)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HermDiagCM
open ComplexConjugate
theorem solution {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (Λ : Submodule ℤ (Fin n → ℂ)) (hs : Submodule.span ℝ (Λ : Set (Fin n → ℂ)) = ⊤)
    (h0 : ∀ v ∈ Λ, ∀ v' ∈ Λ, (v ⬝ᵥ M.mulVec (star v')).im = 0) : M = 0 := by
  have hB : ∀ v v' : Fin n → ℂ, (v ⬝ᵥ M.mulVec (star v')).im = 0 := by
    intro v v'
    have hv : v ∈ Submodule.span ℝ (Λ : Set (Fin n → ℂ)) := hs ▸ Submodule.mem_top
    have hv' : v' ∈ Submodule.span ℝ (Λ : Set (Fin n → ℂ)) := hs ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem x hx =>
      induction hv' using Submodule.span_induction with
      | mem y hy => exact h0 x hx y hy
      | zero => simp
      | add y z _ _ hy hz => simp [Matrix.mulVec_add, dotProduct_add, hy, hz]
      | smul c y _ hy =>
        have e : star (c • y) = c • star y := by
          ext i; simp [Complex.conj_ofReal]
        rw [e, Matrix.mulVec_smul, dotProduct_smul, Complex.smul_im, hy, smul_zero]
    | zero => simp
    | add x z _ _ hx hz => simp [add_dotProduct, hx, hz]
    | smul c x _ hx => rw [smul_dotProduct, Complex.smul_im, hx, smul_zero]
  ext j k
  have h1 := hB (Pi.single j 1) (Pi.single k 1)
  have h2 := hB (Pi.single j 1) (Pi.single k Complex.I)
  simp [Matrix.mulVec_single, single_dotProduct, Pi.star_single] at h1 h2
  apply Complex.ext
  · simpa using h2
  · simpa using h1
