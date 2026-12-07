-- Prove2me | solution 1 for GroundTheory.Global.Elliptic.hilbertClassFieldArtinEquiv_apply_j_weierstrassCurve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:25:59.512924+00:00
-- url     : https://prove2.me/submissions/63506563-b12b-44a2-a56f-4a1c5ede5cbb

import Mathlib
import Definitions.hex_15.hex_31.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassFieldArtin
import Definitions.hex_df.hex_0d.Def_GroundTheory_GlobalFields_ComplexMultiplication_HilbertClassField
import Theorems.hex_cd.hex_32.Thm_GroundTheory_Global_Elliptic_hilbertClassFieldArtinEquiv_apply_j
import Theorems.hex_3e.hex_45.Thm_GroundTheory_Global_Elliptic_classGroup_smul_ellOf
import Theorems.hex_17.hex_3f.Thm_GroundTheory_Global_Elliptic_exists_lattice_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Elliptic
noncomputable section
open NumberField IsDedekindDomain Module IntermediateField WeierstrassCurve GroundTheory.Arith.Abelian
open scoped nonZeroDivisors
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ] (hK : finrank ℚ K = 2)
  [IsTotallyComplex K]
namespace GroundTheory.Global.Elliptic
theorem _root_.solution (Λ Λ' : PeriodPair)
    (hΛ : latticeEnd Λ = cmRing (algebraMap K ℂ)) (𝔞 : (FractionalIdeal (𝓞 K)⁰ K)ˣ)
    (h : Λ'.lattice = idealLattice (algebraMap K ℂ) ↑𝔞⁻¹ * Λ.lattice) :
    ((hilbertClassFieldArtinEquiv K ℂ (ClassGroup.mk K 𝔞)
        ⟨(weierstrassCurve Λ).j, j_weierstrassCurve_mem_hilbertClassField hK Λ hΛ⟩ :
        hilbertClassField K ℂ) : ℂ) = (weierstrassCurve Λ').j := by
  obtain ⟨L'', hL''lat, hL''⟩ := exists_lattice_mul (algebraMap K ℂ) hK Λ hΛ 𝔞
  have hΛ' : latticeEnd Λ' = cmRing (algebraMap K ℂ) := by
    rw [← hL'']
    ext α
    show (∀ l ∈ Λ'.lattice, α * l ∈ Λ'.lattice) ↔ ∀ l ∈ L''.lattice, α * l ∈ L''.lattice
    rw [h, hL''lat]
  have e := hilbertClassFieldArtinEquiv_apply_j hK (ClassGroup.mk K 𝔞) (ellOf (algebraMap K ℂ) Λ hΛ)
  rw [classGroup_smul_ellOf (algebraMap K ℂ) hK Λ Λ' hΛ hΛ' 𝔞 h] at e
  exact e
end GroundTheory.Global.Elliptic
