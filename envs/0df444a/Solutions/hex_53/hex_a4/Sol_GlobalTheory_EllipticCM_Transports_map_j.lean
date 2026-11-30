-- Prove2me | solution 1 for GlobalTheory.EllipticCM.Transports.map_j
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:47:45.657427+00:00
-- url     : https://prove2.me/submissions/9696d485-6a05-4867-852c-855a566e5320

import Mathlib
import Definitions.hex_2f.hex_33.Def_ReciprocityTheory_NeutralLocalFields_Reciprocity
import Definitions.hex_c1.hex_cf.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_ExistsMemIdealInvariants
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_29.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GalStarComplexMultiplicationPoints
import Definitions.hex_09.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsLineOfAddAddEqZero
import Definitions.hex_a5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsConjLattice
import Definitions.hex_af.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConjugateCurveDatumLatticeIsCurveLattice
import Definitions.hex_5d.hex_19.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsEqOfNatCastMulMem_7c3df9e4aa44986b
import Theorems.hex_ac.hex_dc.Thm_GlobalTheory_EllipticCM_IsAnalyticIso_j_eq
import Theorems.hex_0a.hex_29.Thm_GlobalTheory_Published_ComplexMultiplicationJSt_map_j


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Neutral.B1 GlobalTheory.Idele GlobalTheory.ConjPoint Filter
open scoped nonZeroDivisors IntermediateField Topology
noncomputable section
open GlobalTheory GlobalTheory.EllipticCM
open WeierstrassCurve
variable {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
namespace GlobalTheory.EllipticCM
namespace Transports
theorem _root_.solution {σ : ℂ ≃ₐ[K] ℂ} {t : (IsDedekindDomain.FiniteAdeleRing (𝓞 K) K)ˣ}
    {X : WeierstrassCurve ℂ} [X.IsElliptic] {𝔞 : FractionalIdeal (𝓞 K)⁰ K} {h𝔞 : 𝔞 ≠ 0}
    {ξ : (ℂ ⧸ idealSub 𝔞) ≃+ X.toAffine.Point} (h : Transports σ t h𝔞 ξ) {M : PeriodPair}
    (hM : ∀ z, z ∈ idealSub (t⁻¹ • 𝔞) ↔ z ∈ M.lattice) : σ X.j = (latticeCurve M).j := by
  obtain ⟨η, ⟨hη, -⟩, -⟩ := h
  exact (X.map_j (σ : ℂ →+* ℂ)).symm.trans (hη.j_eq hM)
end Transports
end GlobalTheory.EllipticCM
