-- Prove2me | solution 2 for GlobalTheory.HTLine.Dvd.ker_le_of_le
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-17T00:28:59.597685+00:00
-- url     : https://prove2.me/submissions/8a81ca38-c09a-41c0-b64e-20ab46fce878

import Mathlib
import Definitions.hex_4c.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPRatio
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_4d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalSystemModelMap
import Definitions.hex_a7.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionOfIsIsoRestrict
import Definitions.hex_25.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsScfEmbeddingDvdStatement
import Definitions.hex_b2.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPointOfIntegralPointStatement
import Definitions.hex_1d.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_MemRangeOfForallHeightEqOneOfIsReflexive
import Definitions.hex_33.hex_af.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_IsOpenOfMemIrreducibleComponentsOfFinite
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.HTLine
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory GlobalTheory.HTLine GlobalTheory.HTLine.Dvd
attribute [local instance] Over.cartesianMonoidalCategory
variable {R : Type} [CommRing R]
theorem _root_.solution (P q : Ideal R) [P.IsPrime] [q.IsPrime] (h : q ≤ RingHom.ker (algebraMap R (Localization.AtPrime P))) :
    RingHom.ker (algebraMap R (Localization.AtPrime P)) ≤ q := by
  intro x hx
  rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P)] at hx
  obtain ⟨⟨s, hs⟩, hsx⟩ := hx
  have hsxq : s * x ∈ q := by rw [show s * x = 0 from hsx]; exact q.zero_mem
  rcases Ideal.IsPrime.mem_or_mem ‹q.IsPrime› hsxq with h1 | h1
  · exfalso
    have h4 := h h1
    rw [RingHom.mem_ker, IsLocalization.map_eq_zero_iff P.primeCompl (Localization.AtPrime P)] at h4
    obtain ⟨⟨s', hs'⟩, h2⟩ := h4
    have h5 : s' * s ∈ P := by rw [show s' * s = 0 from h2]; exact P.zero_mem
    rcases Ideal.IsPrime.mem_or_mem ‹P.IsPrime› h5 with h3 | h3
    exacts [hs' h3, hs h3]
  · exact h1
