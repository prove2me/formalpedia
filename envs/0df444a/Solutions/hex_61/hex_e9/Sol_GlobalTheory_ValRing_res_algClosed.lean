-- Prove2me | solution 1 for GlobalTheory.ValRing.res_algClosed
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-12-02T02:16:22.939614+00:00
-- url     : https://prove2.me/submissions/b431cc15-fbf8-4e92-ba46-33ae69f4c22e

import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_47.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ClosedBallValuationSubringToSubring
import Definitions.hex_1b.hex_40.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsAlgClosedResidueField
import Definitions.hex_d2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ValuationRingModel
import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.ValRing
variable {K : Type} [Field K] (O : ValuationSubring K)
theorem _root_.solution [IsAlgClosed K] : IsAlgClosed (IsLocalRing.ResidueField O)  := by
  refine IsAlgClosed.of_exists_root _ (fun p hmonic hirr => ?_)
  have hsurj : Function.Surjective (IsLocalRing.residue O) := Ideal.Quotient.mk_surjective
  have hlift : p ∈ Polynomial.lifts (IsLocalRing.residue O) :=
    (Polynomial.mem_lifts p).2 (Polynomial.map_surjective _ hsurj p)
  obtain ⟨q, hq, hdeg, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift hmonic
  have hinj : Function.Injective (algebraMap O K) := IsFractionRing.injective O K
  have hqdeg : (q.map (algebraMap O K)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective hinj]
    have hpos : 0 < p.natDegree := Irreducible.natDegree_pos hirr
    rw [← hdeg] at hpos
    exact (Polynomial.natDegree_pos_iff_degree_pos.1 hpos).ne'
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root (q.map (algebraMap O K)) hqdeg
  have hint : IsIntegral O r := ⟨q, hqm, by rw [← Polynomial.eval_map]; exact hr⟩
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hint
  refine ⟨IsLocalRing.residue O y, ?_⟩
  have hqy : q.eval y = 0 := by
    apply hinj
    rw [map_zero, ← Polynomial.eval₂_at_apply, hy, ← Polynomial.eval_map]
    exact hr
  rw [← hq, Polynomial.eval_map, Polynomial.eval₂_at_apply, hqy, map_zero]

