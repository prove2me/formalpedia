-- Prove2me | solution 1 for GlobalTheory.DescGraded.finite_height_one
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T03:27:28.280762+00:00
-- url     : https://prove2.me/submissions/9f369582-00d3-4dbe-88a7-d5fc17d0548b

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_a3.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPowMulMemCodimOneRegularChartStatement
import Definitions.hex_0e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ForallMemRegularChartIffHeightOnePrimesStatement
import Definitions.hex_81.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeDescentGradedFamilyNonzero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.DescGraded
theorem solution {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {f : R} (hf : f ≠ 0) :
    {p : PrimeSpectrum R | p.asIdeal.height = 1 ∧ f ∈ p.asIdeal}.Finite := by
  have hfin := (Ideal.span {f}).finite_minimalPrimes_of_isNoetherianRing
  refine (hfin.preimage (f := fun p : PrimeSpectrum R => p.asIdeal)
    (fun a _ b _ h => PrimeSpectrum.ext h)).subset ?_
  rintro p ⟨hp1, hfp⟩
  have : p.asIdeal.FiniteHeight :=
    Ideal.finiteHeight_iff_lt.2 (Or.inr (by rw [hp1]; exact ENat.one_lt_top))
  show p.asIdeal ∈ (Ideal.span {f}).minimalPrimes
  apply Ideal.mem_minimalPrimes_of_height_le ((Ideal.span_singleton_le_iff_mem _).2 hfp)
  rw [hp1]
  exact Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hf)
