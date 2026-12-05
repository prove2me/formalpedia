-- Prove2me | solution 1 for GlobalTheory.VolOnto.uniform_den
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:03:45.071872+00:00
-- url     : https://prove2.me/submissions/edd27e42-a0a2-4fa3-98e7-554ac8f4e922

import Mathlib
import Definitions.hex_93.hex_ca.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_FdOfCharts
import Definitions.hex_0b.hex_da.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesLaw
import Definitions.hex_5a.hex_71.Def_Formalism_LocalToGlobal_GroupLattices_PendingLemmas_InvarianceRepresentativesTrivial
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_dd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemHomLat
import Definitions.hex_fb.hex_80.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MatrixHomLatticeLeSpanIdealHomImage

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.VolOnto
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Matrix GlobalTheory.VolAt
variable {O E W Qq : Type} [CommRing O] [IsDedekindDomain O] [Field E] [Algebra O E] [IsFractionRing O E]
  [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq] [IsFractionRing W Qq]
theorem solution (P : HeightOneSpectrum O) {M : Type} [AddCommGroup M] [Module O M]
    (N : Submodule O M) (hN : N.FG) (l : M →ₗ[O] E)
    (h : ∀ n ∈ N, ∃ s : O, s ∉ P.asIdeal ∧ ∃ r : O, algebraMap O E s * l n = algebraMap O E r) :
    ∃ s : O, s ∉ P.asIdeal ∧ ∀ n ∈ N, ∃ r : O, algebraMap O E s * l n = algebraMap O E r := by
  classical
  obtain ⟨g, rfl⟩ := hN
  have key : ∀ g' : Finset M, (g' : Set M) ⊆ Submodule.span O (g : Set M) →
      ∃ s : O, s ∉ P.asIdeal ∧ ∀ n ∈ Submodule.span O (g' : Set M),
        ∃ r : O, algebraMap O E s * l n = algebraMap O E r := by
    intro g'
    induction g' using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, fun h => P.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 h), fun n hn => ⟨0, ?_⟩⟩
      have : n = 0 := by simpa using hn
      simp [this]
    | insert m g' _ ih =>
      intro hsub
      rw [Finset.coe_insert, Set.insert_subset_iff] at hsub
      obtain ⟨s, hs, hh⟩ := ih hsub.2
      obtain ⟨s₀, hs₀, r₀, hr₀⟩ := h m hsub.1
      refine ⟨s₀ * s, fun hm => (P.isPrime.mem_or_mem hm).elim hs₀ hs, fun n hn => ?_⟩
      rw [Finset.coe_insert, Submodule.mem_span_insert] at hn
      obtain ⟨a, z, hz, rfl⟩ := hn
      obtain ⟨r, hr⟩ := hh z hz
      refine ⟨a * s * r₀ + s₀ * r, ?_⟩
      rw [map_add, map_smul, Algebra.smul_def]
      simp only [map_add, map_mul]
      rw [← hr, ← hr₀]
      ring
  obtain ⟨s, hs, hh⟩ := key g Submodule.subset_span
  exact ⟨s, hs, hh⟩
