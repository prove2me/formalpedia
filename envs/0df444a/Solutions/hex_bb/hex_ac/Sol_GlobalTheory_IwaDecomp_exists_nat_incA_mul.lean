-- Prove2me | solution 1 for GlobalTheory.IwaDecomp.exists_nat_incA_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:39:53.959876+00:00
-- url     : https://prove2.me/submissions/6940f433-e48b-4547-9c48-8a2e7823097c

import Mathlib
import Definitions.hex_1e.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_WittCoreEmbeddingPreservesSupportedUnitarySubgro
import Definitions.hex_d4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBaseChangeFiniteAdeleRingEquiv
import Definitions.hex_c4.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SelfDualLatticeAtPlaceSplitsHyperbolicPlusCore
import Theorems.hex_57.hex_6c.Thm_GlobalTheory_IwaDecomp_intAt_intCast_mul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_95.hex_0b.Thm_GlobalTheory_HostAdeleIso_intAE_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.IwaPlace Matrix
noncomputable section
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.IwaDecomp
variable {D : D7}
namespace GlobalTheory.IwaDecomp
theorem _root_.solution (v : Pl D) (c : D.host.E) :
    ∃ n : ℕ, 0 < n ∧ ∀ a ∈ intAt D (· = v), incA D c * ((n : AE D) * a) ∈ intAt D (· = v) := by
  have halg : IsAlgebraic ℤ c :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ D.host.E).2 (Algebra.IsAlgebraic.isAlgebraic c)
  obtain ⟨N, hN, hint⟩ := halg.exists_integral_multiple
  refine ⟨N.natAbs * N.natAbs, Nat.mul_pos (Int.natAbs_pos.2 hN) (Int.natAbs_pos.2 hN), fun a ha => ?_⟩
  have key : ∀ b ∈ intAt D (· = v), incA D (N • c) * b ∈ intAt D (· = v) := by
    intro b hb
    refine ⟨Ideal.mul_mem_left _ _ hb.1, ?_⟩
    rw [map_mul]
    have hc : finPart D (incA D (N • c)) = (1 : Af D.host.F) ⊗ₜ[D.host.F] (N • c) := rfl
    rw [hc]
    refine GlobalTheory.HostAdeleIso.intAE_mul_mem D ?_ hb.2
    refine AddSubgroup.subset_closure ⟨1, fun w => ?_, ⟨N • c, hint⟩, rfl⟩
    rw [map_one]
    exact one_mem _
  have hcast : ((N.natAbs * N.natAbs : ℕ) : AE D) = (N : AE D) * (N : AE D) := by
    have h1 : ((N.natAbs * N.natAbs : ℕ) : ℤ) = N * N := by rw [Nat.cast_mul]; exact Int.natAbs_mul_self' N
    have h2 : (((N.natAbs * N.natAbs : ℕ) : ℤ) : AE D) = ((N * N : ℤ) : AE D) := by rw [h1]
    rw [Int.cast_natCast] at h2
    rw [h2, Int.cast_mul]
  have e : incA D c * (((N.natAbs * N.natAbs : ℕ) : AE D) * a) = incA D (N • c) * ((N : AE D) * a) := by
    rw [hcast, zsmul_eq_mul, map_mul, map_intCast]
    ring
  rw [e]
  exact key _ (intAt_intCast_mul N ha)
end GlobalTheory.IwaDecomp
