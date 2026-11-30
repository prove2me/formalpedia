-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.letterRing_val_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T07:54:50.682804+00:00
-- url     : https://prove2.me/submissions/2de515b0-93c7-4ea5-bae0-59ef64d2ae7a

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_e9.hex_9c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_IdempotentMemInvariants
import Theorems.hex_9d.hex_07.Thm_Formalism_MainNotions_N_Ln03_Pf_idempotent_smul_eq_mul
import Theorems.hex_eb.hex_71.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_val_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln03 Formalism.MainNotions.N.Ln03.Pf
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.MainNotions.WachCoordinates Formalism.MainNotions.WachCoordinates.Br Formalism.ExponentWindows Formalism.ExponentWindows.G Formalism.MainNotions.N.Ln03
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL : Type} [Field LL] [Algebra Qp LL]
    {O : Type} [CommRing O] [Algebra O LL] [TopologicalSpace LL]
    {v : AddValuation LL (WithTop ℚ)} {n : ℕ} [NeZero n] {W : LocWach PD LL O v n}
    [Fintype (K →ₐ[Qp] LL)]
namespace Formalism.MainNotions.N.Ln03.Pf
theorem _root_.solution (i : ZMod n) (r : k17R W i) : letterRingVal W i r ∈ EEl W i := by
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  rw [letterRing_val_mk]
  refine ⟨?_, fun δ hδ => ?_⟩
  · rw [idempotent_smul_eq_mul, ← mul_assoc, idempotent_mul_self_bis]
  · rw [map_mul, idempotent_gamma_invariant, s.2 δ hδ]
end Formalism.MainNotions.N.Ln03.Pf
