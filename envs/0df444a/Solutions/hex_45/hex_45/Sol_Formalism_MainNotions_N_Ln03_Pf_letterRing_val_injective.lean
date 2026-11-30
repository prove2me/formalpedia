-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln03.Pf.letterRing_val_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:55:32.337437+00:00
-- url     : https://prove2.me/submissions/fe4a18d6-82b1-4dda-b996-d36f54a16777

import Definitions.hex_37.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_CoordStepsOf
import Definitions.hex_e9.hex_9c.Def_Formalism_SharpRestriction_LevelLetterCocycles_LevelKernelDetection_IdempotentMemInvariants
import Theorems.hex_8d.hex_6c.Thm_Formalism_MainNotions_N_Ln03_Pf_letterRing_mk_of_eq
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
theorem _root_.solution (i : ZMod n) : Function.Injective (letterRingVal W i) := by
  intro r r' h
  obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective r
  obtain ⟨s', rfl⟩ := Ideal.Quotient.mk_surjective r'
  rw [letterRing_val_mk, letterRing_val_mk] at h
  exact letterRing_mk_of_eq i h
end Formalism.MainNotions.N.Ln03.Pf
