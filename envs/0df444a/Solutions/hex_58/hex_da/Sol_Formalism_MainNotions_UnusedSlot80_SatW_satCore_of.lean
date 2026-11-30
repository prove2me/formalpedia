-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.SatW.satCore_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:40:36.821933+00:00
-- url     : https://prove2.me/submissions/453e2891-530b-4ede-bcf3-74854b020dd0

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_36.hex_1b.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationUnramifiedOfRingCondition
import Theorems.hex_0c.hex_87.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_mul
import Theorems.hex_dc.hex_81.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_one
import Theorems.hex_72.hex_4e.Thm_Formalism_MainNotions_UnusedSlot80_SatW_p_nzd_O
import Theorems.hex_78.hex_e3.Thm_Formalism_MainNotions_UnusedSlot80_SatW_sat_basis
import Theorems.hex_7e.hex_5b.Thm_Formalism_MainNotions_UnusedSlot80_SatW_UPi_qpow
import Theorems.hex_0e.hex_87.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_UPi____8407c50ce5f6
import Theorems.hex_44.hex_e1.Thm_Formalism_MainNotions_UnusedSlot80_SatW_ring_clauses
import Theorems.hex_be.hex_bb.Thm_P2M_Formalism_MainNotions_UnusedSlot80_SatW_finrank_one_of_bij__a57de72e7ded
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.SatW
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ}
namespace Formalism.MainNotions.UnusedSlot80.SatW
theorem _root_.solution (W : LocWach PD LL O v n) (hinj : Function.Injective (algebraMap O LL))
    (h9 : ∀ T : LocLat G Qp LL O, IsCrys PD T.ρ → Formalism.MainNotions.DeltaInvariantLattices.p9 W T) : Formalism.MainNotions.ArcLiftingSetup.SATcore W := by
  rintro ⟨hbij, hs, hp⟩ T f f' hT hf hf' x hx ⟨k, y, hy, hyk⟩
  obtain ⟨-, -, h1⟩ := h9 T hT hs hp
  obtain ⟨hring, hmod⟩ := h1 (finrank_one_of_bij' hbij)
  obtain ⟨h3, h6⟩ := ring_clauses W hring
  obtain ⟨⟨r, b, hb, huniq, hΔ⟩, -⟩ := hmod
  have hUP : ∀ g ∈ Formalism.MainNotions.ArcLiftingSetup.PiPs W, UPi PD.p g := by
    intro g hg
    let S : Submonoid (LetA O n) :=
      { carrier := {g | UPi PD.p g}
        mul_mem' := fun ha hb => UPi.mul ha hb
        one_mem' := UPi.one PD.p }
    have hsub : insert W.π₀ (Set.range (Formalism.MainNotions.ArcLiftingSetup.ps W)) ⊆ (S : Set (LetA O n)) := by
      rintro g (rfl | ⟨s, rfl⟩)
      · exact UPi_π₀ W h3
      · exact UPi_qpow W h3 h6 s
    exact (Submonoid.closure_le.mpr hsub) hg
  exact sat_basis W (p_nzd_O W hinj) T b hb huniq hΔ (hUP f hf) (hUP f' hf') x hx k y hy hyk
end Formalism.MainNotions.UnusedSlot80.SatW
