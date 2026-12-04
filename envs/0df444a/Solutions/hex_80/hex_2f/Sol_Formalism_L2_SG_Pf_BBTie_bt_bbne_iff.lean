-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_bbne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:18:14.518642+00:00
-- url     : https://prove2.me/submissions/242ebdc7-549d-4c23-b65f-bd0b3596a072

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_34.hex_27.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanO_le_spanEp
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef
  Formalism.L2.SG.Saturated Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7)
variable {D}
open Formalism.L2.SG.Pf.BBTie
variable (Z : LocDat D) (p : PlF D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hS : LocSatC D Z) (t : Loc.Term (Vp D p) (Z.M p) D.R.rS)
    (Λ N : Submodule (𝓞 D.host.E) (VS D).V) (W : Submodule D.host.E (VS D).V) (hΛ : Λ.FG)
    (hL : t.abelian₂ = lattice₂ D Z.M p Λ)
    (hO : Submodule.span (Z.M p).L.O (Set.range ((locH Z p).MMfam t)) = lattice₂ D Z.M p N)
    (hE : Submodule.span (D.s.atP p).Ep (Set.range ((locH Z p).MMfam t)) =
      Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (W : Set (VS D).V)))
    (hNΛ : lattice₂ D Z.M p N ≤ lattice₂ D Z.M p Λ) :
    LocNG.BBne (H := locH Z p) t ↔ lattice₂ D Z.M p (Λ ⊓ toO (VS D) W) ≠ lattice₂ D Z.M p N := by
  have key := hS p Λ W hΛ
  have hNsub : lattice₂ D Z.M p N ≤ lattice₂ D Z.M p (Λ ⊓ toO (VS D) W) := by
    intro x hx
    rw [← SetLike.mem_coe, key]
    refine ⟨hNΛ hx, ?_⟩
    rw [← hE]
    apply bt_spanO_le_spanEp Z p
    rw [hO]; exact hx
  unfold LocNG.BBne
  constructor
  · rintro ⟨v, hv, hvE, hvO⟩ heq
    rw [hL] at hv
    rw [hO] at hvO
    have hv' : v ∈ lattice₂ D Z.M p (Λ ⊓ toO (VS D) W) := by
      rw [← SetLike.mem_coe, key]; exact ⟨hv, hE ▸ hvE⟩
    rw [heq] at hv'
    exact hvO hv'
  · intro hne
    have hnl : ¬ lattice₂ D Z.M p (Λ ⊓ toO (VS D) W) ≤ lattice₂ D Z.M p N := fun h => hne (le_antisymm h hNsub)
    obtain ⟨v, hv, hvN⟩ := SetLike.not_le_iff_exists.1 hnl
    have hv2 : v ∈ (lattice₂ D Z.M p (Λ ⊓ toO (VS D) W) : Set (Vp D p)) := hv
    rw [key] at hv2
    refine ⟨v, hL ▸ hv2.1, hE ▸ hv2.2, ?_⟩
    rw [hO]; exact hvN
end Formalism.L2.SG.Pf.BBTie
