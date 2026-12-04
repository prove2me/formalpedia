-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_prim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:11:38.008349+00:00
-- url     : https://prove2.me/submissions/09c32a9d-4a04-4878-aa5d-3e39e291c894

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_69.hex_3f.Thm_Formalism_L2_SG_Pf_BBTie_latP_mono
import Theorems.hex_ab.hex_42.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanEp_spanE
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_SG_Pf_BBTie_bt_spanEp_spanO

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
variable (Z : LocDat D)
namespace Formalism.L2.SG.Pf.BBTie
theorem _root_.solution (hS : LocSatC D Z) (p : PlF D) {ι : Type} (f : ι → Vp D p)
    (Λ N : Submodule (𝓞 D.host.E) (VS D).V) (hΛ : Λ.FG)
    (hspan : Submodule.span (Z.M p).L.O (Set.range f) = lattice₂ D Z.M p N) (hNΛ : N ≤ Λ)
    (hsat : Λ ⊓ toO (VS D) (spanE (VS D) N) ≤ N) (hli : LinearIndependent (D.s.atP p).Ep f) :
    (locH Z p).Prim (lattice₂ D Z.M p Λ) f := by
  refine ⟨fun a => ?_, hli, ?_⟩
  · have h1 : f a ∈ Submodule.span (Z.M p).L.O (Set.range f) := Submodule.subset_span ⟨a, rfl⟩
    rw [hspan] at h1
    exact latP_mono Z p hNΛ h1
  · intro x hx hxE
    have hE' : Submodule.span (D.s.atP p).Ep (Set.range f) =
        Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (spanE (VS D) N : Set (VS D).V)) := by
      rw [← bt_spanEp_spanO Z p (Set.range f), hspan, lattice₂, bt_spanEp_spanO Z p, spanE, bt_spanEp_spanE]
    have hx2 : x ∈ (lattice₂ D Z.M p (Λ ⊓ toO (VS D) (spanE (VS D) N)) : Set (Vp D p)) := by
      rw [hS p Λ _ hΛ]; exact ⟨hx, hE' ▸ hxE⟩
    rw [hspan]
    exact latP_mono Z p hsat hx2
end Formalism.L2.SG.Pf.BBTie
