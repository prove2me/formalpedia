-- Prove2me | solution 1 for Formalism.L2.SG.Pf.BBTie.bt_frFac_unitO
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:25:21.088915+00:00
-- url     : https://prove2.me/submissions/df659ce5-5ec4-4bc9-970b-395df455a935

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_74.hex_cf.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_SiegelMassRatios_GramJoint
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_81.hex_2e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_EFSymmCont
import Definitions.hex_62.hex_1a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalDiscriminantIsUnit
import Theorems.hex_00.hex_c0.Thm_Formalism_L2_SG_Pf_BBTie_bt_coord
import Theorems.hex_d9.hex_07.Thm_Formalism_L2_SG_Pf_BBTie_bt_mem_O_of_span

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
theorem _root_.solution {T : D.host.E} (F : FlagG (VS D) D.R.rS T)
    (h : Submodule.span (Z.M p).L.O (Set.range fun a : Fin D.R.rS => frFac Z.δ p a.castSucc • baseChange₂ D p (F.e a)) =
      Submodule.span (Z.M p).L.O (Set.range fun a : Fin D.R.rS => baseChange₂ D p (F.e a))) (b : Fin D.R.rS) :
    frFac Z.δ p b.castSucc ∈ (Z.M p).L.O ∧ ∃ w ∈ (Z.M p).L.O, w * frFac Z.δ p b.castSucc = 1 := by
  obtain ⟨Φ, hΦ⟩ := bt_coord p F b
  let ΦO := Φ.restrictScalars (Z.M p).L.O
  constructor
  · have hm : frFac Z.δ p b.castSucc • baseChange₂ D p (F.e b) ∈
        Submodule.span (Z.M p).L.O (Set.range fun a : Fin D.R.rS => baseChange₂ D p (F.e a)) := by
      rw [← h]; exact Submodule.subset_span ⟨b, rfl⟩
    have h2 := Submodule.apply_mem_span_image_of_mem_span ΦO hm
    have e : ΦO (frFac Z.δ p b.castSucc • baseChange₂ D p (F.e b)) = frFac Z.δ p b.castSucc := by
      show Φ _ = _
      rw [map_smul, hΦ, if_pos rfl, smul_eq_mul, mul_one]
    rw [e] at h2
    refine bt_mem_O_of_span Z p ?_ h2
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    show Φ _ ∈ _
    rw [hΦ]; split_ifs
    · exact Subring.one_mem _
    · exact Subring.zero_mem _
  · have hm : baseChange₂ D p (F.e b) ∈ Submodule.span (Z.M p).L.O
        (Set.range fun a : Fin D.R.rS => frFac Z.δ p a.castSucc • baseChange₂ D p (F.e a)) := by
      rw [h]; exact Submodule.subset_span ⟨b, rfl⟩
    have h2 := Submodule.apply_mem_span_image_of_mem_span ΦO hm
    have e : ΦO (baseChange₂ D p (F.e b)) = 1 := by show Φ _ = _; rw [hΦ, if_pos rfl]
    rw [e] at h2
    have hsub : ΦO '' (Set.range fun a : Fin D.R.rS => frFac Z.δ p a.castSucc • baseChange₂ D p (F.e a)) ⊆
        (Submodule.span (Z.M p).L.O {frFac Z.δ p b.castSucc} : Set (D.s.atP p).Ep) := by
      rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
      show Φ _ ∈ _
      rw [map_smul, hΦ, smul_eq_mul]
      split_ifs with hab
      · subst hab; rw [mul_one]; exact Submodule.subset_span rfl
      · rw [mul_zero]; exact Submodule.zero_mem _
    have h3 := Submodule.span_le.2 hsub h2
    obtain ⟨o, ho⟩ := Submodule.mem_span_singleton.1 h3
    exact ⟨o, o.2, ho⟩
end Formalism.L2.SG.Pf.BBTie
