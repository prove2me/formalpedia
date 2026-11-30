-- Prove2me | solution 1 for Formalism.MainNotions.DeltaInvariantLattices.wach_theorem_iff_properties
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:49:49.716795+00:00
-- url     : https://prove2.me/submissions/a92ab30d-5d8f-4bc9-88c7-3801c87b1168

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_4b.hex_52.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DeltaInvariantLattices
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations PowerSeries Module TensorProduct
namespace Formalism.MainNotions.DeltaInvariantLattices
theorem _root_.solution (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (C : CmpOf D.loc D.locA HW F) : thm1 D HW F C ↔ P1 D HW F ∧ P2 D HW F ∧ P3 D HW F C ∧ P4 D HW F C ∧
    P5 D HW F ∧ P6 D HW F ∧ P7 D HW F ∧ P8 D HW F ∧ P9 D HW F ∧ product_first_zeroth_parts D HW F := by
  unfold thm1 wachTheoremLocal WachMainTheorem P1 P2 P3 P4 P5 P6 P7 P8 P9 product_first_zeroth_parts p1L p2L p3L p4L p5L p6L p7L p8L p9L p10L
  constructor
  · intro h
    exact ⟨fun l _ K s LL hg => (h l K s LL hg).1,
      fun l _ K s LL hg => (h l K s LL hg).2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.2.2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.2.2.2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.2.2.2.2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.2.2.2.2.2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.2.2.2.2.2.2.1,
      fun l _ K s LL hg => (h l K s LL hg).2.2.2.2.2.2.2.2.2⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ l _ K s LL hg
    exact ⟨h1 l K s LL hg, h2 l K s LL hg, h3 l K s LL hg, h4 l K s LL hg, h5 l K s LL hg, h6 l K s LL hg, h7 l K s LL hg, h8 l K s LL hg, h9 l K s LL hg, h10 l K s LL hg⟩
end Formalism.MainNotions.DeltaInvariantLattices
