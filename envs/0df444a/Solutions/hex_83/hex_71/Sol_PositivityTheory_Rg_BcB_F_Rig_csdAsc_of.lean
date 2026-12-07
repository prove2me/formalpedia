-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Rig.csdAsc_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T13:15:15.071518+00:00
-- url     : https://prove2.me/submissions/c53fdb2a-7063-4495-a760-51a9ec98417f

import Mathlib
import Definitions.hex_d7.hex_29.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_ThetaOfCsdR
import Definitions.hex_c2.hex_62.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_BaseChangeIsobaricNOf
import Definitions.hex_72.hex_14.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_SatakeRigidity_SplitSatPre
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_7e.hex_6b.Thm_GlobalTheory_LvT_Shared_refl
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.DiscSpec PositivityTheory.Rg.Rs
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Rig
namespace PositivityTheory.Rg.BcB.F.Rig
theorem _root_.solution (h1 : Strings) (h2 : CuspCsd) {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} (D : Pre E n)
    (hr : D.Reg) (ht : D.ThetaStable) (i : Fin D.c) : PositivityTheory.Rg.BcN.CsdAsc (D.V i) := by
  obtain ⟨a, d, P, ha, hd, hu, hn, he⟩ := h1 E n D hr i
  have e := he P (Setoid.refl (α := CuspSub E a) P)
  exact ⟨a, d, P, hu, hn, h2 E n D hr ht i a d P ha hd hu hn e, e⟩
end PositivityTheory.Rg.BcB.F.Rig
