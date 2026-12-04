-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.U.uMod_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T20:21:20.371015+00:00
-- url     : https://prove2.me/submissions/77810ab2-b736-4db7-8d05-ea4c79422ec3

import Definitions.hex_e9.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SetupEig
import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Theorems.hex_1c.hex_4f.Thm_PositivityTheory_Rg_BcB_F_U_sph_line
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.U
open PositivityTheory.Rg.BcB.F.Eig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
attribute [instance] UFam.ft
namespace PositivityTheory.Rg.BcB.F.U
theorem _root_.solution (h1 : SphOne) (h2 : SpecTrace) (hE : GlobalTheory.BCT.Unr E) {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n}
    {K' : ∀ w : Pl E, Subgroup (UL n w)} (F : UFam S lam K') {B : Finset (Pl E)} (hB : LevelOff S B K')
    (g : ∀ w : Pl E, UL n w → ℂ) : Nonempty (UMod F B g) := by
  obtain ⟨d, blk, u, a, b, c⟩ := h2 E n S B hB.1 K' hB.2.1 (fun w _ hw => hB.2.2 w hw) F.ι F.σ
    (fun i w hw => ((F.comp i).2.2.2 w hw).2.2 _ (hB.2.1.1 w).1) (sph_line h1 hE F hB) g
  exact ⟨⟨d, blk, u, a, b, c⟩⟩
end PositivityTheory.Rg.BcB.F.U
