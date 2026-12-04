-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.U.UU.pu_sph_off
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:39:50.548745+00:00
-- url     : https://prove2.me/submissions/5b830f7e-065a-443c-808a-aaa50a8a9eb4

import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_2a.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphStarU
import Definitions.hex_96.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphericalHeckeUnitary_PuSphHecke
import Theorems.hex_d1.hex_88.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_inl
import Theorems.hex_cc.hex_0b.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_ne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply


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
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.U PositivityTheory.Rg.BcB.F.U.UU
open PositivityTheory.Rg.BcB.F.Eig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable {S : Set (Pl E)} {lam : InfinitePlace E → DomWeight n} {K' : ∀ w : Pl E, Subgroup (UL n w)}
  {F : UFam S lam K'} {B : Finset (Pl E)}
namespace PositivityTheory.Rg.BcB.F.U.UU
theorem _root_.solution (l : List (UGen E n)) (w : Pl E) (hw : w ∉ pu_pls l) :
    UGen.sph l w = (KL n w : Set (UL n w)).indicator 1 := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    have hw' : w ∉ pu_pls l := fun h => hw (by
      unfold pu_pls at h ⊢
      rw [List.mem_toFinset, List.mem_filterMap] at h ⊢
      obtain ⟨a, ha, hb⟩ := h
      exact ⟨a, List.mem_cons_of_mem _ ha, hb⟩)
    rcases x with c | ⟨w0, h⟩
    · rw [pu_sph_inl, ih hw']
    · have hne : w0 ≠ w := by
        rintro rfl
        apply hw
        unfold pu_pls
        rw [List.mem_toFinset, List.mem_filterMap]
        exact ⟨_, List.mem_cons_self, rfl⟩
      rw [pu_sph_ne _ _ _ _ hne, ih hw']
end PositivityTheory.Rg.BcB.F.U.UU
