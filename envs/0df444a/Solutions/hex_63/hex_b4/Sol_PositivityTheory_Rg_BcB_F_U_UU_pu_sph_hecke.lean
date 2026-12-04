-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.U.UU.pu_sph_hecke
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:39:48.482466+00:00
-- url     : https://prove2.me/submissions/fe7881dc-4452-49c7-96ff-7f92dead6d15

import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_2a.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphStarU
import Definitions.hex_96.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphericalHeckeUnitary_PuSphHecke
import Theorems.hex_ed.hex_2a.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_hz
import Theorems.hex_42.hex_97.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_lev
import Theorems.hex_d1.hex_88.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_inl
import Theorems.hex_5a.hex_bf.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_self
import Theorems.hex_cc.hex_0b.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_ne
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam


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
theorem _root_.solution (hL : LocAlg) (hB : LevelOff S B K') (l : List (UGen E n)) (hl : ∀ x ∈ l, x.Ok S B)
    (w : Pl E) (hw : w ∉ B) : IsHecke (KL n w) (UGen.sph l w) := by
  have hlev := pu_lev hB w hw
  induction l with
  | nil =>
    have h := (hL E n w (SmIrr.triv _) (KL n w) hlev 0 0 (pu_hz _) (pu_hz _)).2.2.2.2.2.2.1
    rw [Subgroup.relIndex_self, Nat.cast_one] at h
    exact h
  | cons x l ih =>
    have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rcases x with c | ⟨w0, h⟩
    · rw [pu_sph_inl]; exact ih'
    · by_cases hw0 : w0 = w
      · subst hw0
        have hh : IsHecke (KL n w0) h := (hl _ List.mem_cons_self).2.2
        rw [pu_sph_self]
        exact (hL E n w0 (SmIrr.triv _) (KL n w0) hlev h _ hh ih').2.2.1
      · rw [pu_sph_ne _ _ _ _ hw0]; exact ih'
end PositivityTheory.Rg.BcB.F.U.UU
