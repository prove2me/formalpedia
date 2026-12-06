-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.U.UU.pu_prod
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:32:47.668267+00:00
-- url     : https://prove2.me/submissions/e8262c62-769a-423c-b35f-d745c77d250a

import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_2a.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphStarU
import Definitions.hex_96.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphericalHeckeUnitary_PuSphHecke
import Theorems.hex_ed.hex_2a.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_hz
import Theorems.hex_63.hex_b4.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_hecke
import Theorems.hex_cc.hex_0b.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_ne
import Theorems.hex_5a.hex_bf.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_sph_self
import Theorems.hex_03.hex_d4.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_supp
import Theorems.hex_e0.hex_01.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_tw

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
theorem solution (hL : LocAlg) (h1 : SphOne) (hC : CompUnit) (hS : SphStarU) (hE : GlobalTheory.BCT.Unr E) (hB : LevelOff S B K')
    (i : F.ι) (l : List (UGen E n)) (hl : ∀ x ∈ l, x.Ok S B) :
    (l.map fun x => x.p F i).prod =
      UGen.sc l * ∏ᶠ w ∈ S \ ↑B, twTr (F.σ i w).ρ (KL n w) (KL n w) (UGen.sph l w) LinearMap.id := by
  induction l with
  | nil =>
    have h : ∏ᶠ w ∈ S \ ↑B, twTr (F.σ i w).ρ (KL n w) (KL n w) (UGen.sph ([] : List (UGen E n)) w) LinearMap.id = 1 :=
      (finprod_mem_congr (g := fun _ => (1 : ℂ)) rfl fun w hw =>
        (pu_tw h1 hC hS hE hB i w hw.1 hw.2 0 0 (pu_hz _) (pu_hz _)).2).trans (finprod_mem_one _)
    rw [h, mul_one]
    rfl
  | cons x l ih =>
    have ih' := ih fun y hy => hl y (List.mem_cons_of_mem _ hy)
    rcases x with c | ⟨w0, h⟩
    · rw [List.map_cons, List.prod_cons, ih']
      show c * (UGen.sc l * _) = (c * UGen.sc l) * ∏ᶠ w ∈ S \ ↑B, twTr (F.σ i w).ρ (KL n w) (KL n w) (UGen.sph l w) LinearMap.id
      rw [mul_assoc]
    · obtain ⟨hw0, hw0B, hh⟩ := hl _ List.mem_cons_self
      set t0 := twTr (F.σ i w0).ρ (KL n w0) (KL n w0) h LinearMap.id with ht0
      have hP : ∏ᶠ w ∈ S \ ↑B, twTr (F.σ i w).ρ (KL n w) (KL n w) (UGen.sph (Sum.inr ⟨w0, h⟩ :: l) w) LinearMap.id =
          t0 * ∏ᶠ w ∈ S \ ↑B, twTr (F.σ i w).ρ (KL n w) (KL n w) (UGen.sph l w) LinearMap.id := by
        rw [finprod_mem_congr (g := fun w => (if w = w0 then t0 else 1) *
          twTr (F.σ i w).ρ (KL n w) (KL n w) (UGen.sph l w) LinearMap.id) rfl ?_]
        · rw [finprod_mem_mul_distrib' ?_ (pu_supp h1 hC hS hE hB i l)]
          · congr 1
            rw [finprod_eq_single _ w0 (fun x hx => by simp [hx])]
            simp [show w0 ∈ S \ ↑B from ⟨hw0, hw0B⟩]
          · refine (Set.finite_singleton w0).subset fun w hw => ?_
            by_contra hne
            exact hw.2 (if_neg hne)
        · intro w hw
          rcases eq_or_ne w w0 with rfl | hne
          · rw [if_pos rfl, pu_sph_self]
            exact (pu_tw h1 hC hS hE hB i w hw.1 hw.2 h _ hh (pu_sph_hecke hL hB l (fun y hy => hl y
              (List.mem_cons_of_mem _ hy)) w hw.2)).1
          · rw [if_neg hne, one_mul, pu_sph_ne _ _ _ _ (Ne.symm hne)]
      rw [List.map_cons, List.prod_cons, ih']
      show t0 * (UGen.sc l * _) = (1 * UGen.sc l) * _
      rw [hP, one_mul, mul_left_comm]
