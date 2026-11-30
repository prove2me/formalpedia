-- Prove2me | solution 1 for PositivityTheory.Xgn.good_lattice_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:10:49.099907+00:00
-- url     : https://prove2.me/submissions/e0082f82-8e36-4b88-b94c-a50c546da8e7

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_a4.hex_c3.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandBc
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_b0.hex_4c.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_FirstLatticeBaseChange
import Theorems.hex_62.hex_48.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_locFree_retract
import Theorems.hex_46.hex_be.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_stdLat
import Theorems.hex_3a.hex_55.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_linMap_single
import Theorems.hex_5e.hex_b1.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_af
import Theorems.hex_f2.hex_3c.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_mem_xId
import Theorems.hex_fd.hex_45.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_af_retract
import Theorems.hex_52.hex_17.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_xId_retract
import Theorems.hex_2f.hex_66.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_isBC
import Theorems.hex_0b.hex_86.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_vanSub_bc
import Theorems.hex_44.hex_4f.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_charSub_bc
import Theorems.hex_a3.hex_03.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_range_bc
import Theorems.hex_2a.hex_43.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_first_lattice_base_change
import Theorems.hex_5f.hex_02.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_af_bc
import Theorems.hex_33.hex_49.Thm_PositivityTheory_Xgn_GoodLatticeBaseChange_xId_bc
import Theorems.hex_75.hex_99.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeBC_locFree_baseChange
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem
import Theorems.hex_1d.hex_23.Thm_PositivityTheory_Xgn_t_dotdual_bc
import Theorems.hex_b2.hex_9e.Thm_PositivityTheory_Xgn_t_summand_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory.Xgn.GoodLatticeBaseChange
namespace PositivityTheory.Xgn
theorem _root_.solution : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → D.Good₁ R p χ → (∀ τ, LocFree R n (D.af R p (χ τ)) ∧ LocFree R n (D.hh R p (χ τ)) ∧ D.af R p (χ τ) ≤ stdLat R _ ∧ ∀ i, LocFree R 1 (D.xId (χ τ) i)) ∧ ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → (D.bc RC).Good₁ RC p (fun τ a => algebraMap Ω C (χ τ a)) ∧ ∀ τ, (D.bc RC).af RC p (fun a => algebraMap Ω C (χ τ a)) = spanOver RC (bcMap Ω C _ '' D.af R p (χ τ)) ∧ (D.bc RC).hh RC p (fun a => algebraMap Ω C (χ τ a)) = spanOver RC (bcMap Ω C _ '' D.hh R p (χ τ)) ∧ ∀ i, (D.bc RC).xId (fun a => algebraMap Ω C (χ τ a)) i = spanOver RC (algebraMap Ω C '' D.xId (χ τ) i) := by
  intro o Ω _ _ _ F _ _ _ n Sg r s D R p w χ hχ hB hG
  obtain ⟨-, -, -, -, hχ⟩ := hχ
  have haf : ∀ τ, LocFree R n (D.af R p (χ τ)) := fun τ => by
    obtain ⟨π, a1, a2⟩ := af_retract R D p (χ τ) (hχ τ).1 (hχ τ).2.1 (hG.lin τ)
    refine locFree_retract R hG.l1 (fun a ha e he => ?_) (by simp) (linMap n (χ τ)) π a1
      (fun _ h => h) a2
    rw [mem_af, map_smul]
    exact hG.l1.1 a ha _ he
  refine ⟨fun τ => ⟨haf τ, ?_, ?_, fun i => ?_⟩, ?_⟩
  · exact (PositivityTheory.Xgn.t_dotdual_bc R R (fun _ h => h) n _ (haf τ)).1
  · intro l hl
    refine (mem_stdLat R l).2 fun j => ?_
    rw [← linMap_single (χ τ) (hχ τ).1 (hχ τ).2.1 l j]
    have hle : D.l1 R p ≤ stdLat R _ := by
      refine sup_le hB.M_le ?_
      rintro _ ⟨g, hg, rfl⟩
      exact (mem_stdLat R _).2 fun x => R.mul_mem (natCast_mem R p) ((mem_stdLat R g).1 hg x)
    exact (mem_stdLat R _).1 (hle hl) _
  · obtain ⟨j, π, a1, a2, a3, -, -⟩ := xId_retract D (χ τ) (hχ τ).2.1 i (hG.van _) (hG.char τ i)
    refine locFree_retract R hB.freeM (fun a ha e he => ?_) (by simp) j π a1 a2 a3
    obtain ⟨m, hm, v, hv, h⟩ := (mem_xId _ _ _ _).1 he
    exact (mem_xId _ _ _ _).2 ⟨a • m, hB.freeM.1 a ha m hm, a • v, Submodule.smul_mem _ _ hv,
      by rw [← smul_add, h, smul_smul, smul_eq_mul]⟩
  intro C _ _ _ _ RC hR
  refine ⟨⟨?_, fun τ => ?_, fun i => ?_, fun τ i => ?_⟩, fun τ => ?_⟩
  · rw [first_lattice_base_change R RC D p hR]
    exact LocFreeBC.locFree_baseChange R RC hR _ (isBC _) _ _ hG.l1
  · rw [first_lattice_base_change R RC D p hR, range_bc]
    exact (PositivityTheory.Xgn.t_summand_bc R RC hR _ (isBC _) _ _ hG.l1.1 (hG.lin τ)).1
  · rw [vanSub_bc (Ω := Ω)]
    exact (PositivityTheory.Xgn.t_summand_bc R RC hR _ (isBC _) _ _ hB.freeM.1 (hG.van i)).1
  · rw [charSub_bc]
    exact (PositivityTheory.Xgn.t_summand_bc R RC hR _ (isBC _) _ _ hB.freeM.1 (hG.char τ i)).1
  · have h := af_bc R RC D p hR (χ τ) (hχ τ).1 (hχ τ).2.1 (hG.lin τ)
    refine ⟨h, ?_, fun i => xId_bc RC D (χ τ) (hχ τ).2.1 i (hG.van _) (hG.char τ i)⟩
    unfold LieLatticeData.hh
    rw [h]
    exact (PositivityTheory.Xgn.t_dotdual_bc R RC hR n _ (haf τ)).2.2
end PositivityTheory.Xgn
