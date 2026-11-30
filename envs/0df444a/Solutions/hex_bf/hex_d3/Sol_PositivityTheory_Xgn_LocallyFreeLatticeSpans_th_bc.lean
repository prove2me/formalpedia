-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.th_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:59:03.962372+00:00
-- url     : https://prove2.me/submissions/79899458-b86d-4379-9568-b69e8b525753

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_49.hex_71.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_mem_std
import Theorems.hex_3d.hex_70.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_sec_fst
import Theorems.hex_eb.hex_5a.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_fst
import Theorems.hex_27.hex_20.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_snd
import Theorems.hex_e0.hex_58.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_ker_fst
import Theorems.hex_98.hex_4c.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_mul
import Theorems.hex_75.hex_bf.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_isBC
import Theorems.hex_f6.hex_a0.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_aug_apply
import Theorems.hex_de.hex_5c.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_aug
import Theorems.hex_1d.hex_23.Thm_PositivityTheory_Xgn_t_dotdual_bc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.LocallyFreeLatticeSpans
open PositivityTheory.Xgn.A_graph_restrict_bc
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [Fintype F] {n : ℕ}
  {Sg : Type} {r s : Sg → ℕ} {D : LieLatticeData Ω F n Sg r s} {R : Subalgebra o Ω} {p : ℕ} {w : Ω}
  {C : Type} [Field C] [Algebra o C] [Algebra Ω C] {RC : Subalgebra o C}
namespace PositivityTheory.Xgn.LocallyFreeLatticeSpans
theorem _root_.solution [IsScalarTower o Ω C] (hD : D.Base R p w) (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC)
    (τ : Sg) :
    (∀ g, (∃ m, (g, m) ∈ (D.bc RC).Th τ) ↔ g ∈ (D.bc RC).M ∧ g 0 = 0) ∧
    (∀ m, (∃ g, (g, m) ∈ (D.bc RC).Th τ) ↔ m ∈ dotDual RC ((D.bc RC).lie τ)) ∧
    ∀ m, (0, m) ∈ (D.bc RC).Th τ ↔ m ∈ mulLat (p : C) (dotDual RC ((D.bc RC).lie τ)) := by
  have hpC : algebraMap Ω C (p : Ω) = (p : C) := map_natCast _ p
  have haug : ∀ g ∈ D.M, aug Ω (0 : Fin n → F) g ∈ D.M := fun g hg =>
    D.M.sub_mem hg (hD.freeM.1 _ ((mem_std R _).1 (hD.M_le hg) 0) _ hD.one_mem)
  obtain ⟨t1, t2, t3⟩ := hD.th τ
  have sT : ∀ a ∈ R, ∀ v ∈ D.Th τ, a • v ∈ D.Th τ := fun a ha => (hD.stable τ a ha).2.2
  dsimp only [LieLatticeData.bc]
  have hdual :=
    (PositivityTheory.Xgn.t_dotdual_bc R RC hR _ _ (hD.free τ).1).2.2
  rw [hdual]
  refine ⟨fun g => ?_, fun m => ?_, fun m => ?_⟩
  · exact (span_fst RC (bcMap Ω C _) (bcMap Ω C _) (D.Th τ) {g | g ∈ D.M ∧ g 0 = 0} t1 g).trans
      (span_aug RC 0 D.M haug g)
  · exact span_snd RC (bcMap Ω C _) (bcMap Ω C _) (D.Th τ) (dotDual R (D.lie τ)) t2 m
  · rw [← hpC, ← span_mul]
    refine span_ker_fst RC (bcMap Ω C _) (bcMap Ω C _) (isBC Ω C _) (D.Th τ)
      (sec_fst R (D.Th τ) sT (aug Ω 0) _ hD.freeM
        (fun v hv => (t1 _).2 ⟨haug v hv, by simp [aug_apply]⟩) fun v z h => ?_)
      (mulLat (p : Ω) (dotDual R (D.lie τ))) t3 m
    obtain ⟨h1, h2⟩ := (t1 v).1 ⟨z, h⟩
    exact ⟨h1, by simp [aug_apply, h2]⟩
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
