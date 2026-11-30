-- Prove2me | solution 1 for PositivityTheory.Xgn.LocallyFreeLatticeSpans.gam_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:58:58.148138+00:00
-- url     : https://prove2.me/submissions/c6d79014-3fa1-46f9-ab38-6c0f0aff6d62

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemSpanOverOfMem
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_13.hex_dd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XGraphRestrictBc
import Definitions.hex_4c.hex_0d.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_CharacterDataBaseChange
import Theorems.hex_e1.hex_46.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_locFree_std
import Theorems.hex_4c.hex_0f.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_locFree_div
import Theorems.hex_3d.hex_70.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_sec_fst
import Theorems.hex_82.hex_ee.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_sec_snd
import Theorems.hex_eb.hex_5a.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_fst
import Theorems.hex_e0.hex_58.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_ker_fst
import Theorems.hex_87.hex_6d.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_ker_snd
import Theorems.hex_ca.hex_25.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_div
import Theorems.hex_a6.hex_71.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_span_std
import Theorems.hex_75.hex_bf.Thm_PositivityTheory_Xgn_LocallyFreeLatticeSpans_isBC
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_main
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeSchanuel_main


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
theorem _root_.solution (hD : D.Base R p w) (hw0 : w ≠ 0) (hR : ∀ a ∈ R, algebraMap Ω C a ∈ RC) (τ : Sg) :
    (∀ a, (∃ b, (a, b) ∈ (D.bc RC).Gam τ) ↔ algebraMap Ω C w • a ∈ (D.bc RC).W τ) ∧
    (∀ b, (0, b) ∈ (D.bc RC).Gam τ ↔ b ∈ stdLat RC _) ∧
    ∀ a, (a, 0) ∈ (D.bc RC).Gam τ ↔ a ∈ (D.bc RC).W τ := by
  have hstd := locFree_div R hw0 (locFree_std R n)
  obtain ⟨g1, g2, g3⟩ := hD.gam τ
  obtain ⟨d1, d2, d3, d4⟩ := hD.del τ
  obtain ⟨-, fW, -, fH⟩ := hD.free τ
  have sG : ∀ a ∈ R, ∀ v ∈ D.Gam τ, a • v ∈ D.Gam τ := fun a ha => (hD.stable τ a ha).1
  have sD : ∀ a ∈ R, ∀ v ∈ D.Del τ, a • v ∈ D.Del τ := fun a ha => (hD.stable τ a ha).2.1
  dsimp only [LieLatticeData.bc]
  refine ⟨fun a => ?_, fun b => ?_, fun a => ?_⟩
  · exact (span_fst RC (bcMap Ω C _) (bcMap Ω C _) (D.Gam τ) (divLat w (D.W τ)) g1 a).trans
      (span_div RC (bcMap Ω C _) hw0 (D.W τ) a)
  · rw [← span_std RC R hR (Fin n)]
    exact span_ker_fst RC (bcMap Ω C _) (bcMap Ω C _) (isBC Ω C _) (D.Gam τ)
      (sec_fst R (D.Gam τ) sG LinearMap.id _ (locFree_div R hw0 fW) (fun v hv => (g1 v).2 hv)
        fun v z h => ⟨(g1 v).1 ⟨z, h⟩, rfl⟩) (stdLat R (Fin n)) g2 b
  · have hK := (LocFreeSchanuel.main R n (s τ) _ _ _ (D.Del τ) hstd (locFree_div R hw0 fH) fH sD
      (fun v z h => ⟨(d1 v).1 ⟨z, h⟩, (d2 z).1 ⟨v, h⟩⟩) (fun v hv => (d1 v).2 hv) d3
      (fun z hz => (d2 z).2 hz)).2
    exact span_ker_snd RC (bcMap Ω C _) (bcMap Ω C _) (isBC Ω C _) (D.Gam τ)
      (sec_snd R (D.Gam τ) sG _ hK fun z => (d4 z).symm) (D.W τ) g3 a
end PositivityTheory.Xgn.LocallyFreeLatticeSpans
