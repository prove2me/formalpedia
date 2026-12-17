-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Final.van_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:09.691681+00:00
-- url     : https://prove2.me/submissions/adb109b4-69a6-42e0-8baf-70638a4d35ea

import Definitions.hex_a2.hex_0b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_LocalTraceForms_TraceForm
import Definitions.hex_b9.hex_fd.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_NilCore
import Definitions.hex_78.hex_2e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_FiniteDimensionalDescent_Imports
import Definitions.hex_73.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_TraceFormAlt
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ce.hex_e1.Thm_GlobalTheory_Core_Rk_TrueD_elim
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Final
open PositivityTheory.RgUd.T PositivityTheory.RgUd.TP
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.TP.Final
theorem _root_.solution (hD : Desc k) (h1 : LocOff k) (h2 : LocAll k) (h3 : Transl k) (h4 : NilCore k) :
    ∀ (n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), CR Z → Van Z := by
  obtain ⟨μ, hμ⟩ := hD
  suffices h : ∀ (m n : ℕ) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k)), μ n Z = m → CR Z → Van Z from
    fun n Z hZ => h _ n Z rfl hZ
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro n Z hm hZ
    have hP : ∀ χ : Polynomial k, ∃ (r : ℕ) (F : Fin r → Set (Matrix (Fin n) (Fin n) k)), IsPieces Z χ F ∧ ∀ i,
        (∃ c ∈ Z, ∀ x ∈ F i, IsNilpotent (x - c)) ∨ FibVan Z (F i) := fun χ => by
      obtain ⟨r, F, hF, hi⟩ := hμ n Z hZ χ
      exact ⟨r, F, hF, fun i => (hi i).imp_right fun h => h fun n' Z' hZ' hlt => ih _ (hm ▸ hlt) n' Z' rfl hZ'⟩
    have hN := h4 n Z hZ (h1 n Z hZ hP)
    refine h2 n Z hZ fun χ => ?_
    obtain ⟨r, F, hF, hi⟩ := hP χ
    exact ⟨r, F, hF, fun i => (hi i).elim (fun ⟨c, hc, hx⟩ => h3 n Z hZ hN c hc _ (hF.1 i).2.1 hx) id⟩
end PositivityTheory.RgUd.TP.Final
