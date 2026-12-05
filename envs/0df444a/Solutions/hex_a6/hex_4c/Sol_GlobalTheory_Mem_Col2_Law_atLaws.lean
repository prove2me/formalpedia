-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Law.atLaws
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:02:21.33032+00:00
-- url     : https://prove2.me/submissions/be887253-83b6-49fc-b0bc-fe71ae7d29c4

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_a4.hex_68.Thm_GlobalTheory_Mem_Col2_Law_Fi_fd
import Theorems.hex_da.hex_8c.Thm_GlobalTheory_Mem_Col2_Law_diaMul
import Theorems.hex_f2.hex_38.Thm_GlobalTheory_Mem_Col2_Law_diaOne
import Theorems.hex_bb.hex_ff.Thm_GlobalTheory_Mem_Col2_Law_mem_Fi
import Theorems.hex_55.hex_8b.Thm_GlobalTheory_Mem_Col2_Law_tr_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Law
open Formalism.L2.Forms
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι]
variable {R : Ranks} {I : ChainIn E K ι R} (J : AtIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
theorem solution (hI : I.Ok) (h : J.Ok) (hc : ι → HCParam R) : J.Laws emb σ hc := by
  exact {
    one := diaOne J emb σ h
    mul := diaMul J emb σ h
    fd := Fi_fd _ (hI.step 0) emb σ _
    stable := by
      rintro P a _ ⟨φ, hφ, rfl⟩
      exact mem_Fi _ h.free0 emb σ _ _ fun c => tr_mem _ emb σ _ _ _ (hφ _).1 }
