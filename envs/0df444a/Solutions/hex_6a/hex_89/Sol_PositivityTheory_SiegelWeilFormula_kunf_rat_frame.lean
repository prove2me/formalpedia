-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.kunf.rat_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T22:24:25.148519+00:00
-- url     : https://prove2.me/submissions/11af68a4-7486-4c62-ab2f-bf223b5c1edf

import Definitions.hex_72.hex_6d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MatrixOfUnipotentFrame
import Definitions.hex_54.hex_de.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_CellsSub
import Definitions.hex_08.hex_d6.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnfoldingCompactness_MemStabiliserIffFrameLowerBlock
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_2a.hex_66.Thm_GlobalTheory_Doubling_IsMaj_dbl
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_0d.hex_38.Thm_GlobalTheory_ThK_Dbl_incM_inj
import Theorems.hex_94.hex_a3.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_mul__723c414932d5
import Theorems.hex_da.hex_9b.Thm_P2M_PositivityTheory_SiegelWeilFormula_kunf_incM_transpose__0c77ed980cb8
import Theorems.hex_c1.hex_0c.Thm_PositivityTheory_SiegelWeilFormula_kunf_frame_eq
import Theorems.hex_b5.hex_72.Thm_PositivityTheory_SiegelWeilFormula_kunf_incM_jw
import Theorems.hex_18.hex_3c.Thm_PositivityTheory_SiegelWeilFormula_kunf_incM_map_cA
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.kunf
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {Y : Spc F E n} {b : GL (Fin n ⊕ Fin n) E} {nb : nA σ Y b → G2 σ Y}
namespace PositivityTheory.SiegelWeilFormula.kunf
theorem _root_.solution {ε : ℤˣ} (hε : b.1ᵀ * dbl Y.J * b.1.map σ = Matrix.fromBlocks 0 1 (((ε : ℤ) : E) • 1) 0)
    {γ : G2 σ Y} (hγ : γ ∈ rat2 σ Y) :
    ∃ M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) E, inFrame b γ = incM F M ∧
      Mᵀ * jw n ((ε : ℤ) : E) * M.map σ = jw n ((ε : ℤ) : E) := by
  obtain ⟨g, hg⟩ := hγ
  have hm : mat2 γ = incM F g.1 := (congrArg Units.val hg).symm
  have hM : inFrame b γ = incM F ((b⁻¹).1 * g.1 * b.1) := by
    show incM F (b⁻¹).1 * mat2 γ * incM F b.1 = _
    rw [hm, incM_mul', incM_mul']
  refine ⟨_, hM, ?_⟩
  apply incM_inj (F := F)
  have h := frame_eq hε γ
  rw [hM] at h
  rw [incM_mul', incM_mul', incM_jw, ← incM_map_cA, incM_transpose', map_intCast]
  exact h
end PositivityTheory.SiegelWeilFormula.kunf
