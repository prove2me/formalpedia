-- Prove2me | solution 1 for GlobalTheory.MtInType.mem_stdJ_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:56:47.797909+00:00
-- url     : https://prove2.me/submissions/34acf859-b2b1-467f-8c67-6e9453b118a8

import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_31.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpace
import Theorems.hex_b3.hex_a9.Thm_GlobalTheory_MtInType_mem_Q_iff
import Theorems.hex_16.hex_7e.Thm_GlobalTheory_MtInType_mem_stdFrameLevelSubgroup_iff_parabolicLevel
import Theorems.hex_de.hex_e4.Thm_GlobalTheory_MtInType_mem_levPOf_H
import Theorems.hex_99.hex_ac.Thm_GlobalTheory_MtInType_red_eq
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_0f.hex_1a.Thm_Formalism_L2_Col_SameAt_trans
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_6e.hex_86.Thm_Formalism_L2_mem_Q_iff
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Formalism.L2 Formalism.L2.Host Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.MtIn
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.MtInType
variable {D : D7}
variable {V : HSp D} (hr : D.R.r ≤ V.rank) (Pg Q : Finset (Pl D.host.E)) (chi xi : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ)
variable {G₀ : Type} [Group G₀]
namespace GlobalTheory.MtInType
theorem _root_.solution (hg : V.gram = 1) {P : principalLevelFrame.RowPsi V V.rank} (hU : UnitFr P)
    (red : (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).Q →* G₀) (eG : G₀ ≃* G0 Pg D.R.r)
    (P₀ : Subgroup G₀) (ψ₀ : P₀ →* D.what₂.LLˣ)
    (hred : ∀ q : (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).Q, eG (red q) =
      rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (Formalism.UG.bc (swapAE D) ((q : Bridge.Gf V) : GL _ _)))
    (g : Formalism.AUTREP.GAf D.host.E V.rank) :
    g ∈ stdJ (datV D V.rank hr Pg Q (levPOf eG D.what₂.embLL P₀ ψ₀) chi xi) ↔
      ∃ h : toGf P g ∈ (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).Q, red ⟨_, h⟩ ∈ P₀ := by
  have hQ := mem_Q_iff hr Pg Q chi xi hg hU (P := P) g
  have hH : ∀ h : toGf P g ∈ (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).Q,
      rTup 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi) (km D V.rank g) ∈ (levPOf eG D.what₂.embLL P₀ ψ₀).H ↔
        red ⟨_, h⟩ ∈ P₀ := by
    intro h
    rw [← red_eq hr Pg Q chi xi hU red eG hred g h]
    exact mem_levPOf_H Pg eG D.what₂.embLL P₀ ψ₀ _
  refine (mem_stdFrameLevelSubgroup_iff_parabolicLevel hr Pg Q chi xi _ g).trans ?_
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hQ.2 h1, (hH (hQ.2 h1)).1 h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨hQ.1 h1, (hH h1).2 h2⟩
end GlobalTheory.MtInType
