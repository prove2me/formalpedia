-- Prove2me | solution 1 for GlobalTheory.MtInType.mem_Q_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:43:47.351906+00:00
-- url     : https://prove2.me/submissions/67c318ce-31e1-4b21-a4b1-c212bc576eee

import Definitions.hex_97.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DatVtEq
import Definitions.hex_61.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemRationalGLOfUnitaryGroupGramUnitGram
import Definitions.hex_fa.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdFrameLevelSubgroupBoundedOpenHyperspecialStatement
import Definitions.hex_31.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteLevelFormsIffStdGroupTypeSpace
import Theorems.hex_d3.hex_c5.Thm_GlobalTheory_MtInType_km_eq
import Theorems.hex_3f.hex_eb.Thm_GlobalTheory_MtInType_rowFrameImage_mem_levelQ_iff_swap
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_3e.hex_4f.Thm_Formalism_L2_DIV_mem_lev
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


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
namespace GlobalTheory.MtInType
theorem _root_.solution (hg : V.gram = 1) {P : principalLevelFrame.RowPsi V V.rank} (hU : UnitFr P) (g : Formalism.AUTREP.GAf D.host.E V.rank) :
    toGf P g ∈ (levEnv V 1 (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)).Q ↔
      km D V.rank g ∈ parLev D.sp.cm (1 : Matrix (Fin V.rank) (Fin V.rank) D.host.E) 1
        (flagL (datV D V.rank hr Pg Q (LevelP.triv _ _ _) chi xi)) := by
  rw [rowFrameImage_mem_levelQ_iff_swap, km_eq P hU, hg, mem_lev]
  exact ⟨fun h => h.1, fun h => ⟨h, Subgroup.mem_top _⟩⟩
end GlobalTheory.MtInType
