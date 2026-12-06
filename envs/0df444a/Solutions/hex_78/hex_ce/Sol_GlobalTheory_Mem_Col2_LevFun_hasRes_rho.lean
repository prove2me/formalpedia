-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevFun.hasRes_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:48:24.743032+00:00
-- url     : https://prove2.me/submissions/befed859-acc8-430a-87fb-befad60982ef

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_13.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseFieldsPrimesOk
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_58.hex_a8.Def_Formalism_LocalToGlobal_Columns_RecLevelLocF
import Definitions.hex_eb.hex_f0.Def_Formalism_LocalToGlobal_Columns_RecLevelLocP
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_82.hex_25.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelFunctionalLevelVectorLaws
import Definitions.hex_3d.hex_0d.Def_Formalism_LocalToGlobal_Columns_AdelicLemmas
import Definitions.hex_32.hex_74.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChartTiedLevelChain
import Theorems.hex_49.hex_e4.Thm_GlobalTheory_Mem_Col2_LevFun_adAt_eps
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_dd.hex_fe.Thm_Formalism_UG_P_afsplit_IE_int
import Theorems.hex_07.hex_3e.Thm_Formalism_UG_P_afsplit_decomp
import Theorems.hex_f0.hex_54.Thm_GlobalTheory_Mem_Col2_ColIn_Ok_hm
import Theorems.hex_59.hex_c4.Thm_GlobalTheory_Mem_Col2_PtExist_hasRes_redA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevFun
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
  {P : HeightOneSpectrum (𝓞 E)} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.Mem.Col2.LevFun
theorem _root_.solution (hov : IsOver v P) (w : AfE F E) (hw : prV (E := E) v w ∈ intV E v) :
    HasRes P (adAt F P w) (rll_rho v P ⟨_, hw⟩) := by
  have hm := Formalism.UG.P.afsplit_IE_int v _ hw
  have h1 := PtExist.hasRes_redA P hm
  rw [redA_int P hm] at h1
  have e : adAt F P (Formalism.UG.P.afsplitIE v (prV (E := E) v w)) = adAt F P w := by
    rw [Formalism.UG.P.afsplit_decomp, map_mul, adAt_eps hov, one_mul]
  rw [e] at h1
  exact h1
end GlobalTheory.Mem.Col2.LevFun
