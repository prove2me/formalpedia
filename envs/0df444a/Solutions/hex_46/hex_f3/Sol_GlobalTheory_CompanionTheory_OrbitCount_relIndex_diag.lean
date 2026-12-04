-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OrbitCount.relIndex_diag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:40:09.120463+00:00
-- url     : https://prove2.me/submissions/a0313bfc-33ef-467e-beda-6c3bf43639ca

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_be.hex_39.Thm_GlobalTheory_CompanionTheory_OrbitCount_dg_injective
import Theorems.hex_21.hex_6c.Thm_GlobalTheory_CompanionTheory_OrbitCount_inf_diag
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount
variable {H : Type} [Group H]
namespace GlobalTheory.CompanionTheory.OrbitCount
theorem _root_.solution {Z L : Subgroup H} {Δ M : Subgroup (H × H)}
    (hΔ : ∀ g, g ∈ Δ ↔ g.1 = g.2 ∧ g.1 ∈ Z) (hM : ∀ g, g ∈ M ↔ g.1 ∈ L ∧ g.2 ∈ L)
    (C : Subgroup H) (y : H × H) :
    (Δ ⊓ M.map (MulAut.conj y).toMonoidHom).relIndex (C.map dg) = wt Z L C y := by
  rw [inf_diag hΔ hM, Subgroup.relIndex_map_map_of_injective _ _ dg_injective, wt]
end GlobalTheory.CompanionTheory.OrbitCount
