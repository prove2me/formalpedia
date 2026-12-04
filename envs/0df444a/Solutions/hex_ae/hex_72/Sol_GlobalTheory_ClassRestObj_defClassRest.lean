-- Prove2me | solution 1 for GlobalTheory.ClassRestObj.defClassRest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:13:32.326379+00:00
-- url     : https://prove2.me/submissions/fb288a6b-5810-4b8e-afbf-1b8c1c6481f9

import Mathlib
import Definitions.hex_1b.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_GL5_PClassDecomp
import Definitions.hex_aa.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DoubleCosetsMassLevel
import Definitions.hex_2d.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DefClassDecompIff
import Definitions.hex_1b.hex_93.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LatticeStabilizerDoubleCosetsClassRestMass
import Theorems.hex_21.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_GenusMassVolumes_StabFin_KSub_eq
import Theorems.hex_e7.hex_6f.Thm_GlobalTheory_DecompCompare_KSub_eq
import Theorems.hex_23.hex_db.Thm_GlobalTheory_DecompCompare_exists_data
import Theorems.hex_54.hex_c2.Thm_GlobalTheory_DefiniteDecompObj_doubleCosets_mass
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.StandardLattice Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.GlobalTheoryTheory.GenusMassVolumes
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.ClassRestObj
namespace GlobalTheory.ClassRestObj
theorem _root_.solution : ∀ D : D7, DefClassRest D := by
  intro D W hW hsig
  obtain ⟨⟨θ, hθ⟩, A, hA⟩ := GlobalTheory.DecompCompare.exists_data D W hW hsig
  have hK : KSub D W W.rank 0 θ A = StabFin.SFin D.sp.cm.sig W.gram (L0c D W) :=
    SetLike.coe_injective (StabFin.KSub_eq D W hW hsig θ hθ A hA)
  obtain ⟨-, n, g, hcov, hdisj, -, hsum⟩ := GlobalTheory.DefiniteDecompObj.doubleCosets_mass D W hW hsig θ hθ A hA
  rw [hK] at hcov hdisj hsum
  exact ⟨n, g, hcov, hdisj, hsum⟩
end GlobalTheory.ClassRestObj
