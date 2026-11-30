-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.MLA.flat_compHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T21:31:47.583325+00:00
-- url     : https://prove2.me/submissions/7959f438-1b19-4fb1-a5e0-1aa000ed2c12

import Definitions.hex_eb.hex_97.Def_Formalism_SharpRestriction_LevelLetterCocycles_ModelKStep
import Definitions.hex_c1.hex_d8.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfLoc
import Definitions.hex_99.hex_34.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfPt
import Definitions.hex_08.hex_f1.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_ModelLPfA
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.MLA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct
namespace Formalism.MainNotions.N.Ln34.MLA
theorem _root_.solution {O LL X : Type*} [CommRing O] [IsDomain O] [IsDedekindDomain O] [Field LL]
    [Algebra O LL] (hinj : Function.Injective (algebraMap O LL)) [AddCommGroup X] [Module LL X] :
    letI : Module O X := Module.compHom X (algebraMap O LL)
    Module.Flat O X := by
  letI : Module O X := Module.compHom X (algebraMap O LL)
  rw [IsDedekindDomain.flat_iff_torsion_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_torsion_iff] at hx
  obtain ⟨⟨r, hr⟩, hrx⟩ := hx
  have hr0 : r ≠ 0 := nonZeroDivisors.ne_zero hr
  have h1 : algebraMap O LL r • x = 0 := hrx
  rw [smul_eq_zero] at h1
  rw [Submodule.mem_bot]
  rcases h1 with h1 | h1
  · exact absurd ((map_eq_zero_iff _ hinj).mp h1) hr0
  · exact h1
end Formalism.MainNotions.N.Ln34.MLA
