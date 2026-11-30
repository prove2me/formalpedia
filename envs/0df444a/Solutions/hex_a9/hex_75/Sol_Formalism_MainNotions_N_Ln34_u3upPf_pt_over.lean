-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.u3upPf_pt_over
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:00:41.493641+00:00
-- url     : https://prove2.me/submissions/07834259-a15e-4254-bf72-4176f90da351

import Definitions.hex_83.hex_c8.Def_Formalism_SharpRestriction_LevelLetterCocycles_UpPositionHypothesis
import Definitions.hex_4e.hex_75.Def_Formalism_SharpRestriction_LevelLetterCocycles_DeltaInvariantUniformizer
import Definitions.hex_b8.hex_3a.Def_Formalism_SharpRestriction_LevelLetterCocycles_MapCompZero
import Definitions.hex_2d.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_NinLamPf
import Definitions.hex_4e.hex_e0.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GamPiPf
import Definitions.hex_37.hex_e2.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FrobPiNPf
import Definitions.hex_ea.hex_7c.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_U3upPfFilCAnti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules TensorProduct
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (D : D7) (HW : HWOf D.loc) {l : ℕ} [Fact l.Prime] {K LL : FinExt l}
    (hG : Good K 1 LL) (c : ZMod (finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1) (τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1)
    (hpt : Formalism.MainNotions.DeltaInvariantLattices.ptK D.loc HW hG c ζ τ) : Formalism.MainNotions.DeltaInvariantLattices.OverLetter ((HW l).W K 1 LL hG) τ c := by
  obtain ⟨τs, ⟨hemb, -⟩, hres⟩ := hpt
  apply AlgHom.ext
  intro z
  have hzK : (z : Om l) ∈ Ks K 1 := (le_sup_left : K0 K ≤ Ks K 1) z.2
  rw [AlgHom.comp_apply, hres (IsScalarTower.toAlgHom ℚ_[l] ↥(K0 K) ↥K.1 z) ⟨z, hzK⟩ rfl]
  exact hemb z ⟨z, hzK⟩ rfl
end Formalism.MainNotions.N.Ln34
