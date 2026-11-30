-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.UniversalFiltration.phi_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:40:57.480414+00:00
-- url     : https://prove2.me/submissions/a2d1bf61-dbd6-4d3a-9d7f-98cff386167e

import Definitions.hex_8e.hex_7e.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LatticeFinrank
import Definitions.hex_7f.hex_a6.Def_Formalism_SharpRestriction_LevelLetterCocycles_DdRFull
import Definitions.hex_c0.hex_2f.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_UniversalFiltrationHolds
import Theorems.hex_94.hex_72.Thm_Formalism_MainNotions_N_Ln34_DvdPf_dvdCondition
import Theorems.hex_91.hex_af.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_Q_eq_q
import Theorems.hex_a0.hex_91.Thm_Formalism_MainNotions_N_Ln34_ModelFPf_levE_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option synthInstance.maxHeartbeats 400000
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.UniversalFiltration
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.N.Ln34 Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules PowerSeries
open scoped TensorProduct
namespace Formalism.MainNotions.N.Ln34.UniversalFiltration
theorem _root_.solution (D : D7) (HW : HWOf D.loc) {l : ℕ} [Fact l.Prime] (hl : l ≠ 2) (K LL : FinExt l) (hG : Good K 1 LL)
    (π' : LetA ↥(OL LL) (finrank ℚ_[l] ↥(K0 K))) (E : ZMod (finrank ℚ_[l] ↥(K0 K)) → Polynomial ↥(OL LL))
    (hp9 : Formalism.MainNotions.DeltaInvariantLattices.wachRingRelations ((HW l).W K 1 LL hG) (eK K) (sK l K) π' E) (c : ZMod (finrank ℚ_[l] ↥(K0 K))) (ζ : ↥LL.1)
    (hζ : ζ ^ ((D.loc l).PD K).p = 1 ∧ ζ ≠ 1) : PowerSeries.constantCoeff (((HW l).W K 1 LL hG).lev c ζ (((HW l).W K 1 LL hG).φA π')) = 0 := by
  have hs : ((HW l).W K 1 LL hG).s = 1 := (HW l).W_s K 1 LL hG
  obtain ⟨-, -, -, -, ⟨w2, hw2⟩, ⟨w3, hw3⟩, -, -⟩ := hp9
  have hQ : ((HW l).W K 1 LL hG).Q = (w2 : LetA _ _) * Formalism.MainNotions.DeltaInvariantLattices.Eat E π' := by rw [ModelFPf.Q_eq_q ((HW l).W K 1 LL hG) hs]; exact hw2
  have hE0 := ModelFPf.levE_zero ((HW l).W K 1 LL hG) (Formalism.MainNotions.DeltaInvariantLattices.Eat E π') c hs (Units.inv_mul w2) hQ ζ hζ.1 hζ.2
  have hs1 : 1 ≤ sK l K := by
    have hl2 : 2 ≤ l := (Fact.out : l.Prime).two_le
    have hd := Formalism.MainNotions.N.Ln34.DvdPf.dvdCondition l hl K LL hG
    have he : 0 < eK K := Nat.pos_of_ne_zero fun h0 => by
      rw [h0, zero_dvd_iff] at hd
      omega
    exact Nat.div_pos (Nat.le_of_dvd (by omega) hd) he
  rw [hw3, map_mul, map_mul, map_pow, map_mul, map_mul, map_pow, hE0, zero_pow (by omega), mul_zero]
end Formalism.MainNotions.N.Ln34.UniversalFiltration
