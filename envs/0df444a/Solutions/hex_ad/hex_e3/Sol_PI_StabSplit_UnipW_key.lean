-- Prove2me | solution 1 for PI.StabSplit.UnipW.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T03:35:41.141603+00:00
-- url     : https://prove2.me/submissions/2220cf06-6ef4-4dc7-b3b5-4da9da0eb701

import Definitions.hex_d3.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_SubFlag
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_d4.hex_84.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerFlagSplitting_NilpotentOrthogonalComplement
import Theorems.hex_6e.hex_e2.Thm_PI_StabSplit_UnipW_herm_perp_inX
import Theorems.hex_dd.hex_7c.Thm_PI_StabSplit_UnipW_herm_inX_perp
import Theorems.hex_6f.hex_75.Thm_PI_StabSplit_UnipW_herm_add_left
import Theorems.hex_70.hex_3a.Thm_PI_StabSplit_UnipW_herm_add_right
import Theorems.hex_9b.hex_ee.Thm_PI_StabSplit_UnipW_herm_inv
import Theorems.hex_e2.hex_42.Thm_PI_StabSplit_UnipW_definite

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C2 Formalism.QuantumDeterminants.GBasic
noncomputable section
open PI PI.StabSplit PI.StabSplit.UnipW
namespace PI.StabSplit.UnipW
theorem _root_.solution {k r : ℕ} {z : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hT : 0 < Tz k r z)
    {g : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ} (hgU : gᴴ * Hpk k r * g = Hpk k r)
    (hperp : ∀ v, perpX k r v → perpX k r (g *ᵥ v)) (hgz : inX k r (g *ᵥ z - z)) :
    ∀ q : ℕ, ∀ v, perpX k r v → (g - 1) ^ q *ᵥ v = 0 → inX k r (g *ᵥ v - v) := by
  intro q
  induction q with
  | zero =>
    intro v _ hv0
    rw [pow_zero, Matrix.one_mulVec] at hv0
    subst hv0
    intro i _
    simp
  | succ q ih =>
    intro v hv hq
    have hv' : perpX k r (g *ᵥ v - v) := fun i hi => by
      simp only [Pi.sub_apply]
      rw [hperp v hv i hi, hv i hi, sub_zero]
    have hgv : (g - 1) *ᵥ v = g *ᵥ v - v := by rw [Matrix.sub_mulVec, Matrix.one_mulVec]
    have hq' : (g - 1) ^ q *ᵥ (g *ᵥ v - v) = 0 := by
      rw [← hgv, Matrix.mulVec_mulVec, ← pow_succ]
      exact hq
    have hx := ih (g *ᵥ v - v) hv' hq'
    set v' := g *ᵥ v - v with hv'def
    set x := g *ᵥ v' - v' with hxdef
    have hgv' : g *ᵥ v' = v' + x := by rw [hxdef]; abel
    have hgv2 : g *ᵥ v = v + v' := by rw [hv'def]; abel
    have e1 := herm_inv hgU v' v
    rw [hgv', hgv2, herm_add_left, herm_add_right, herm_add_right, herm_inX_perp hv hx,
      herm_inX_perp hv' hx] at e1
    have h1 : herm (Hpk k r) v' v' = 0 := by linear_combination e1
    have e2 := herm_inv hgU v z
    have hgz' : g *ᵥ z = z + (g *ᵥ z - z) := by abel
    rw [hgv2, hgz', herm_add_left, herm_add_right, herm_add_right, herm_perp_inX hv hgz,
      herm_perp_inX hv' hgz] at e2
    have h2 : herm (Hpk k r) v' z = 0 := by linear_combination e2
    exact definite hv' hz hT h1 h2
end PI.StabSplit.UnipW
