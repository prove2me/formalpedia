-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NormalFormRelations.mulBy_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:06:10.63635+00:00
-- url     : https://prove2.me/submissions/8e45c653-3457-4569-b427-a1f0839ef650

import Definitions.hex_ac.hex_9f.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_StarLoweringConstant
import Definitions.hex_c0.hex_17.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_TieRad
import Definitions.hex_70.hex_fc.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFModel
import Theorems.hex_6a.hex_17.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_MulBy_mul
import Theorems.hex_40.hex_0c.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mulBy_prod
import Theorems.hex_e9.hex_ac.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_mulBy_fn
import Theorems.hex_88.hex_ee.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_MulBy_congr
import Theorems.hex_65.hex_8a.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_mul
import Theorems.hex_33.hex_81.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_mul
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
noncomputable section
variable {P : M.Par} {L : LevelData (MA.A P (MA.DQ P)) P.r}
namespace Formalism.FourierDecayAlt.P.NormalFormRelations
theorem _root_.solution (hM : MA.IsModelLevel P (MA.DQ P) L) : MulBy L.D (fun q => (∏ l, q.1.1 l) * q.1.2) ∧
    MulBy L.G fun q => ((MA.Gq P q : ℝ) : ℂ) := by
  obtain ⟨-, -, hc, -, hcb, -, hz, -, -, -, hg, -⟩ := hM
  have h1 : ∀ l, MulBy (L.c l) fun q => q.1.1 l := fun l => by
    rw [hc]
    refine (mulBy_fn (P := P) (MA.coordQ (M.vc l)) (MA.coordQ (M.vcb l))).congr fun q => ?_
    simp [MA.evQ, MA.coordQ, MA.coordE, MA.zE, M.vc]
  have h2 : ∀ l, MulBy (L.cb l) fun q => star (q.1.1 l) := fun l => by
    rw [hcb]
    refine (mulBy_fn (P := P) (MA.coordQ (M.vcb l)) (MA.coordQ (M.vc l))).congr fun q => ?_
    simp [MA.evQ, MA.coordQ, MA.coordE, MA.zE, M.vcb]
  have h3 : MulBy L.ζ fun q => q.1.2 := by
    rw [hz]
    refine (mulBy_fn (P := P) (MA.coordQ M.vz) (MA.coordQ M.vzb)).congr fun q => ?_
    simp [MA.evQ, MA.coordQ, MA.coordE, MA.zE, M.vz]
  have h4 : MulBy L.GG fun q => ((Complex.normSq q.1.2 - P.TT : ℝ) : ℂ) := by
    rw [hg]
    refine (mulBy_fn (P := P) ((MA.DQ P).gg P.TT) ((MA.DQ P).gg P.TT)).congr fun q => ?_
    show _ = MA.coordE M.vz q.1 * MA.coordE M.vzb q.1 - (P.TT : ℂ)
    simp [MA.coordE, MA.zE, M.vz, M.vzb, Complex.mul_conj]
  have hDr : MulBy L.Dr fun q => ∏ l, q.1.1 l := by
    have := mulBy_prod L.c _ h1 (List.finRange P.r)
    rw [LevelData.Dr, List.ofFn_eq_map]
    simpa only [Fin.prod_univ_def] using this
  have hDrb : MulBy L.Drb fun q => ∏ l, star (q.1.1 l) := by
    have := mulBy_prod L.cb _ h2 (List.finRange P.r)
    rw [LevelData.Drb, List.ofFn_eq_map]
    simpa only [Fin.prod_univ_def] using this
  refine ⟨hDr.mul h3, ?_⟩
  refine ((hDr.mul hDrb).mul h4).congr fun q => ?_
  rw [MA.Gq, ← Finset.prod_mul_distrib, Complex.ofReal_mul, Complex.ofReal_prod]
  simp [Complex.mul_conj]
end Formalism.FourierDecayAlt.P.NormalFormRelations
