-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Uni.intUp_of_scaled
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:16:53.146363+00:00
-- url     : https://prove2.me/submissions/6ef0ecf1-b005-476d-bdd5-71803c6d737b

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
import Theorems.hex_56.hex_d6.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_dg_entry
import Theorems.hex_82.hex_8e.Thm_Formalism_L2_SG_Pf_ProdEP2Uni_pow_inv_pow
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
open scoped Classical
open NumberField ValuativeRel Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.Pf.StabShape Formalism.L2.SG.Pf.ProdE
  Formalism.L2.SG.Pf.ProdEP2Core Formalism.L2.SG.Pf.IndexCocycleOrbits Formalism.L2.SG.Pf.ProdEP2Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ProdEP2Uni
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word) {p : PlF D}
variable {a : (D.s.atP p).Fp}
namespace Formalism.L2.SG.Pf.ProdEP2Uni
theorem _root_.solution (ha : a ≠ 0) {ρ : MP p}
    (h : TieN.IntUp (M p) (dg (algebraMap _ _ a⁻¹) * ρ * dg (algebraMap _ _ a))) (hR : ∀ i j, ρ i j ∈ (M p).R) :
    TieN.IntUp (M p) ρ := by
  have hu : ∀ i j, ρ i j = (algebraMap _ (D.s.atP p).Ep a) ^ (i : ℕ) *
      (dg (algebraMap _ _ a⁻¹) * ρ * dg (algebraMap _ _ a) : MP p) i j * (algebraMap _ (D.s.atP p).Ep a⁻¹) ^ (j : ℕ) := by
    intro i j
    rw [dg_entry]
    calc ρ i j = ((algebraMap _ (D.s.atP p).Ep a⁻¹) ^ (i : ℕ) * (algebraMap _ (D.s.atP p).Ep a) ^ (i : ℕ)) * ρ i j *
          ((algebraMap _ (D.s.atP p).Ep a⁻¹) ^ (j : ℕ) * (algebraMap _ (D.s.atP p).Ep a) ^ (j : ℕ)) := by
          rw [pow_inv_pow ha, pow_inv_pow ha, one_mul, mul_one]
      _ = _ := by ring
  refine ⟨fun i => ?_, fun i j hij => ?_, hR⟩
  · rw [hu i i, h.1 i, mul_one, mul_comm, pow_inv_pow ha]
  · rw [hu i j, h.2.1 i j hij, mul_zero, zero_mul]
end Formalism.L2.SG.Pf.ProdEP2Uni
