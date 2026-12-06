-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ProdEP2Uni.pow_scale
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:12:03.426517+00:00
-- url     : https://prove2.me/submissions/8c3b5fc1-c68e-4a8e-ae0b-8342d7d3522a

import Mathlib
import Definitions.hex_0f.hex_8a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IdxRatioConjOfUnimod
import Definitions.hex_6d.hex_be.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CommonDenom
import Definitions.hex_c4.hex_ed.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsCompactIntLowSet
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
namespace Formalism.L2.SG.Pf.ProdEP2Uni
theorem _root_.solution {a : (D.s.atP p).Fp} (ha : a ≠ 0) {i j : ℕ} (hij : j ≤ i) :
    (algebraMap _ (D.s.atP p).Ep a) ^ i * (algebraMap _ (D.s.atP p).Ep a⁻¹) ^ j =
      (algebraMap _ (D.s.atP p).Ep a) ^ (i - j) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Nat.add_sub_cancel_left, pow_add, mul_comm ((algebraMap _ (D.s.atP p).Ep a) ^ j), mul_assoc,
    mul_comm ((algebraMap _ (D.s.atP p).Ep a) ^ j), pow_inv_pow ha, mul_one]
end Formalism.L2.SG.Pf.ProdEP2Uni
