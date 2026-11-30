-- Prove2me | solution 1 for CrystallineSemistableComparison.Inj.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T20:37:44.849139+00:00
-- url     : https://prove2.me/submissions/5f7b32f1-223d-4d55-847c-069820eea4d6

import Mathlib
import Definitions.hex_d5.hex_38.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AbsProps
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
import Definitions.hex_97.hex_0e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ExistsWeightBasisFiltration
import Definitions.hex_2a.hex_77.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_FilRZero
import Definitions.hex_25.hex_52.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_MemOfMulIsU
import Theorems.hex_ea.hex_06.Thm_CrystallineSemistableComparison_Inj_toV_exists
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {R : Per l K}
variable {G : Model l K → Prop}
namespace CrystallineSemistableComparison.Inj
theorem _root_.solution (P : Pre G R) (M : Model l K) (hM : G M) {i j : ℕ} {a : ℕ} (b : Module.Basis (Fin a) ℚ_[l] (M.V i))
    (z : Fin a → R.B) (g : M.V (i + j)) (y : M.T j) (f : Module.Dual ℚ_[l] (M.V i))
    (hf : ∀ x : M.T i, ∃ w, M.CupT x y w ∧ M.toV (i + j) w = f (M.toV i x) • g)
    {m m' : ℕ} (β : Module.Basis (Fin m) K (HdR M.q i)) (β' : Module.Basis (Fin m') K (HdR M.q j))
    (φ : Module.Dual K (HdR M.q (i + j))) :
    (∑ k, z k * R.q (f (b k))) * P.c M (i + j) g φ =
      ∑ s, ∑ s', (∑ k, z k * P.c M i (b k) (β.coord s)) * P.c M j (M.toV j y) (β'.coord s') *
        R.o (φ (P.cupR M i j (β s) (β' s'))) := by
  have hk : ∀ k, z k * R.q (f (b k)) * P.c M (i + j) g φ = ∑ s, ∑ s', z k * P.c M i (b k) (β.coord s) *
      P.c M j (M.toV j y) (β'.coord s') * R.o (φ (P.cupR M i j (β s) (β' s'))) := by
    intro k
    obtain ⟨ζ, hζ, x, hx⟩ := toV_exists M i (b k)
    obtain ⟨w, hw, hw'⟩ := hf x
    have e := P.cup M hM x y w hw β β' φ
    rw [hw', ← hx] at e
    simp only [P.lin, map_smul, smul_eq_mul, map_mul] at e
    have hq : R.q (ζ : ℚ_[l]) ≠ 0 := (map_ne_zero R.q).mpr (fun h => hζ (Subtype.ext h))
    have hk0 : R.q (f (b k)) * P.c M (i + j) g φ = ∑ s, ∑ s', P.c M i (b k) (β.coord s) *
        P.c M j (M.toV j y) (β'.coord s') * R.o (φ (P.cupR M i j (β s) (β' s'))) := by
      apply mul_left_cancel₀ hq
      rw [← mul_assoc, e, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s' _ => ?_
      ring
    rw [mul_assoc, hk0, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    ring
  rw [Finset.sum_mul]
  simp_rw [hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_mul, Finset.sum_mul]
end CrystallineSemistableComparison.Inj
