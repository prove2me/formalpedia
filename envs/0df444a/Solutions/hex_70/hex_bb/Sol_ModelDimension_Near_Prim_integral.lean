-- Prove2me | solution 1 for ModelDimension.Near.Prim.integral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:45:07.135323+00:00
-- url     : https://prove2.me/submissions/8e11b166-d785-4c05-9d2d-4a6ac66472db

import Mathlib
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_e4.hex_f2.Def_Development_WeilBound_CoreStatements_CommonZeroEvaluation_ExistsLeftInv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ModelDimension ModelDimension.Near
open Formalism.L2.Pj Filter Topology
variable {V : Type} [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] {n r : ℕ}
variable {K : Type} [Field K] [Algebra V K] [IsFractionRing V K]
omit [IsDiscreteValuationRing V]
namespace ModelDimension.Near
namespace Prim
theorem _root_.solution {u : Matrix (Fin n) (Fin r) V} (hu : Prim u) (a : Fin r → K) (cv : Fin n → V)
    (h : (u.map (algebraMap V K)).mulVec a = fun j => algebraMap V K (cv j)) (i : Fin r) :
    a i ∈ (algebraMap V K).range := by
  obtain ⟨p, hp⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors V) Finset.univ a
  have hp' : ∀ j, ∃ y, algebraMap V K y = (p : V) • a j := fun j => hp j (Finset.mem_univ j)
  choose a'' ha'' using hp'
  have hp0 : (p : V) ≠ 0 := nonZeroDivisors.ne_zero p.2
  have hpK : algebraMap V K p ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective V K)).mpr hp0
  have hmul : u.mulVec a'' = (p : V) • cv := by
    funext j
    apply IsFractionRing.injective V K
    rw [RingHom.map_mulVec]
    have e1 : (algebraMap V K ∘ a'') = (p : V) • a := funext ha''
    rw [e1, Matrix.mulVec_smul, h]
    simp [Algebra.smul_def]
  obtain ⟨a', ha'⟩ := hu (p : V) a'' cv hp0 hmul
  refine ⟨a' i, ?_⟩
  apply mul_left_cancel₀ hpK
  have e2 : algebraMap V K (a'' i) = algebraMap V K p * algebraMap V K (a' i) := by
    rw [ha', Pi.smul_apply, smul_eq_mul, map_mul]
  rw [← e2, ha'' i, Algebra.smul_def]
end Prim
end ModelDimension.Near
