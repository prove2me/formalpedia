-- Prove2me | solution 1 for GlobalTheory.LatVecPair.exists_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T02:13:12.67334+00:00
-- url     : https://prove2.me/submissions/edb2ab82-4309-4b7e-a384-8eb332107a0c

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatVecPair
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.LatVecPair
theorem _root_.solution {k : ℕ} (L : Submodule (𝓞 E) (Fin k → E)) (hL : Submodule.IsLattice E L)
    (l : L →ₗ[𝓞 E] E) : ∃ f : (Fin k → E) →ₗ[E] E, ∀ z : L, f z = l z := by
  obtain ⟨b, hbL, hbspan, hbli⟩ := exists_linearIndependent E (L : Set (Fin k → E))
  have hsp : ⊤ ≤ Submodule.span E (Set.range ((↑) : b → Fin k → E)) := by
    rw [Subtype.range_coe, hbspan, hL.span_eq_top]
  set B := Module.Basis.mk hbli hsp with hB
  have hBi : ∀ i, B i = (i : Fin k → E) := fun i => Module.Basis.mk_apply _ _ _
  have : Finite b := Module.Finite.finite_basis B
  let : Fintype b := Fintype.ofFinite _
  refine ⟨B.constr E (fun i => l ⟨i.1, hbL i.2⟩), fun z => ?_⟩
  obtain ⟨⟨d, hd⟩, hdint⟩ :=
    IsLocalization.exist_integer_multiples (𝓞 E)⁰ Finset.univ (fun i => B.repr z i)
  have hall : ∀ i, ∃ a : 𝓞 E, algebraMap (𝓞 E) E a = d • B.repr z i := fun i =>
    RingHom.mem_rangeS.mp (hdint i (Finset.mem_univ i))
  choose a ha using hall
  have hdz : (d • z : L) = ∑ i, a i • (⟨i.1, hbL i.2⟩ : L) := by
    apply Subtype.ext
    rw [Submodule.coe_smul, ← B.sum_repr z, Finset.smul_sum, Submodule.coe_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Submodule.coe_smul, ← algebraMap_smul E (a i), ha, smul_assoc, hBi]
  have key : d • (B.constr E (fun i => l ⟨i.1, hbL i.2⟩) z) = d • l z := by
    rw [← l.map_smul, hdz, map_sum, Module.Basis.constr_apply_fintype, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [l.map_smul, Module.Basis.equivFun_apply, ← algebraMap_smul E (a i), ha, smul_assoc]
  have hd0 : d ≠ 0 := nonZeroDivisors.ne_zero hd
  exact smul_right_injective E hd0 key
end GlobalTheory.LatVecPair
