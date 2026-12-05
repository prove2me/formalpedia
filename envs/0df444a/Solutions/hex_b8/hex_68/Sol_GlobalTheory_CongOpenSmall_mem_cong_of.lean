-- Prove2me | solution 1 for GlobalTheory.CongOpenSmall.mem_cong_of
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:45:01.490711+00:00
-- url     : https://prove2.me/submissions/6d1f1970-83f0-47d9-87fe-a2faa1f806ba

import Mathlib
import Definitions.hex_3a.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolyApproxZeroPadic
import Definitions.hex_d9.hex_47.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousMapPFin
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_29.hex_29.Def_ReciprocityTheory_GeneralLinearIntegers_AlgebraMapIntMemOint
import Definitions.hex_45.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdicCompletionCongruenceSubgroupsOpenCompactSmal
import Theorems.hex_b3.hex_b1.Thm_GlobalTheory_CongOpenSmall_le_one_of_sub_le
import Theorems.hex_78.hex_81.Thm_GlobalTheory_CongOpenSmall_mk_eq_one_apply_iff
import Theorems.hex_50.hex_af.Thm_GlobalTheory_CongOpenSmall_v_one_apply_le
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
open GlobalTheory GlobalTheory.CongOpenSmall
variable {E : Type} [Field E] [NumberField E] {w : HeightOneSpectrum (𝓞 E)} {a : ℕ}
theorem solution (t : w.adicCompletionIntegers E) (g : GL (Fin a) (w.adicCompletion E))
    (hb : ∀ i j, Valued.v ((g : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
        - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E) ∧
      Valued.v ((↑g⁻¹ : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j
        - (1 : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j) ≤ Valued.v (t : w.adicCompletion E)) :
    g ∈ cong w a t := by
  have ht : Valued.v (t : w.adicCompletion E) ≤ 1 := t.2
  have h1 : ∀ i j, (g : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E :=
    fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 E) E w).2
      (le_one_of_sub_le ht (v_one_apply_le i j) (hb i j).1)
  have h2 : ∀ i j, (↑g⁻¹ : Matrix (Fin a) (Fin a) (w.adicCompletion E)) i j ∈ w.adicCompletionIntegers E :=
    fun i j => (HeightOneSpectrum.mem_adicCompletionIntegers (R := 𝓞 E) E w).2
      (le_one_of_sub_le ht (v_one_apply_le i j) (hb i j).2)
  let M : Matrix (Fin a) (Fin a) (w.adicCompletionIntegers E) := Matrix.of fun i j => ⟨_, h1 i j⟩
  let M' : Matrix (Fin a) (Fin a) (w.adicCompletionIntegers E) := Matrix.of fun i j => ⟨_, h2 i j⟩
  have hM : M.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) = g := by ext i j; rfl
  have hM' : M'.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) = ↑g⁻¹ := by ext i j; rfl
  have inj : Function.Injective fun N : Matrix (Fin a) (Fin a) (w.adicCompletionIntegers E) =>
      N.map (algebraMap (w.adicCompletionIntegers E) (w.adicCompletion E)) :=
    Matrix.map_injective fun x y hxy => Subtype.ext hxy
  have hMM : M * M' = 1 := inj (by
    simp only [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
    exact g.mul_inv)
  have hM'M : M' * M = 1 := inj (by
    simp only [Matrix.map_mul, hM, hM', Matrix.map_one _ (map_zero _) (map_one _)]
    exact g.inv_mul)
  refine Subgroup.mem_map.2 ⟨⟨M, M', hMM, hM'M⟩, ?_, Units.ext hM⟩
  rw [MonoidHom.mem_ker]
  refine Units.ext (Matrix.ext fun i j => ?_)
  change Ideal.Quotient.mk _ (M i j) = (1 : Matrix (Fin a) (Fin a) _) i j
  exact (mk_eq_one_apply_iff t _ i j).2 (hb i j).1
