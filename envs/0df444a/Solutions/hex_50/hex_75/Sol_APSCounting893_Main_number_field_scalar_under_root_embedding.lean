-- Prove2me | solution 1 for APSCounting893.Main.number_field_scalar_under_root_embedding
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T16:18:56.97618+00:00
-- url     : https://prove2.me/submissions/c941ba1e-2bb8-4be5-b3b3-7b3d19497cf2

import Definitions.hex_53.hex_1e.Def_APSCounting893_Main_CircuitInputs
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

section Component_0
set_option autoImplicit false
set_option maxHeartbeats 100000
set_option backward.isDefEq.respectTransparency.types false
namespace APSCounting893.Main
lemma number_field_scalar_under_root_embedding_proof
    (f : Polynomial ℚ) (hf : Irreducible f)
    (β : ℂ) (hβ : f.eval₂ (algebraMap ℚ ℂ) β=0) :
    ∃ φ : (CoefficientPresentation.number f hf).Field →+* ℂ,
      Function.Injective φ ∧
      φ (CoefficientPresentation.number f hf).generator=β ∧
      ∀ cs : List ℚ,
        φ ((CoefficientPresentation.number f hf).scalar cs)=
          ∑ i ∈ Finset.range cs.length,(cs[i]! : ℂ)*β^i := by
  let P := CoefficientPresentation.number f hf
  let φ : P.Field →+* ℂ := AdjoinRoot.lift (algebraMap ℚ ℂ) β hβ
  have hGenerator : φ P.generator=β := AdjoinRoot.lift_root hβ
  refine ⟨φ,φ.injective,hGenerator,?_⟩
  intro cs
  change φ (∑ i ∈ Finset.range cs.length,
      ((cs[i]!.num : P.Field)/(cs[i]!.den : P.Field))*P.generator^i)=_
  simp only [map_sum,map_mul,map_div₀,map_intCast,map_natCast,map_pow,hGenerator]
  apply Finset.sum_congr rfl
  intro i hi
  congr 1
  exact_mod_cast Rat.num_div_den cs[i]!
end APSCounting893.Main
end Component_0

open APSCounting893.Main
theorem solution
    (f : Polynomial ℚ) (hf : Irreducible f)
    (β : ℂ) (hβ : f.eval₂ (algebraMap ℚ ℂ) β=0) :
    ∃ φ : (CoefficientPresentation.number f hf).Field →+* ℂ,
      Function.Injective φ ∧
      φ (CoefficientPresentation.number f hf).generator=β ∧
      ∀ cs : List ℚ,
        φ ((CoefficientPresentation.number f hf).scalar cs)=
          ∑ i ∈ Finset.range cs.length,(cs[i]! : ℂ)*β^i := by
  exact APSCounting893.Main.number_field_scalar_under_root_embedding_proof f hf β hβ
