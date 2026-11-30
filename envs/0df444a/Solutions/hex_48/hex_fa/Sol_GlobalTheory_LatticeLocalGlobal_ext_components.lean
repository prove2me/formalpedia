-- Prove2me | solution 1 for GlobalTheory.LatticeLocalGlobal.ext_components
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:57:20.767214+00:00
-- url     : https://prove2.me/submissions/6d717863-9c76-4a43-9a64-01a80ecf3bc2

import Mathlib
import Definitions.hex_65.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_AdelicUnitaryGroups
import Definitions.hex_fa.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ImportsBis
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemAdelicLatticeIffLocalSelfDualCompletion
import Theorems.hex_93.hex_09.Thm_GlobalTheory_LatticeLocalGlobal_repr_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.BasicNotions
open scoped TensorProduct
open GlobalTheory GlobalTheory.LatticeLocalGlobal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]
namespace GlobalTheory.LatticeLocalGlobal
theorem _root_.solution (z z' : Af F ⊗[F] E)
    (h : ∀ v : HeightOneSpectrum (𝓞 F),
      Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) (AlgHom.id F E) z =
        Algebra.TensorProduct.map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) (AlgHom.id F E) z') : z = z' := by
  let b := Module.Basis.ofVectorSpace F E
  apply (Algebra.TensorProduct.basis (Af F) b).repr.injective
  refine Finsupp.ext fun k => FiniteAdeleRing.ext _ fun v => ?_
  have h1 := repr_map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) b z k
  have h2 := repr_map (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.evalV F v) b z' k
  rw [h v, h2] at h1
  exact h1.symm
end GlobalTheory.LatticeLocalGlobal
