-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ClassTie.eq_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:54:17.848921+00:00
-- url     : https://prove2.me/submissions/bba535d1-4148-4332-b85a-b6365d2516f2

import Definitions.hex_c0.hex_84.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_Statement
import Definitions.hex_cf.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PClsTieSep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.UG IsDedekindDomain
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E]
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
namespace ClassTie
theorem _root_.solution {hc : CMData F E} {S : HSpace E} {Lb : Submodule (𝓞 E) (Fin S.rank → E)}
    {U : Subgroup (GL (Fin S.rank) (E ⊗[F] Formalism.L2.Herm.Af F))} {cls : Type} {stab : cls → Type}
    [∀ c, Group (stab c)] {lat : cls → Submodule (𝓞 E) S.V}
    (X : Formalism.L2.Herm.ClassTie hc S Lb U stab lat) {c c' : cls} (a k : Formalism.L2.Herm.UAf hc S)
    (ha : a ∈ Formalism.L2.Herm.UFin hc S) (hk : (k : GL (Fin S.rank) (E ⊗[F] Formalism.L2.Herm.Af F)) ∈ U)
    (h : X.y c' = a * X.y c * k) : c = c' := by
  apply X.y_bij.1
  show DoubleCoset.mk _ _ (X.y c) = DoubleCoset.mk _ _ (X.y c')
  exact (DoubleCoset.eq _ _ _ _).2 ⟨a, ha, k, Subgroup.mem_subgroupOf.2 hk, h⟩
end ClassTie
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
