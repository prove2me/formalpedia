-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.TraceIntegrality.ColLevel.eq_of_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T10:54:20.543922+00:00
-- url     : https://prove2.me/submissions/b87863c7-0a9d-4b73-8ccc-23c77a83c8d2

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
namespace Formalism.L2.GlobalTheoryTheory.TraceIntegrality
namespace ColLevel
theorem _root_.solution {R : Ranks} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [StarRing E] [Algebra F E] {sp : Spaces R F E} {gp : Fin 2 → ℕ}
    {ι : Type} [Fintype ι] {hc : ι → HCParam R} {C : ColumnChain R ι hc} {A : ColumnsAtT R C}
    {clsLat : ∀ i, C.cls i → Submodule (𝓞 E) (sp.X i).V} (L : ColLevel R F E sp gp C A clsLat)
    {c c' : C.cls 0} (a k : UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F))
    (ha : a ∈ (ratPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)).subgroupOf
      (UPts sp.cm.sig sp.gram0 (FiniteAdeleRing (𝓞 F) F)))
    (hk : (k : GL (Fin R.k) (E ⊗[F] FiniteAdeleRing (𝓞 F) F)) ∈ L.U)
    (h : L.y c' = a * L.y c * k) : c = c' := by
  apply L.y_bij.1
  show DoubleCoset.mk _ _ (L.y c) = DoubleCoset.mk _ _ (L.y c')
  exact (DoubleCoset.eq _ _ _ _).2 ⟨a, ha, k, Subgroup.mem_subgroupOf.2 hk, h⟩
end ColLevel
end Formalism.L2.GlobalTheoryTheory.TraceIntegrality
