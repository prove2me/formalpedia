-- Prove2me | solution 1 for PIW.MassDataColumns.kloc_gLam
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:29:15.482196+00:00
-- url     : https://prove2.me/submissions/b09ebc49-7ffa-4be0-8d24-e345322bfca8

import Definitions.hex_20.hex_73.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffCong
import Definitions.hex_fa.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_MemK2HpIffBeta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PIW PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes NumberField IsDedekindDomain
open scoped TensorProduct Matrix
variable {D : D7}
namespace PIW.MassDataColumns
theorem _root_.solution (X : HidaSetting D) (p : TypX X)
    (M : GL (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E))
    (hM : M ∈ Kloc (E := X.B.I.E) p.1 (X.B.I.L : Set (Fin X.B.I.n → X.B.I.E)))
    (v : Fin X.B.I.n → Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E) (hv : v ∈ gLam X p) :
    (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ v ∈ gLam X p := by
  refine Submodule.smul_induction_on (p := fun v =>
    (M : Matrix (Fin X.B.I.n) (Fin X.B.I.n) (Fv X.B.I.F p.1 ⊗[X.B.I.F] X.B.I.E)) *ᵥ v ∈ gLam X p) hv ?_ ?_
  · intro r hr l hl
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem_smul hr ((hM l).1 hl)
  · intro a b ha hb
    rw [Matrix.mulVec_add]
    exact add_mem ha hb
end PIW.MassDataColumns
