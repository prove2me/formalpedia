-- Prove2me | solution 1 for Formalism.L2.G.RelativeIndexFlags.Core.rowAct_weyl_mem_descentLattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:06:09.069424+00:00
-- url     : https://prove2.me/submissions/577dddbc-4c9a-4e41-9c29-11eb6d880c5c

import Definitions.hex_1b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylLatticeDescent
import Definitions.hex_c2.hex_72.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_WeylEqSpanInt
import Definitions.hex_d1.hex_ba.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_EvenBlockRowActionEval
import Definitions.hex_51.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_RowActWeylMemDescentLattice
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_cf.hex_5c.Thm_Formalism_L2_G_Cmp_dw_eq
import Theorems.hex_e3.hex_43.Thm_Formalism_L2_G_RelativeIndexFlags_Core_rowAct_cancel


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.BasicNotions Formalism.L2.Forms
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.RelativeIndexFlags Formalism.L2.G.RelativeIndexFlags.Core
open Formalism.L2.G.Cmp Formalism.L2.G.RelativeIndexFlags
namespace Formalism.L2.G.RelativeIndexFlags.Core
theorem _root_.solution {O K : Type} [CommRing O] [Field K] [Algebra O K] (hinj : Function.Injective (algebraMap O K)) (m : ℕ)
    (lam : Fin (m + 1) → ℤ) (hlam : Antitone lam) (g : Matrix (Fin (m + 1)) (Fin (m + 1)) K) (hg : IsUnit g.det)
    (f : MvPolynomial (Fin (m + 1) × Fin (m + 1)) O) (hf : f ∈ weyl O (m + 1) (m + 1) le_rfl (nuOf lam)) :
    (g.det ^ (-(lam (Fin.last m)))) • rowAct K g⁻¹ (map (algebraMap O K) f) ∈ Dl0 O m lam (colSpan O g) := by
  rw [dw_eq hinj m lam hlam g hg]
  refine ⟨rowAct K g⁻¹ (map (algebraMap O K) f), ⟨f, hf, ?_⟩, rfl⟩
  change map (algebraMap O K) f = rowAct K g (rowAct K g⁻¹ (map (algebraMap O K) f))
  rw [rowAct_cancel g g⁻¹ (Matrix.nonsing_inv_mul g hg)]
end Formalism.L2.G.RelativeIndexFlags.Core
