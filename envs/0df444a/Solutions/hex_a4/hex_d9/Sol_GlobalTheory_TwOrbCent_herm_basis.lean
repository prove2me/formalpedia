-- Prove2me | solution 1 for GlobalTheory.TwOrbCent.herm_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:21:08.026482+00:00
-- url     : https://prove2.me/submissions/fb5efbd5-97ab-437f-abfa-033a6f42bf00

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_44.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulHomInjective
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_7a.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedCentralizerEqMapNormOneTorus
import Theorems.hex_c2.hex_9f.Thm_GlobalTheory_TwOrbCent_herm_sum_left
import Theorems.hex_b6.hex_f5.Thm_GlobalTheory_TwOrbCent_herm_sum_right
import Theorems.hex_ea.hex_8e.Thm_GlobalTheory_TwOrbCent_herm_smul_left
import Theorems.hex_b4.hex_6f.Thm_GlobalTheory_TwOrbCent_herm_smul_right
import Theorems.hex_be.hex_9b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeisenbergWeilMatrices_herm_smul_left
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_d9.hex_ba.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_left
import Theorems.hex_27.hex_7d.Thm_ReciprocityTheory_ChartRestriction_G_FD_HermitianTraceFormVanishing_herm_smul_right


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.TwOrbCent
open GlobalTheory.UnitLemma GlobalTheory.TwOrbLat
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {w : Pl E} {K : UQ}
  (e : K.E ≃+* w.adicCompletion E) {a : ℕ} {B : InvAlg K} (b : Module.Basis (Fin a) K.E B.A)
namespace GlobalTheory.TwOrbCent
theorem _root_.solution (x y z : B.A) :
    B.herm x y z = ∑ i, ∑ j, b.repr y i * B.herm x (b i) (b j) * K.c (b.repr z j) := by
  conv_lhs => rw [← b.sum_repr y, ← b.sum_repr z]
  rw [herm_sum_left]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [herm_sum_right]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [herm_smul_left, herm_smul_right]
  ring
end GlobalTheory.TwOrbCent
