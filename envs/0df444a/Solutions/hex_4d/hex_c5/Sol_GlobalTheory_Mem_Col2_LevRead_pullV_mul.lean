-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.LevRead.pullV_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:52:42.646489+00:00
-- url     : https://prove2.me/submissions/4c240662-8b5f-45cf-8179-d0fce1319daf

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_a8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedLtOfMem
import Definitions.hex_4a.hex_5b.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Afsplit
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Theorems.hex_67.hex_8c.Thm_GlobalTheory_ZH_RatModel_val_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 Formalism.UG Formalism.UG.P Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.LevRead
variable {E : Type} [Field E] [NumberField E] {P : HeightOneSpectrum (𝓞 E)}
variable {F : Type} [Field F] [NumberField F] [Algebra F E] {n : ℕ}
namespace GlobalTheory.Mem.Col2.LevRead
theorem _root_.solution (g m : GL (Fin n) (AfE F E)) [StarRing E] (x : Sp E n) (i : Fin n) :
    Col2.pullV (g * m⁻¹) x i = ∑ j, (m : Matrix (Fin n) (Fin n) (AfE F E)) i j * Col2.pullV g x j := by
  unfold Col2.pullV
  rw [_root_.mul_inv_rev, inv_inv, Units.val_mul, ← Matrix.mulVec_mulVec]
  rfl
end GlobalTheory.Mem.Col2.LevRead
