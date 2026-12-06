-- Prove2me | solution 2 for GlobalTheory.Mem.Col2.TC.GLev0.loc_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T18:48:07.874777+00:00
-- url     : https://prove2.me/submissions/89e77106-ff19-495d-a49d-13e5331dfdf1

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_fc.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ResidueEqZeroIff
import Definitions.hex_5c.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TrueColumnSpacesStandardInFrameCoords
import Definitions.hex_95.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevelTwistPrimesStepZeroCharacterEqOne
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b8.hex_1a.Thm_GlobalTheory_Mem_Col2_LevRead_bc_afsplitU_ne
import Theorems.hex_d0.hex_59.Thm_GlobalTheory_Mem_Col2_LevRead_gl_ext
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_UnitarySplit_gl_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.UG.P Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.LevRead Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC GlobalTheory.Mem.Col2.TC.GLev0
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
variable {B : Base} {X : PreX B.toPre}
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))} {v : HeightOneSpectrum (𝓞 F)}
namespace GlobalTheory.Mem.Col2.TC.GLev0
theorem _root_.solution (x : GL (Fin n) (E ⊗[F] v.adicCompletion F)) {k : GL (Fin n) (AfE F E)} (hk : bc (prV (E := E) v) k = 1)
    (y : GL (Fin n) (AfE F E)) : y * afsplitU v x 1 * k = y * k * (afsplitU v x 1)⁻¹⁻¹ := by
  rw [inv_inv, mul_assoc, mul_assoc]
  refine congrArg _ (gl_ext fun v' => ?_)
  rw [map_mul, map_mul]
  by_cases e : v' = v
  · subst e
    rw [hk, mul_one, one_mul]
  · rw [bc_afsplitU_ne e, mul_one, one_mul]
end GlobalTheory.Mem.Col2.TC.GLev0
