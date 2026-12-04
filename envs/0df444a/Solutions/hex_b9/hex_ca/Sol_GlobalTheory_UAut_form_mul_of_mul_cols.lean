-- Prove2me | solution 1 for GlobalTheory.UAut.form_mul_of_mul_cols
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T09:21:34.610592+00:00
-- url     : https://prove2.me/submissions/398b5287-a239-4bae-af62-fe4d463ef48a

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Theorems.hex_72.hex_85.Thm_GlobalTheory_AutFunCounterexample_cT_map_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable {σ J}
namespace GlobalTheory.UAut
theorem _root_.solution {C : Matrix (Fin n) (Fin r) E} {g : GAd σ J} {B : Matrix (Fin r) (Fin r) (AF F ⊗[F] E)}
    (h : (matHom _ σ J g).1 * adMat F C = adMat F C * B) :
    adMat F (cT (σ : E →+* E) C * J) * (matHom _ σ J g⁻¹).1 = cT (sigR (AF F) σ) B * adMat F (cT (σ : E →+* E) C * J) := by
  have hg : cT (sigR (AF F) σ) (matHom _ σ J g).1 * adMat F J * (matHom _ σ J g).1 = adMat F J := g.2
  have hi : (matHom _ σ J g).1 * (matHom _ σ J g⁻¹).1 = 1 := Units.mul_inv g.1
  have e : adMat F J * (matHom _ σ J g⁻¹).1 = cT (sigR (AF F) σ) (matHom _ σ J g).1 * adMat F J := by
    conv_lhs => rw [← hg, Matrix.mul_assoc, hi, Matrix.mul_one]
  rw [adMat, Matrix.map_mul, ← GlobalTheory.AutFunCounterexample.cT_map_gen, Matrix.mul_assoc, e, ← Matrix.mul_assoc, ← _root_.Formalism.UG.cT_mul, h, _root_.Formalism.UG.cT_mul,
    Matrix.mul_assoc]
end GlobalTheory.UAut
