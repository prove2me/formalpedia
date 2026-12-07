-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_BlockRange_block_kills_dcc5b211ea4d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:34:44.882581+00:00
-- url     : https://prove2.me/submissions/8824713b-cf1e-4742-877c-6ad52ed2f096

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_a2.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBlockEmb
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_26.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockEmbNormalises
import Definitions.hex_e6.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_UnitaryAdelicUnipotentLift
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ}
variable {X Y : Matrix (Fin n) (Fin r) E} {l d : ℕ}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
theorem _root_.solution (h : l + d ≤ r) {k : Fin r} (hk : k.val + 1 = l + d) {Z : Matrix (Fin n) (Fin r) E}
    (hZ : Formalism.UG.cT (σ : E →+* E) Z * J * Z = 0) {g : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)}
    {B : Matrix (Fin (k.val + 1)) (Fin (k.val + 1)) (AF F ⊗[F] E)}
    (e : g * adMat F (initCols Z k) = adMat F (initCols Z k) * B) :
    adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h Z) * J) * (g * adMat F (GlobalTheory.BlockForms.blkCols h Z)) = 0 := by
  let e' : Fin d → Fin (k.val + 1) := fun a => ⟨l + a.val, by omega⟩
  have h1 : g * adMat F (GlobalTheory.BlockForms.blkCols h Z) = (adMat F (initCols Z k) * B).submatrix id e' := by
    rw [← e]
    ext
    rfl
  have h2 : adMat F (Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h Z) * J) * adMat F (initCols Z k) = 0 := by
    have : Formalism.UG.cT (σ : E →+* E) (GlobalTheory.BlockForms.blkCols h Z) * J * initCols Z k = 0 := by
      ext a b
      exact congrFun (congrFun hZ (bIdx h a)) (b.castLE k.2)
    rw [← Matrix.map_mul, this]
    exact Matrix.map_zero _ (map_zero _)
  have h3 : (adMat F (initCols Z k) * B).submatrix id e' = adMat F (initCols Z k) * B.submatrix id e' := by
    ext
    rfl
  rw [h1, h3, ← Matrix.mul_assoc, h2, Matrix.zero_mul]
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.BlockRange
