-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_mul_inv_onFrame_mem_uPart_8421f964c7bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:35:35.606986+00:00
-- url     : https://prove2.me/submissions/d5e415f0-71ce-454a-ba90-6357f92d26f0

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Theorems.hex_d8.hex_78.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_mul_onPart_inv_fbb30aeb24a5
import Theorems.hex_db.hex_09.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_fix_span_1919d1066f31
import Theorems.hex_db.hex_3b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_matHom_onFrame_inv_8df550f2bdac
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY onPart ind)
open Formalism.UG (cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
theorem _root_.solution (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y)
    (T : Finset (Fin r)) (g : GAd σ J) (hg : g ∈ levi σ J X Y T) :
    g * (onFrame hCM hJ hW T g hg)⁻¹ ∈ uPart σ J X Y T := by
  intro y hy
  have hQy := Q_fix_span hCM hJ hW (upTo T) hy
  rw [map_mul, Units.val_mul, matHom_onFrame_inv]
  rw [← hQy, mulVec_mulVec,
    mul_onPart_inv (adMat_P_idempotent hCM hJ hW _) (matHom_mul_inv g)]
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
