-- Prove2me | solution 1 for GlobalTheory.AdelicU.rho_eq_splitEquivIn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:21:29.050009+00:00
-- url     : https://prove2.me/submissions/2af990bd-2f2c-4050-934b-1e6218ff90a8

import Mathlib
import Definitions.hex_32.hex_e9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NonemptyAlgHomOfNotIsField
import Definitions.hex_80.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactLevelOffFinEmpty
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_b0.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsContinuousPadic
import Definitions.hex_ae.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIntOv
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Theorems.hex_46.hex_ca.Thm_GlobalTheory_AdelicU_chart_eq_splitProj
import Theorems.hex_5d.hex_55.Thm_GlobalTheory_AdelicU_isCMExt_host
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_12.hex_e2.Thm_GlobalTheory_SplitHecke_rho_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicU
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (bc stabGL GLint princ cT)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {v : HeightOneSpectrum (𝓞 F)}
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.NTheta GlobalTheory.SplitHecke
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {e : AE D} {v : HeightOneSpectrum (𝓞 D.host.F)} {π : AE D →+* Fv D.host.F v}
namespace GlobalTheory.AdelicU
theorem _root_.solution (hπ : Chart e v π) (V : HSp D) (hJ : IsHermND D.sp.cm.sig V.gram)
    (β : GL (Fin V.rank) (Fv D.host.F v)) (g : GA D V) :
    rho V π β g = splitEquivIn (isCMExt_host D) hJ (chartEmb hπ) β (proj D.sp.cm.sig V.gram v g) := by
  refine Units.ext ?_
  rw [rho_val, splitEquivIn_apply, Units.val_mul, Units.val_mul]
  congr 2
  exact Matrix.ext fun i j => chart_eq_splitProj hπ _
end GlobalTheory.AdelicU
