-- Prove2me | solution 1 for GlobalTheory.ThKUTr.trHom_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:39:58.58497+00:00
-- url     : https://prove2.me/submissions/901247cf-229b-40b6-83e7-a6369e95a9d3

import Mathlib
import Definitions.hex_00.hex_81.Def_Development_AbelianVarietyTheory_Definitions_Foundations_GLintEqKOAndPrincEqKOne
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_69.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemFinPt
import Definitions.hex_83.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranspAlt
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_b8.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedCmDataStatement
import Definitions.hex_0f.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewSpaceDetNeZeroStatement
import Definitions.hex_82.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianFormIntegralLatticeExistsStatement
import Definitions.hex_9b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanSkewHermitianNormalFormStatement
import Definitions.hex_ed.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleRingInfiniteFiniteSplitStatement
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormUnitaryStatement
import Definitions.hex_04.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanNormalFormLatticeStatement
import Definitions.hex_fe.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUnitaryNormalFormStatement
import Definitions.hex_0f.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedDataLocalIdentityInf
import Theorems.hex_1c.hex_04.Thm_GlobalTheory_ThKUTr_glueM_sub_one
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_ec.hex_a7.Thm_GlobalTheory_ThKUTr_mat_trHom
import Theorems.hex_16.hex_79.Thm_GlobalTheory_ThKUTr_rawT_val


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
open GlobalTheory GlobalTheory.ThKUTr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
  {W : Spc F E n} {Φ : AE F E ≃+* (InfinitePlace F → ℂ) × (E ⊗[F] Formalism.MainNotions.S.Af F)} {ε : InfinitePlace F → Fin n → Bool}
  {P : InfinitePlace F → (Matrix (Fin n) (Fin n) ℂ)ˣ} {H : Subgroup (GL (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F))}
  (hU : ∀ x, GlobalTheory.ThKUTr.rawT Φ ε P H x ∈ UG (cA σ) (incM F W.J))
include hU
namespace GlobalTheory.ThKUTr
theorem _root_.solution (hΦ : ∀ (u : AF F) z, u.2 = 0 → (Φ z).1 = 0 → u • z = 0) (k : H) :
    At (fun a : AF F => a.2) (mat (GlobalTheory.ThKUTr.trHom σ W.J Φ ε P H hU (1, k)) - 1) := by
  intro u hu
  ext i j
  rw [Matrix.smul_apply, Matrix.zero_apply]
  refine hΦ u _ hu ?_
  rw [GlobalTheory.ThKUTr.mat_trHom, GlobalTheory.ThKUTr.rawT_val, glueM_sub_one]
  funext w
  show (((P w : Matrix (Fin n) (Fin n) ℂ) * Formalism.MainNotions.S.uMat ((1 : ∀ v : InfinitePlace F, Formalism.REAL.UJ (ε v)) w) *
    (((P w)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ) : Matrix (Fin n) (Fin n) ℂ)) - 1) i j = 0
  rw [show Formalism.MainNotions.S.uMat ((1 : ∀ v : InfinitePlace F, Formalism.REAL.UJ (ε v)) w) = 1 from rfl, Matrix.mul_one, Units.mul_inv,
    sub_self, Matrix.zero_apply]
end GlobalTheory.ThKUTr
