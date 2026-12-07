-- Prove2me | solution 1 for GlobalTheory.ThKUTr.trHom_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T18:37:46.593002+00:00
-- url     : https://prove2.me/submissions/98b0e20c-8a48-4a16-8dcc-694252385270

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
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_c9.hex_e8.Thm_GlobalTheory_IsSymplecticBasisOfType_isUnit
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_56.hex_5f.Thm_GlobalTheory_ThKUTr_glueM_apply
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
theorem _root_.solution (B : Base F E)
    (hΦ : ∀ x : E, Φ (inclR (F := F) (AF F) x) = (fun w => (B.emb w).1 x, Formalism.UG.inclE (F := F) (Formalism.MainNotions.S.Af F) x))
    (γ : GL (Fin n) E) (x : ∀ v : InfinitePlace F, Formalism.REAL.UJ (ε v)) (y : H)
    (hx : ∀ v, Formalism.MainNotions.S.uMat (x v) = (P v : Matrix (Fin n) (Fin n) ℂ)⁻¹ * (γ : Matrix (Fin n) (Fin n) E).map (B.emb v).1 *
      (P v : Matrix (Fin n) (Fin n) ℂ))
    (hy : ((y : GL (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) =
      (γ : Matrix (Fin n) (Fin n) E).map (Formalism.UG.inclE (F := F) (Formalism.MainNotions.S.Af F))) :
    GlobalTheory.ThKUTr.trHom σ W.J Φ ε P H hU (x, y) ∈ ratU σ W.J := by
  rw [ratU, Subgroup.mem_subgroupOf]
  refine ⟨γ, Units.ext ?_⟩
  ext i j
  show inclR (F := F) (AF F) ((γ : Matrix (Fin n) (Fin n) E) i j) = mat (GlobalTheory.ThKUTr.trHom σ W.J Φ ε P H hU (x, y)) i j
  rw [GlobalTheory.ThKUTr.mat_trHom, GlobalTheory.ThKUTr.rawT_val, GlobalTheory.ThKUTr.glueM_apply, RingEquiv.eq_symm_apply, hΦ]
  refine Prod.ext (funext fun w => ?_) ?_
  · show (B.emb w).1 _ = ((P w : Matrix (Fin n) (Fin n) ℂ) * Formalism.MainNotions.S.uMat (x w) * ((P w)⁻¹ : (Matrix (Fin n) (Fin n) ℂ)ˣ)) i j
    have hdet : IsUnit (P w : Matrix (Fin n) (Fin n) ℂ).det := (Matrix.isUnit_iff_isUnit_det _).1 (P w).isUnit
    rw [hx w, Matrix.coe_units_inv, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet,
      Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hdet, Matrix.mul_one, Matrix.map_apply]
  · show _ = ((y : GL (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) : Matrix (Fin n) (Fin n) (E ⊗[F] Formalism.MainNotions.S.Af F)) i j
    rw [hy]
    rfl
end GlobalTheory.ThKUTr
