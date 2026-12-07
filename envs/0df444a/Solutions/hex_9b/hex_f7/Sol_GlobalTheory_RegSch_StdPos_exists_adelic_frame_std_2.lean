-- Prove2me | solution 2 for GlobalTheory.RegSch.StdPos.exists_adelic_frame_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:19:42.513003+00:00
-- url     : https://prove2.me/submissions/76ede508-5126-4322-84d5-52a7c0d9ea68

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_c1.hex_b5.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_WittDecompSymplInclIsotropicInclAnisotropic
import Definitions.hex_b9.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGoodCompatThree
import Theorems.hex_0b.hex_5b.Thm_GlobalTheory_RegSch_StdPos_map_form
import Theorems.hex_da.hex_68.Thm_GlobalTheory_RegSch_StdPos_map_std
import Theorems.hex_d0.hex_ad.Thm_GlobalTheory_RegSch_StdPos_exists_arch_frame_std
import Theorems.hex_47.hex_a6.Thm_GlobalTheory_RegSch_StdPos_compInf_sigR
import Theorems.hex_a4.hex_b2.Thm_GlobalTheory_RegSch_StdPos_map_inclR_compInf
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_5c.hex_c4.Thm_GlobalTheory_AdelicU_Frames_exists_GL_of_components
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal TensorProduct Classical
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.StdPos
open Formalism.UG (cT bc cT_mul cT_one)
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n r m : ℕ}
  (J : Matrix (Fin n) (Fin n) E)
omit [NumberField E]
namespace GlobalTheory.RegSch.StdPos
theorem _root_.solution [IsTotallyReal F] (hn : m + 2 * r = n) {G : Matrix (Fin m) (Fin m) E}
    {X Y : Matrix (Fin n) (Fin r) E} {I : Matrix (Fin n) (Fin m) E} {Q : Matrix (Fin m) (Fin n) E}
    (XX : cT (σ : E →+* E) X * J * X = 0) (YY : cT (σ : E →+* E) Y * J * Y = 0) (YX : cT (σ : E →+* E) Y * J * X = 1)
    (XY : cT (σ : E →+* E) X * J * Y = 1) (IX : cT (σ : E →+* E) I * J * X = 0) (IY : cT (σ : E →+* E) I * J * Y = 0)
    (XI : cT (σ : E →+* E) X * J * I = 0) (YI : cT (σ : E →+* E) Y * J * I = 0) (II : cT (σ : E →+* E) I * J * I = G)
    (QX : Q * X = 0) (QY : Q * Y = 0) (QI : Q * I = 1) (c : GL (Fin m) (AF F ⊗[F] E)) (hc : IsMajorantFrame σ G c)
    {P P' : Matrix (Fin r) (Fin n) (AF F ⊗[F] E)} {Q' : Matrix (Fin m) (Fin n) (AF F ⊗[F] E)}
    (hP : P = (cT (σ : E →+* E) Y * J).map (inclR (F := F) (AF F)))
    (hP' : P' = (cT (σ : E →+* E) X * J).map (inclR (F := F) (AF F))) (hQ' : Q' = Q.map (inclR (F := F) (AF F))) :
    ∃ a : GL (Fin n) (AF F ⊗[F] E), IsMajorantFrame σ J a ∧ ∀ w,
      (cT (sigR _ σ) (a⁻¹).1 * (a⁻¹).1).map (compInf F E w) = (cT (sigR _ σ) P * P +
        (cT (sigR _ σ) Q' * ((cT (sigR _ σ) (c⁻¹).1 * (c⁻¹).1) * Q' : Matrix (Fin m) (Fin n) (AF F ⊗[F] E)) :
          Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) + cT (sigR _ σ) P' * P').map (compInf F E w) := by
  choose ε hε using hc
  choose b δ hb hf using fun w => exists_arch_frame_std σ J hn XX YY YX XY IX IY XI YI II QX QY QI w
    (bc (compInf F E w) c) (ε w) (hε w) (P := P.map (compInf F E w)) (P' := P'.map (compInf F E w))
    (Q' := Q'.map (compInf F E w)) (hP ▸ map_inclR_compInf _ w) (hP' ▸ map_inclR_compInf _ w) (hQ' ▸ map_inclR_compInf _ w)
  obtain ⟨a, -, ha⟩ := Frames.exists_GL_of_components ∅ (fun _ => 1) (fun _ _ => rfl) b
  refine ⟨a, fun w => ⟨δ w, by rw [ha w]; exact hb w⟩, fun w => ?_⟩
  refine (map_form _ (compInf_sigR σ w) a).trans (Eq.trans ?_ (map_std _ (compInf_sigR σ w) c P P' Q').symm)
  rw [ha w]
  exact hf w
end GlobalTheory.RegSch.StdPos
