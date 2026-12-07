-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_comm_onFrame_8ea4a02474b7
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:10:13.869311+00:00
-- url     : https://prove2.me/submissions/843e6b22-e622-4ffc-a924-795c5429cd74

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Theorems.hex_79.hex_f1.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_comm_onPart_064abb96dd34
import Theorems.hex_d5.hex_9b.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_matHom_onFrame_6c5c0c417d14
import Theorems.hex_f1.hex_b9.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_Q_fix_of_uPart_6a27b8080b81
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_1d.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_mul_eq_of_unitary_1ceace18c49f
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
theorem _root_.solution (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) (T : Finset (Fin r))
    (g : GAd σ J) (hg : g ∈ levi σ J X Y T) {t : GAd σ J} (ht : t ∈ uPart σ J X Y T) :
    t * onFrame hCM hJ hW T g hg = onFrame hCM hJ hW T g hg * t := by
  have hJu : IsUnit (JR (F := F) (AF F) J).det := by
    rw [show JR (F := F) (AF F) J = J.map (inclR (F := F) (AF F)) from rfl,
      show (J.map (inclR (F := F) (E := E) (AF F))).det = inclR (F := F) (E := E) (AF F) J.det from
      (RingHom.map_det (inclR (F := F) (E := E) (AF F)) J).symm]
    exact (isUnit_iff_ne_zero.2 hJ.2).map (inclR (F := F) (E := E) (AF F))
  have htQ := Q_fix_of_uPart hCM hJ hW ht
  have hQt := GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm.mul_eq_of_unitary hJu (matHom_unitary t) (adMat_P_selfAdjoint hCM hJ _) htQ
  have hc := comm_onPart htQ hQt (comm_Q hCM hJ hW hg)
  refine GlobalTheory.AdelicU.matHom_injective (AF F) σ J ?_
  rw [map_mul, map_mul]
  exact Units.ext (by rw [Units.val_mul, Units.val_mul, matHom_onFrame]; exact hc)
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
