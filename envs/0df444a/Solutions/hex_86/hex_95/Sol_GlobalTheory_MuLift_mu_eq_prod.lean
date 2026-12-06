-- Prove2me | solution 1 for GlobalTheory.MuLift.mu_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T22:22:47.941956+00:00
-- url     : https://prove2.me/submissions/c4b43e83-d94f-4af2-a756-7ed998f6747a

import Mathlib
import Definitions.hex_a7.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasWitness
import Definitions.hex_01.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCharacterOnLifts
import Definitions.hex_d2.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIdempotentSumAuxiliaryPlaces
import Definitions.hex_91.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypePlacesNotPairwiseConjugate
import Definitions.hex_9c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TameHeckeIntegralUnitsEqResidueCharProduct
import Definitions.hex_e9.hex_29.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PlaceOverTypePrimeDividesOrConjugate
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b1.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TameOnBaseCharacter
import Theorems.hex_fb.hex_7e.Thm_GlobalTheory_MuLift_exists_root
import Theorems.hex_91.hex_a9.Thm_GlobalTheory_MuLift_resS_eq_gen
import Theorems.hex_9f.hex_32.Thm_GlobalTheory_MuLift_det_int_gen
import Theorems.hex_fa.hex_1a.Thm_GlobalTheory_MuLift_cA_cA
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_09.hex_b1.Thm_Formalism_L2_Theta_cA_cA
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_a2.hex_9c.Thm_GlobalTheory_DualPairCheck_cA_cA
import Theorems.hex_88.hex_82.Thm_GlobalTheory_GeoLevel_LiftChar_exists_finUnit_root
import Theorems.hex_24.hex_f6.Thm_GlobalTheory_IdemRes_toEAf_mem_of_finPart
import Theorems.hex_8d.hex_12.Thm_GlobalTheory_IdemSupport_finPart_cA_mem
import Theorems.hex_ec.hex_2a.Thm_GlobalTheory_LatVac_cA_cA
import Theorems.hex_29.hex_71.Thm_GlobalTheory_PlaceDatum_finPart_mem_of_toEAf
import Theorems.hex_18.hex_e1.Thm_GlobalTheory_PlaceDatum_idemSum_mul_self
import Theorems.hex_04.hex_a8.Thm_GlobalTheory_PlaceDatum_infPart_cA
import Theorems.hex_6d.hex_b1.Thm_GlobalTheory_PlaceDatum_infPart_idemSum
import Theorems.hex_f6.hex_b6.Thm_GlobalTheory_PlaceIdem_infPart_cA
import Theorems.hex_27.hex_ef.Thm_GlobalTheory_SplitIdem_exists_root
import Theorems.hex_7f.hex_27.Thm_GlobalTheory_TameProd_resS_idemSum
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_da.hex_5e.Thm_ReciprocityTheory_PGsh_exists_root


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MuLift
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links
open Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj GlobalTheory.StepLaw
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
set_option maxHeartbeats 1000000
namespace GlobalTheory.MuLift
theorem _root_.solution {V : HSp D} {χ : (AE D)ˣ →* Circle} {mu : GA D V → ℂ} (hV : MuVal V χ mu) {e : AE D}
    {P : Finset (Pl D.host.E)} (he : IsIdemSum e P) {c : ∀ PP : Pl D.host.E, (kP PP)ˣ →* ℂˣ} (hχ : TameOn χ e P c)
    {β : GL (Fin V.rank) (Formalism.IndefR.Lev.EAf D)} {k : GA D V} (hf : k ∈ GfC V) (hk : finE V k ∈ St β) :
    mu k = ∏ PP ∈ P, ((c PP (Matrix.GeneralLinearGroup.det (redFn β PP (finE V k))) : ℂˣ) : ℂ) := by
  obtain ⟨hd, hr⟩ : ∃ h : toEAf D (Formalism.L2.Theta.mt V k).det ∈ Formalism.L2.Herm.intAf D.host.F D.host.E,
      ∀ PP : Pl D.host.E, ((Matrix.GeneralLinearGroup.det (redFn β PP (finE V k)) : (kP PP)ˣ) : kP PP) =
        resS D.host.F PP ⟨_, h⟩ := det_int_gen hk ((toEAf D).map_det _)
  have e5 : (finHom V k).1.det = finPart D (Formalism.L2.Theta.mt V k).det := ((finPart D).map_det _).symm
  obtain ⟨x, hx, hx1, hx2, hx3⟩ := GlobalTheory.GeoLevel.LiftChar.exists_finUnit_root V k hf
    (e5 ▸ GlobalTheory.PlaceDatum.finPart_mem_of_toEAf hd)
  obtain ⟨hei, her⟩ := GlobalTheory.TameProd.resS_idemSum he
  have hinf := GlobalTheory.PlaceDatum.infPart_idemSum he
  obtain ⟨y, hy, hy1, hy2, hy3, hy4, hy5⟩ := exists_root (cA D) cA_cA
    ((Formalism.L2.Herm.intAf D.host.F D.host.E).comap (toEAf D))
    (fun z hz => GlobalTheory.IdemRes.toEAf_mem_of_finPart
      (GlobalTheory.IdemSupport.finPart_cA_mem (GlobalTheory.PlaceDatum.finPart_mem_of_toEAf hz)))
    (infPart D) (d := (Formalism.L2.Theta.mt V k).det) (GlobalTheory.PlaceDatum.idemSum_mul_self he) he.2 hei hinf
    (GlobalTheory.PlaceDatum.infPart_cA hinf) x hx hx1 (GlobalTheory.IdemRes.toEAf_mem_of_finPart hx2)
    (GlobalTheory.IdemRes.toEAf_mem_of_finPart hx3)
  rw [hV.2 k y hy]
  refine hχ y hy1 hy2 hy3 hy4 (fun PP => Matrix.GeneralLinearGroup.det (redFn β PP (finE V k))) fun PP hP => ?_
  refine (hr PP).trans (resS_eq_gen PP hei hd hy2 (her PP hP) ?_)
  rw [← RingHom.map_mul, ← hy5, RingHom.map_mul]
end GlobalTheory.MuLift
