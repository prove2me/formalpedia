-- Prove2me | solution 1 for UpperTheory.V.Sd.EG.dirG_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T19:00:20.606414+00:00
-- url     : https://prove2.me/submissions/f1960cec-fbf7-4203-8422-8483ce32e92d

import Definitions.hex_6c.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_HeckeIdealEnd
import Definitions.hex_94.hex_54.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_HolomorphicIrreducibility_Adelise
import Definitions.hex_47.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_TemperedLocalComponents_RealExistenceFromPublished
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_95.hex_e3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PlaceBasic
import Definitions.hex_d2.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PrimitiveFrobeniusFixed_PrimRam
import Definitions.hex_9c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ChebotarevDegreeOne
import Definitions.hex_43.hex_2e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ChebotarevDegreeOneIffCheb_897d6ff5a2cb8115
import Definitions.hex_34.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HilbertClassFieldOfGlobalArtinReciprocity
import Definitions.hex_1f.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_ClosedHeckeCosets_IsClosedSmall
import Theorems.hex_71.hex_76.Thm_UpperTheory_V_Sd_EG_norm_root
import Theorems.hex_04.hex_61.Thm_UpperTheory_V_Sd_EG_dirG_val
import Theorems.hex_79.hex_49.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_val_one
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_da.hex_74.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_val_one
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_6d.hex_02.Thm_Formalism_L2_Th1_A_IsDer_map_pow
import Theorems.hex_24.hex_4a.Thm_Formalism_MainNotions_IntegralHeckeForms_card_ne_zero
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_8b.hex_dc.Thm_GlobalTheory_AnalyticHom_val_one
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_8d.hex_f6.Thm_GlobalTheory_ExportFromInputs_card_ne_zero
import Theorems.hex_2b.hex_20.Thm_GlobalTheory_FiniteFlatKilled_pow_card_eq_one
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_a3.hex_bc.Thm_GlobalTheory_LGrp_Zonal_card_ne_zero
import Theorems.hex_1d.hex_2e.Thm_GlobalTheory_MemLoc_FrobLaws_norm_root
import Theorems.hex_0e.hex_4f.Thm_GlobalTheory_MemLoc_GaussDefinite_norm_root
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_ThetaTrace_IsRepsModTors_card
import Theorems.hex_38.hex_4a.Thm_GlobalTheory_ZH_RatModel_val_one
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
import Theorems.hex_5f.hex_32.Thm_UpperTheory_V_TR_CuspSub_HasSat_card
import Theorems.hex_cd.hex_93.Thm_WlocSk_HM_Grp_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
open GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Base UpperTheory.V.Published
open UpperTheory UpperTheory.V UpperTheory.V.Sd UpperTheory.V.Sd.EG
variable {l : ℕ} [hl : Fact l.Prime] {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω]
namespace UpperTheory.V.Sd.EG
theorem _root_.solution {N : ℕ} [NeZero N] (χ : DirichletCharacter (Qbar l) N) (s : G ℚ Ω) :
    ‖(Chr.dirG ℚ Ω χ s : Qbar l)‖ = 1 := by
  refine norm_root (n := Fintype.card (ZMod N)ˣ) Fintype.card_ne_zero ?_
  rw [dirG_val, ← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
end UpperTheory.V.Sd.EG
