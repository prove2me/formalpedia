-- Prove2me | solution 1 for GlobalTheory.FramedExt.dual_ext
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T15:18:58.097499+00:00
-- url     : https://prove2.me/submissions/05610472-40c1-4279-a244-c0ee464060b1

import Mathlib
import Definitions.hex_57.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaKeySectionValuationBoundsDifferent
import Definitions.hex_9d.hex_24.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProofFree
import Definitions.hex_ee.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBRing
import Definitions.hex_df.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsNormalFormArcDatumFramedPointRootOfUnity
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_7e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_StalkOfAppLEEq
import Definitions.hex_0f.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralFramedDataCompleteDVRExtension
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9a.hex_99.Thm_GlobalTheory_Frames_Glue_dual_ext
import Theorems.hex_f6.hex_3f.Thm_GlobalTheory_RelChart_dual_ext
import Theorems.hex_6c.hex_1e.Thm_GlobalTheory_SqZero_dual_ext
import Theorems.hex_50.hex_e1.Thm_GlobalTheory_TanBasisLocal_dual_ext

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LamT GlobalTheory.KeyFourth GlobalTheory.IndefiniteRowSideFullHecke.FibreFramesOnModels
noncomputable section
open GlobalTheory GlobalTheory.FramedExt
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (F₁ F₂ : DualNumber R →+* DualNumber R')
    (h : ∀ a : R, F₁ (algebraMap R (DualNumber R) a) = F₂ (algebraMap R (DualNumber R) a))
    (hε : F₁ DualNumber.eps = F₂ DualNumber.eps) : F₁ = F₂ := by
  apply RingHom.ext; intro x
  rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq x, DualNumber.inr_eq_smul_eps, Algebra.smul_def,
    ← TrivSqZeroExt.algebraMap_eq_inl]
  simp only [map_add, map_mul]
  rw [h, h, hε]
