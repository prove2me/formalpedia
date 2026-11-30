-- Prove2me | solution 1 for GlobalTheory.HL.GoodAlmostAll.good_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T15:37:33.769052+00:00
-- url     : https://prove2.me/submissions/f7600cd1-1c60-4854-9845-0258aaf05728

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_6e.hex_d2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PsiEDef
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_e7.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GFrames
import Definitions.hex_ac.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEqZpowMulUnit
import Definitions.hex_36.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthonormalBasisAndOneOrbit
import Definitions.hex_46.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsEquivOfRetractions
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_7d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramesCommonStabiliserEqPairingMatrixStabiliser
import Definitions.hex_90.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandard
import Definitions.hex_40.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFacts
import Definitions.hex_9c.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnesses
import Definitions.hex_f3.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesStabilizerActsOnTerms
import Definitions.hex_b2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryActsOnTerms
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBound
import Definitions.hex_b8.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsGluingHomomorphismDefectGroup
import Definitions.hex_96.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitEntries
import Definitions.hex_f8.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntegralOfMulVec
import Definitions.hex_41.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HmUnit
import Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalExtend
import Definitions.hex_32.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsIntegralOfQuad
import Definitions.hex_7e.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalHermitianFramesGoodAlmostAllPlaces
import Theorems.hex_b1.hex_d1.Thm_GlobalTheory_HL_GoodAlmostAll_unitIn_pow
import Theorems.hex_94.hex_11.Thm_GlobalTheory_HL_GoodAlmostAll_unitIn_alg
import Theorems.hex_0b.hex_c6.Thm_GlobalTheory_HL_GoodAlmostAll_f_scale
import Theorems.hex_59.hex_9d.Thm_P2M_GlobalTheory_HL_GoodAlmostAll_f__scale_a27e5a29dd79
import Theorems.hex_df.hex_42.Thm_GlobalTheory_HL_GoodAlmostAll_D_scale
import Theorems.hex_46.hex_a4.Thm_GlobalTheory_HL_GoodAlmostAll_G_scale
import Theorems.hex_7f.hex_96.Thm_GlobalTheory_HL_GoodAlmostAll_unitIn_ok
import Theorems.hex_64.hex_38.Thm_GlobalTheory_HL_GoodAlmostAll_unitIn_sc
import Theorems.hex_5e.hex_de.Thm_GlobalTheory_HL_GoodClass_UnitIn_mul
import Theorems.hex_42.hex_a5.Thm_GlobalTheory_HL_GoodClass_UpU_det
import Theorems.hex_e8.hex_c7.Thm_GlobalTheory_HL_GoodClass_UpU_mul
import Theorems.hex_aa.hex_7f.Thm_GlobalTheory_HL_GoodClass_unitIn_prod
import Theorems.hex_95.hex_3a.Thm_GlobalTheory_HL_PlacesInt_nontrivial_Ep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.HL.StdPlace NumberField IsDedekindDomain
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.GoodAlmostAll
open GlobalTheory.HL.GoodClass
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {sig : E →ₐ[F] E}
variable {A : Places F E sig} {r k : ℕ} (G : GFrames A r k) (p : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.HL.GoodAlmostAll
theorem _root_.solution (hgg : (G.S p).gg = false) (u : (𝒪[(A.loc p).Fp])ˣ)
    (hu : ((u : 𝒪[(A.loc p).Fp]) : (A.loc p).Fp) = G.c p)
    (hHm : ∀ i j, Ok A p (G.Hm i j)) (hdet : Ok A p G.Hm.det)
    (hf : ∀ a i, Ok A p (G.f a i)) (hf' : ∀ a i, Ok A p (G.f' a i))
    (hes : ∀ a i, Ok A p (G.es a i)) (hes' : ∀ a i, Ok A p (G.es' a i))
    (hD : ∀ l, Ok A p (G.D l)) (hGr : Ok A p G.Gr) : Good (G.S p) := by
  haveI := PlacesInt.nontrivial_Ep (A.loc p)
  have hc : UnitIn (A.L p).O (algebraMap (A.loc p).Fp (A.loc p).Ep (G.c p)) := hu ▸ unitIn_alg (A.L p) u
  have hP : ∀ n, UnitIn (A.L p).O (∏ i ∈ Finset.range n, sc G p i) := fun n =>
    unitIn_prod _ _ _ fun i _ => unitIn_sc G p u hu i
  refine ⟨hgg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    rw [G.Hm_eq p]
    exact (hHm i j).1
  · have hdet' : (G.S p).Hm.det = (A.loc p).ιE G.Hm.det := by
      rw [G.Hm_eq p, RingHom.map_det, RingHom.mapMatrix_apply]
    have hne : G.Hm.det ≠ 0 := by
      intro h0
      have := (G.S p).herm.2
      rw [hdet', h0, map_zero] at this
      exact not_isUnit_zero this
    obtain ⟨-, y, hy, hxy⟩ := unitIn_ok hdet hne
    exact ⟨y, hy, hdet' ▸ hxy⟩
  · intro a i
    rw [f_scale G p a]
    exact (A.L p).O.mul_mem (unitIn_sc G p u hu a).1 (hf a i).1
  · intro a i
    rw [f'_scale G p a]
    exact (A.L p).O.mul_mem (unitIn_sc G p u hu a).1 (hf' a i).1
  · intro a i
    rw [G.es_eq p a]
    exact (A.L p).O.mul_mem (by rw [map_pow]; exact (unitIn_pow hc _).1) (hes a i).1
  · intro a i
    rw [G.es'_eq p a]
    exact (A.L p).O.mul_mem (by rw [map_pow]; exact (unitIn_pow hc _).1) (hes' a i).1
  · have hne : G.Gr ≠ 0 := by
      intro h0
      apply (G.S p).G_ne
      change (G.S p).G = 0
      rw [G_scale, h0, map_zero, mul_zero]
    have := (unitIn_pow (hP r) 4).mul (unitIn_ok hGr hne)
    rw [← G_scale] at this
    exact this
  · intro l hl
    have hne : G.D l ≠ 0 := by
      intro h0
      apply hl
      rw [D_scale, h0, map_zero, mul_zero]
    have := (unitIn_pow (hP l) 2).mul (unitIn_ok (hD l) hne)
    rw [← D_scale] at this
    exact this
end GlobalTheory.HL.GoodAlmostAll
