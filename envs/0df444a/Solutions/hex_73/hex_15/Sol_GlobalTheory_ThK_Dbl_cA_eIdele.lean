-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.cA_eIdele
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:13:34.413424+00:00
-- url     : https://prove2.me/submissions/6293e79f-50dc-454a-b362-5421aa854748

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_48.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NotIsCompactUnivFv
import Definitions.hex_ab.hex_78.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousInfiniteAdeleMap
import Definitions.hex_07.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_Hilbert90AdeleRingTensorQuadratic
import Definitions.hex_a7.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormPrimeIffInertiaDegEqOneAndFiniteRamified
import Definitions.hex_84.hex_e9.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstHecke
import Definitions.hex_5b.hex_4f.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ConstIdele
import Theorems.hex_12.hex_39.Thm_GlobalTheory_ThK_Dbl_cA_eq
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_67.hex_d6.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_infiniteAdeleRing_of_numberField_field
import Theorems.hex_a3.hex_d7.Thm_GlobalTheory_CuspRep_continuous_infEq
import Theorems.hex_7b.hex_fa.Thm_GlobalTheory_IdeleCovolume_pFin_eIdele
import Theorems.hex_05.hex_ab.Thm_GlobalTheory_IdeleCovolume_pInf_eIdele
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_84.hex_92.Thm_GlobalTheory_UnitaryHeckeBaseChange_toAdele_cA
import Theorems.hex_c3.hex_3f.Thm_P2M_GlobalTheory_IdemSupport_Comparison__conj_4f83c64c4ad3
import Theorems.hex_18.hex_76.Thm_P2M_GlobalTheory_UnitaryHeckeBaseChange_Comparison__conj_19ccfbdd0c08


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.UnitaryHeckeBaseChange (toAdele adeleEquiv cP)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
namespace GlobalTheory.ThK.Dbl
theorem _root_.solution (h : IsCMExt F E σ) [IsTotallyComplex E] {z : AE F E} (hz : toAdele F E z = GlobalTheory.IdeleCovolume.eIdele E) :
    cA σ z = z := by
  obtain ⟨_, rfl⟩ := (GlobalTheory.UnitaryHeckeBaseChange.isCMExt_iff σ).1 h
  have := GlobalTheory.AdelicUnitaryTop.t2Space_infiniteAdeleRing_of_numberField_field E
  refine (GlobalTheory.UnitaryHeckeBaseChange.bijective_toAdele h).1 ?_
  rw [cA_eq]
  refine (GlobalTheory.UnitaryHeckeBaseChange.toAdele_cA z).trans ?_
  rw [hz]
  let A := (GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.conj F E).toRingEquiv.toRingHom.toAlgebra
  let c := @GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.infiniteAdeleMap E E _ _ A
  let ρ : ℝ →+* InfiniteAdeleRing E :=
    (GlobalTheory.CuspRep.infEq E).toRingHom.comp ((Pi.constRingHom _ ℂ).comp Complex.ofRealHom)
  have hρ : Continuous ρ := (GlobalTheory.CuspRep.continuous_infEq E).comp (continuous_pi fun _ => Complex.continuous_ofReal)
  have k := congrFun (Rat.denseRange_cast.equalizer
    ((@GlobalTheory.UnitaryHeckeBaseChange.continuous_infiniteAdeleMap E E _ _ _ _ A).comp hρ) hρ
    (funext fun q => RingHom.congr_fun (RingHom.ext_rat ((c.comp ρ).comp (Rat.castHom ℝ)) (ρ.comp (Rat.castHom ℝ))) q)) (Real.exp 1)
  have e1 : (GlobalTheory.IdeleCovolume.eIdele E : AdeleRing (𝓞 E) E).1 = ρ (Real.exp 1) :=
    (GlobalTheory.CuspRep.infEq E).symm_apply_eq.1 (funext fun w => (GlobalTheory.IdeleCovolume.pInf_eIdele E w).trans (Complex.ofReal_exp 1).symm)
  have e2 : (GlobalTheory.IdeleCovolume.eIdele E : AdeleRing (𝓞 E) E).2 = 1 := GlobalTheory.IdeleCovolume.pFin_eIdele E
  exact Prod.ext ((congrArg c e1).trans (k.trans e1.symm))
    ((congrArg (@GlobalTheory.IndefiniteRowSideFullHecke.UnitaryHeckeCharacterIdele.finiteAdeleMap E E _ _ _ _ A) e2).trans ((map_one _).trans e2.symm))
end GlobalTheory.ThK.Dbl
