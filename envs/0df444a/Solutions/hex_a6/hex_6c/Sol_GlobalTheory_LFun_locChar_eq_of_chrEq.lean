-- Prove2me | solution 1 for GlobalTheory.LFun.locChar_eq_of_chrEq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T08:38:45.291565+00:00
-- url     : https://prove2.me/submissions/76ccb84c-eca1-48f6-8f1d-17c29ed6f998

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Theorems.hex_1e.hex_4b.Thm_GlobalTheory_LFun_eq_locIdele
import Theorems.hex_1f.hex_7f.Thm_GlobalTheory_LFun_finSingle_self
import Theorems.hex_24.hex_66.Thm_GlobalTheory_LFun_finSingle_ne
import Theorems.hex_91.hex_f2.Thm_GlobalTheory_LFun_mem_int_iff
import Theorems.hex_c7.hex_a1.Thm_GlobalTheory_LFun_continuous_locChar
import Theorems.hex_ff.hex_0b.Thm_GlobalTheory_LFun_finAdEquiv_tmul
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_48.hex_75.Thm_GlobalTheory_Mem_Chr_Determ_continuous_localIdele
import Theorems.hex_ba.hex_ec.Thm_GlobalTheory_Mem_Chr_Determ_denseRange_atFin
import Theorems.hex_73.hex_df.Thm_GlobalTheory_PlaceIdem_exists_isPlIdem
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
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
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif unif_spec aboveF upF)
open Neutral.B1 (finiteSingle localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Links Formalism.L2.JoinChr
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {c : (AE D)ˣ →* Circle}
variable {χ : HChar D.host.E}
set_option maxHeartbeats 800000
namespace GlobalTheory.LFun
theorem _root_.solution (h : ChrEq c χ) (w : HeightOneSpectrum (𝓞 D.host.E)) : locChar c w = χ.loc w := by
  obtain ⟨e, he, h0, h1, h2⟩ := GlobalTheory.PlaceIdem.exists_isPlIdem D (finAdEquiv D.host.F D.host.E)
    (fun x => (toFinAd_tmul 1 x).trans (by rw [map_one, one_mul])) mem_int_iff (fun a k P n ha => by
      rw [finAdEquiv_tmul, map_one, mul_one, ← complMap_algebraMap (rfl : P.under (𝓞 D.host.F) = _), ← map_sub]
      exact GlobalTheory.AdeleBaseChange.locMap_valued P n _ ha) w
  have key : ∀ k : D.host.Eˣ, locU he.1 k = locIdele D.host.F w (atFin w k) := fun k => by
    refine eq_locIdele ?_ (FiniteAdeleRing.ext _ fun P => ?_)
    · change infPart D (1 + e * (incA D k - 1)) = 1
      rw [RingHom.map_add, RingHom.map_mul, h0, zero_mul, add_zero, RingHom.map_one]
    · have e1 : finAdEquiv D.host.F D.host.E (finPart D (incA D k)) = algebraMap D.host.E _ (k : D.host.E) :=
        (toFinAd_tmul 1 (k : D.host.E)).trans (by rw [map_one, one_mul])
      change finAdEquiv D.host.F D.host.E (finPart D (1 + e * (incA D k - 1))) P =
        Neutral.B1.finiteSingle D.host.E w (algebraMap D.host.E _ (k : D.host.E)) P
      rw [RingHom.map_add, RingHom.map_mul, RingHom.map_sub, RingHom.map_one, RingEquiv.map_add, RingEquiv.map_mul,
        RingEquiv.map_sub, RingEquiv.map_one, e1]
      change 1 + finAdEquiv D.host.F D.host.E (finPart D e) P * (algebraMap D.host.E _ (k : D.host.E) - 1) = _
      by_cases hP : P = w
      · subst hP
        rw [h1, finSingle_self, one_mul, add_sub_cancel]
      · rw [h2 P hP, finSingle_ne hP, zero_mul, add_zero]
  refine MonoidHom.ext fun x => Units.ext (congrFun ((GlobalTheory.Mem.Chr.Determ.denseRange_atFin w).equalizer
    (continuous_locChar h.1.1 w)
    (Units.continuous_val.comp (χ.2.1.comp (GlobalTheory.Mem.Chr.Determ.continuous_localIdele w))) (funext fun k => ?_)) x)
  have := h.2 w e he k (locU he.1 k) rfl
  rw [key] at this
  exact this
end GlobalTheory.LFun
