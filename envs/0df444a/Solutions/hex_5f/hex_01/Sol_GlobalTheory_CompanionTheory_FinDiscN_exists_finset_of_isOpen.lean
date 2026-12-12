-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FinDiscN.exists_finset_of_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-12T07:16:44.695811+00:00
-- url     : https://prove2.me/submissions/9e5e775c-a9d6-48d5-948b-2ac5e094aa72

import Mathlib
import Definitions.hex_57.hex_15.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_FiniteDiscreteFamilies_FinCut
import Definitions.hex_86.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdmissibleDiscreteSpaces
import Definitions.hex_b2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DiscreteAutomorphicRepGLExistsLocalComponent
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
import Definitions.hex_a5.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryDivisorDualLabel
import Definitions.hex_2d.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiscreteSpectrum
import Theorems.hex_ef.hex_94.Thm_GlobalTheory_CompanionTheory_FinDiscN_mem_glSub_iff
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_71.hex_06.Thm_GlobalTheory_AdeleCocompact_isCompact_integral
import Theorems.hex_bf.hex_39.Thm_GlobalTheory_CuspRep_LocEx_continuous_map_pLoc
import Theorems.hex_63.hex_70.Thm_GlobalTheory_CuspRep_LocSph_gl_ext
import Theorems.hex_81.hex_49.Thm_GlobalTheory_CuspRep_LocUniq_gl_ext
import Theorems.hex_51.hex_17.Thm_GlobalTheory_FunObj_SquareTriple_of_forall
import Theorems.hex_d7.hex_30.Thm_GlobalTheory_GLIntegral_isCompact_glSub
import Theorems.hex_d7.hex_ac.Thm_GlobalTheory_GrowthComplete_IsCauchy_map
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_7a.hex_f9.Thm_GlobalTheory_SqZero_IsAway_mem_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c4.hex_d4.Thm_GlobalTheory_StepData_Level_mem_map
import Theorems.hex_70.hex_c1.Thm_GlobalTheory_UnitarySplit_gl_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC
open PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.One PositivityTheory.Rg.Rs
open GlobalTheory.CuspRep.LocEx GlobalTheory.DiscLocEx GlobalTheory.Published
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinDiscN
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.CompanionTheory.FinDiscN
theorem _root_.solution (L : Set (GL (Fin n) (Af E))) (hL : IsOpen L) (h1 : 1 ∈ L) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 E)), ∀ k : GL (Fin n) (Af E),
      (∀ v, GeneralLinearGroup.map (pLoc E v) k ∈ GlobalTheory.LFun.KGL v n) →
      (∀ w ∈ T, GeneralLinearGroup.map (pLoc E w) k = 1) → k ∈ L := by
  by_contra h
  push Not at h
  choose k hk1 hk2 hk3 using h
  haveI : T2Space (FiniteAdeleRing (𝓞 E) E) :=
    inferInstanceAs (T2Space (RestrictedProduct (fun v : HeightOneSpectrum (𝓞 E) => v.adicCompletion E)
      (fun v => (v.adicCompletionIntegers E : Set (v.adicCompletion E))) Filter.cofinite))
  have hU : IsCompact (GlobalTheory.GLIntegral.glSub (ι := Fin n) (GlobalTheory.GLIntegral.intSubring E) : Set (GL (Fin n) (Af E))) :=
    GlobalTheory.GLIntegral.isCompact_glSub _ (GlobalTheory.AdeleCocompact.isCompact_integral E)
  obtain ⟨c, -, hc⟩ := hU.exists_mapClusterPt (f := Filter.atTop) (u := k)
    (Filter.le_principal_iff.2 (Filter.mem_map.2 (Filter.Eventually.of_forall fun T => (mem_glSub_iff _).2 (hk1 T))))
  have hc1 : c = 1 := GlobalTheory.CuspRep.LocUniq.gl_ext fun v => by
    rw [map_one]
    by_contra hne
    have hs : (GeneralLinearGroup.map (pLoc E v) : GL (Fin n) (Af E) → _) ⁻¹' {1}ᶜ ∈ nhds c :=
      (isOpen_compl_singleton.preimage (continuous_map_pLoc v)).mem_nhds hne
    obtain ⟨T, hT, hT2⟩ := ((hc.frequently hs).and_eventually (Filter.eventually_ge_atTop {v})).exists
    exact hT (hk2 T v (hT2 (Finset.mem_singleton_self v)))
  subst hc1
  obtain ⟨T, hT⟩ := (hc.frequently (hL.mem_nhds h1)).exists
  exact hk3 T hT
end GlobalTheory.CompanionTheory.FinDiscN
