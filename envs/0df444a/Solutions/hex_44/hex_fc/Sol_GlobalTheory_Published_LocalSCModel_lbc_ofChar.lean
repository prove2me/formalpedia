-- Prove2me | solution 1 for GlobalTheory.Published.LocalSCModel.lbc_ofChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:17:49.124869+00:00
-- url     : https://prove2.me/submissions/a5c86298-0076-48dc-984c-0871b3f58ce3

import Mathlib
import Definitions.hex_f0.hex_77.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ArthurClozelLocalSC_e3bf950f2ef3bca3
import Definitions.hex_9e.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LbcOfCharOne
import Definitions.hex_6d.hex_84.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NcardPrimesOverThreeZ
import Definitions.hex_13.hex_b0.Def_GroundTheory_GlobalFields_CompletionAtPlace_Galois
import Definitions.hex_56.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdicCompletionTraceNormContinuous
import Definitions.hex_c7.hex_22.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsSmallStable
import Definitions.hex_e6.hex_ed.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LocalCyclic_8da670892b0dac9c
import Theorems.hex_be.hex_e1.Thm_GlobalTheory_Published_LocalSCModel_liesOver
import Theorems.hex_7f.hex_64.Thm_GlobalTheory_Published_LocalSCModel_local_cyclic
import Theorems.hex_f5.hex_07.Thm_Formalism_L2_Pj_MuVal_norm
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_28.hex_ec.Thm_GlobalTheory_LBC_Model_isLBC_det
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_86.hex_de.Thm_GlobalTheory_adicCompletion_trace_norm_continuous
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.FunExt
open scoped Pointwise
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.Published GlobalTheory.Published.LocalSCModel
variable {K L : Type} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  {v : HeightOneSpectrum (𝓞 K)} {u : HeightOneSpectrum (𝓞 L)}
namespace GlobalTheory.Published.LocalSCModel
theorem _root_.solution (h : CycAt v u) (χ : (v.adicCompletion K)ˣ →* ℂˣ) (hχ : IsSmoothChar χ) :
    ∃ (N : (u.adicCompletion L)ˣ →* (v.adicCompletion K)ˣ) (hN : IsSmoothChar (χ.comp N)),
      lbc K L v u (IrrGL.ofChar χ hχ) (IrrGL.ofChar (χ.comp N) hN) := by
  have := liesOver h
  let f := GroundTheory.Global.adicCompletionMap v u
  have hf : Continuous f := GroundTheory.Global.continuous_adicCompletionMap v u
  have hK := GroundTheory.Global.adicCompletionMap_algebraMap v u
  letI : Algebra (v.adicCompletion K) (u.adicCompletion L) := f.toAlgebra
  obtain ⟨hG, hd⟩ := local_cyclic h f hf hK
  have hp := h.2.1.one_lt
  have hfd : FiniteDimensional (v.adicCompletion K) (u.adicCompletion L) := Module.finite_of_finrank_pos (by omega)
  have hc := (GlobalTheory.adicCompletion_trace_norm_continuous K L v u f hf hfd).2
  have hN : IsSmoothChar (χ.comp (Units.map (Algebra.norm (v.adicCompletion K) : u.adicCompletion L →* v.adicCompletion K))) := by
    unfold IsSmoothChar at hχ ⊢
    rw [← MonoidHom.comap_ker]
    exact hχ.preimage (Continuous.units_map _ hc)
  refine ⟨_, hN, f, hf, hK, fun s hs => ⟨1, _, _, rfl, rfl, ?_⟩⟩
  have : Fact (Module.finrank K L).Prime := ⟨h.2.1⟩
  exact GlobalTheory.LBC.Model.isLBC_det (fun t => mem_zpowers_of_prime_card (p := Module.finrank K L)
    (by rw [IsGalois.card_aut_eq_finrank, hd]) hs) 1 hχ hN
end GlobalTheory.Published.LocalSCModel
