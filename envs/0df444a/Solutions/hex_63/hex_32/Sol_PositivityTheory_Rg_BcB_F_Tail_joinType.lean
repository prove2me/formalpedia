-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Tail.joinType
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:35:25.726056+00:00
-- url     : https://prove2.me/submissions/36428a21-349a-4b57-ad60-a7fd99e7f81c

import Definitions.hex_0d.hex_36.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_JoinType
import Definitions.hex_73.hex_01.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_MemLeafListOfAllLeaves
import Theorems.hex_45.hex_4b.Thm_PositivityTheory_Rg_BcB_F_Tail_mem_parts_of_treeParts
import Theorems.hex_5f.hex_07.Thm_PositivityTheory_Rg_BcB_F_Tail_hasKType_twist
import Theorems.hex_ae.hex_81.Thm_PositivityTheory_Rg_BcB_F_Tail_HasKType_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_53.hex_7c.Thm_Formalism_L2_Col_MapsI_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b7.hex_80.Thm_Formalism_MainNotions_GL3Theta_TwistedThetaTheorem_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_b4.hex_9d.Thm_GlobalTheory_HeckeParts_CentralRel_key
import Theorems.hex_b6.hex_55.Thm_GlobalTheory_HilbertRecip_Over_mono
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_1d.hex_20.Thm_GlobalTheory_QNorm_admitted_mono
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcB.One PositivityTheory.Rg.BcB.F.F5
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcB.F.RS PositivityTheory.Rg.BcN.F2
set_option synthInstance.maxHeartbeats 200000
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.Tail
namespace PositivityTheory.Rg.BcB.F.Tail
theorem _root_.solution : JoinType := by
  intro E _ _ _ n μ Ω hΩ
  have : ∀ M, Finite (Ω M) := fun M => (hΩ M).1.to_subtype
  let W : ∀ N : ℕ, Submodule ℂ (Kinf E N → ℂ) := fun N =>
    ⨆ p : Ω N × Fin (n + 1), (p.1 : Submodule ℂ (Kinf E N → ℂ)).map (mulK N (μ ^ (p.2 : ℕ)))
  have hle : ∀ (N k : ℕ) (W' : Submodule ℂ (Kinf E N → ℂ)), W' ∈ Ω N → k ≤ n → W'.map (mulK N (μ ^ k)) ≤ W N :=
    fun N k W' hW' hk => le_iSup (fun p : Ω N × Fin (n + 1) => (p.1 : Submodule ℂ (Kinf E N → ℂ)).map
      (mulK N (μ ^ (p.2 : ℕ)))) (⟨W', hW'⟩, ⟨k, Nat.lt_succ_of_le hk⟩)
  refine ⟨W, fun N => ?_, ?_⟩
  · have : ∀ p : Ω N × Fin (n + 1), FiniteDimensional ℂ
        ((p.1 : Submodule ℂ (Kinf E N → ℂ)).map (mulK N (μ ^ (p.2 : ℕ)))) := fun p => by
      have := (hΩ N).2 _ p.1.2
      infer_instance
    infer_instance
  intro a b hab s₁ s₂ Pa Pb D hc h₁ h₂ i
  have key : ∀ (k : ℕ), k ≤ n → ∀ x : Σ M : ℕ, Submodule ℂ (Sm E M),
      (0 < x.1 ∧ (x.1 = 0 ∨ ∃ K', ∃ W' ∈ Ω x.1, HasType K' W' x.2)) →
      HasKType (W (twPart (μ ^ k) x).1) (twPart (μ ^ k) x).2 := by
    rintro k hk ⟨M, V⟩ ⟨hM, h0 | ⟨K', W', hW', hT⟩⟩
    · exact absurd h0 (Nat.pos_iff_ne_zero.1 hM)
    · exact HasKType.mono (hle M k W' hW' hk) (hasKType_twist (μ ^ k) hT)
  have hmem : (⟨D.N i, D.V i⟩ : Σ M : ℕ, Submodule ℂ (Sm E M)) ∈ parts D :=
    List.mem_ofFn.2 ⟨i, rfl⟩
  have hj := hc.join
  unfold IsJoin at hj
  rw [hj, List.mem_append, List.mem_map, List.mem_map] at hmem
  rcases hmem with ⟨x, hx, e⟩ | ⟨x, hx, e⟩
  · have := key b (by omega) x (mem_parts_of_treeParts hc.t₁ h₁ x hx)
    rw [e] at this
    exact this
  · have := key a (by omega) x (mem_parts_of_treeParts hc.t₂ h₂ x hx)
    rw [e] at this
    exact this
end PositivityTheory.Rg.BcB.F.Tail
