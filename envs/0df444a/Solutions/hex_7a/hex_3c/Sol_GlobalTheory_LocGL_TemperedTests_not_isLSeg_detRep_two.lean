-- Prove2me | solution 1 for GlobalTheory.LocGL.TemperedTests.not_isLSeg_detRep_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:27:52.098622+00:00
-- url     : https://prove2.me/submissions/3c762505-2bf2-441d-b8cb-694a3315f2ca

import Mathlib
import Definitions.hex_02.hex_fe.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__IsTemperedGLOfIsUnitaryLSeg_b0b08df836882280
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Definitions.hex_c8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsEquivDetCharacterOfIrreducibleRankLeOne
import Definitions.hex_e3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsUnitaryOfIsCsd
import Definitions.hex_cd.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__NotIsComplementaryProductAbsPow_fc185338c5a132da
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_8a.hex_a2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisGeometry__NotIsTemperedGLDetRepTwo_09eadfe22f830d76
import Theorems.hex_84.hex_3d.Thm_GlobalTheory_LocGL_TemperedTests_exists_eq_ofChar
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c3.hex_70.Thm_Formalism_HC_HostRaw_ActsAs_unique
import Theorems.hex_81.hex_cb.Thm_Formalism_L2_Host_ActsAs_unique
import Theorems.hex_77.hex_b2.Thm_GlobalTheory_CMVal_ExpAt_unique
import Theorems.hex_c8.hex_b5.Thm_GlobalTheory_CMVal_IsHeckeL_unique
import Theorems.hex_bf.hex_2a.Thm_GlobalTheory_CMVal_IsLatSum_unique
import Theorems.hex_f3.hex_1c.Thm_GlobalTheory_CMVal_IsToricSum_unique
import Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CuspRep_CG_HasSat_unique
import Theorems.hex_a3.hex_2c.Thm_GlobalTheory_LFun_HasSatGL_unique
import Theorems.hex_f6.hex_57.Thm_GlobalTheory_LFun_IsCont_unique
import Theorems.hex_25.hex_08.Thm_GlobalTheory_LFun_IsSatVecGL_unique
import Theorems.hex_a1.hex_9e.Thm_GlobalTheory_LGrp_HasGJValue_unique
import Theorems.hex_d3.hex_30.Thm_GlobalTheory_LGrp_HasGJ_unique
import Theorems.hex_52.hex_17.Thm_GlobalTheory_LocGL_IsCosocle_unique
import Theorems.hex_06.hex_33.Thm_GlobalTheory_LocGL_IsLSeg_deg_eq
import Theorems.hex_1d.hex_75.Thm_GlobalTheory_LocGL_IsLSeg_unique
import Theorems.hex_0c.hex_4f.Thm_GlobalTheory_LocGL_IsSocle_unique
import Theorems.hex_b1.hex_0f.Thm_GlobalTheory_LocGL_IsZSeg_deg_eq
import Theorems.hex_ac.hex_e8.Thm_GlobalTheory_LocGL_IsZSeg_unique
import Theorems.hex_80.hex_1d.Thm_GlobalTheory_LocGL_exists_isLSeg_two
import Theorems.hex_89.hex_6a.Thm_GlobalTheory_LocGL_single_spec
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_56.hex_cb.Thm_GlobalTheory_SmGL_Segment_ext_first
import Theorems.hex_6b.hex_81.Thm_GlobalTheory_SmGL_not_isCuspidal_detRep_two
import Theorems.hex_4e.hex_57.Thm_GlobalTheory_WeilM_IsTilde_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.TemperedTests
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.GenericUnitary Matrix
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.LocGL.TemperedTests
theorem _root_.solution (η : kˣ →* ℂˣ) (Δ : Segment k) : ¬ IsLSeg Δ (detRep (Fin 2) η) := fun h => by
  have hd : Δ.len * Δ.d = 2 := h.deg_eq
  have h1 := Δ.len_pos
  have h2 := Δ.d_pos
  have hl : Δ.len ≤ 2 := by nlinarith
  have key : ∀ (ρ : IrrGL k) (hρ : ρ.IsCusp), ρ.1 = 2 → ¬ IsLSeg (.single ρ hρ) (detRep (Fin 2) η) := by
    rintro ⟨n, c⟩ hρ hn h
    obtain rfl : n = 2 := hn
    obtain ⟨e⟩ := (single_spec hρ).2.1.unique h
    exact not_isCuspidal_detRep_two η (isCuspidal_of_equiv e.symm hρ.2)
  rcases (by omega : Δ.len = 1 ∨ Δ.len = 2) with e | e
  · have e2 : Δ = .single Δ.first Δ.isCusp_first := Segment.ext_first rfl e
    exact key _ Δ.isCusp_first (by change Δ.d = 2; rw [e] at hd; omega) (e2 ▸ h)
  · obtain ⟨θ, hθ, e3⟩ := exists_eq_ofChar Δ.first (by change Δ.d = 1; rw [e] at hd; omega)
    have e2 : Δ = Segment.ofChar θ hθ 2 two_pos := Segment.ext_first e3 e
    obtain ⟨V, _, _, π, h3, h4⟩ := exists_isLSeg_two hθ
    obtain ⟨φ⟩ := (e2 ▸ h : IsLSeg (Segment.ofChar θ hθ 2 two_pos) (detRep (Fin 2) η)).unique h3
    exact (h4 _).false φ
end GlobalTheory.LocGL.TemperedTests
