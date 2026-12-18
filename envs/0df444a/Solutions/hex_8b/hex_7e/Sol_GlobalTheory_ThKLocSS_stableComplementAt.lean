-- Prove2me | solution 1 for GlobalTheory.ThKLocSS.stableComplementAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T05:18:01.56701+00:00
-- url     : https://prove2.me/submissions/4025b2ec-180a-4504-a462-ac898a4d57eb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_c8.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeSocleOverOfSimple
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementInSocleStatement
import Definitions.hex_47.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingLocalStatement
import Definitions.hex_f1.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingGlobalStatement
import Definitions.hex_1a.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingArchimedeanStatement
import Definitions.hex_be.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxThetaVanishingFiniteStatement
import Definitions.hex_42.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalThetaPolynomialData
import Theorems.hex_74.hex_6c.Thm_Formalism_FourierDecayAlt_P_MAx2_R2_hT
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_5d.hex_a0.Thm_GlobalTheory_AmpleLocal_IsLoc_le
import Theorems.hex_09.hex_86.Thm_GlobalTheory_Doubling_HasIwasawa_fin
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_2e.hex_33.Thm_GlobalTheory_RingIface_X_le
import Theorems.hex_47.hex_a9.Thm_GlobalTheory_RowPar_LocWIndep_at
import Theorems.hex_b8.hex_48.Thm_GlobalTheory_T_max_theta_vanishing_finite
import Theorems.hex_c4.hex_70.Thm_GlobalTheory_T_max_theta_vanishing_local
import Theorems.hex_99.hex_1e.Thm_GlobalTheory_T_om_finPlace_mem_socleOver_polData
import Theorems.hex_dd.hex_b3.Thm_GlobalTheory_T_om_kInf_mem_socleOver_polData
import Theorems.hex_59.hex_a8.Thm_GlobalTheory_T_stable_complement_in_socle
import Theorems.hex_d0.hex_27.Thm_GlobalTheory_ThKLocSS_le_socleOver
import Theorems.hex_07.hex_b6.Thm_GlobalTheory_ThKLocSS_le_socleOver_of_simple
import Theorems.hex_51.hex_3b.Thm_GlobalTheory_ThKLocSS_opStable_opsAt_iff
import Theorems.hex_20.hex_f4.Thm_GlobalTheory_ThKLocSS_socleOver_le
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_ThKPolStab_stab


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ThKLocSS
namespace GlobalTheory.ThKLocSS
theorem _root_.solution : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E) (a a' : ℕ) (G : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Geo σ a a') (X : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Chars F E) (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V G.W) (om' : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ G.V' G.W), GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.IsTriple B G X om om' → ∀ N, GlobalTheory.ThetaFac.IsMaxTh B om (GlobalTheory.ThK.PolData B G.M) N → (∀ Ψ ∈ GlobalTheory.ThK.PolData B G.M, G.M.I om Ψ = 0 → Ψ ∈ N) → ∀ (v : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Pl F) (P : Submodule ℂ (GlobalTheory.ThK.Fn F a (a + a'))), N ≤ P → P ≤ GlobalTheory.ThK.PolData B G.M → (∀ h ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ G.W (GlobalTheory.AdelicU.evFin F v), ∀ Φ ∈ P, om (1, h) Φ ∈ P) → ∃ C : Submodule ℂ (GlobalTheory.ThK.Fn F a (a + a')), C ≤ GlobalTheory.ThK.PolData B G.M ∧ (∀ h ∈ GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.UAt σ G.W (GlobalTheory.AdelicU.evFin F v), ∀ Φ ∈ C, om (1, h) Φ ∈ C) ∧ P ⊔ C = GlobalTheory.ThK.PolData B G.M ∧ P ⊓ C = N := by
  intro hKP F E _ _ _ _ _ σ B a a' G X om om' hT N hN hker v P hNP hPD hP
  set D := GlobalTheory.ThK.PolData B G.M with hD
  set T := GlobalTheory.ThKLocSS.opsAt om v with hTdef
  have hND : N ≤ D := hN.le
  have hWS : GlobalTheory.ThetaFac.WStable B om D (GlobalTheory.ThKLocSS.socleOver T N D) :=
    ⟨GlobalTheory.T.om_finPlace_mem_socleOver_polData hKP F E σ B a a' G X om om' hT N hN hker v,
     GlobalTheory.T.max_theta_vanishing_finite hKP F E σ B a a' G X om om' hT N hN hker v,
     GlobalTheory.T.om_kInf_mem_socleOver_polData hKP F E σ B a a' G X om om' hT N hN hker v⟩
  have hsoc : GlobalTheory.ThKLocSS.socleOver T N D = D := by
    rcases hN.max _ (GlobalTheory.ThKLocSS.le_socleOver T N D) (GlobalTheory.ThKLocSS.socleOver_le T hND) hWS with h | h
    · exfalso
      obtain ⟨S, hSD, hS⟩ := GlobalTheory.T.max_theta_vanishing_local hKP F E σ B a a' G X om om' hT N hN hker v
      have := GlobalTheory.ThKLocSS.le_socleOver_of_simple T hSD hS
      rw [h] at this
      exact lt_irrefl _ (lt_of_lt_of_le hS.1 this)
    · exact h
  have hNs : GlobalTheory.ThKLocSS.OpStable T N := (GlobalTheory.ThKLocSS.opStable_opsAt_iff om v N).2 (hN.stab.fin v)
  have hPs : GlobalTheory.ThKLocSS.OpStable T P := (GlobalTheory.ThKLocSS.opStable_opsAt_iff om v P).2 hP
  obtain ⟨C, hCD, hCs, hsup, hinf⟩ := GlobalTheory.T.stable_complement_in_socle _ T N D P hND hNs hsoc hNP hPD hPs
  exact ⟨C, hCD, (GlobalTheory.ThKLocSS.opStable_opsAt_iff om v C).1 hCs, hsup, hinf⟩
end GlobalTheory.ThKLocSS
