-- Prove2me | solution 1 for GlobalTheory.T.adele_ring_infinite_finite_split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T07:48:32.437009+00:00
-- url     : https://prove2.me/submissions/3dbfe9c9-9290-4337-aeda-e26d138f5037

import Mathlib
import Definitions.hex_69.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleRingInfiniteFiniteSplit
import Mathlib
import Definitions.hex_51.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombineApply
import Definitions.hex_ed.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdeleRingInfiniteFiniteSplitStatement
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b2.hex_b8.Thm_GlobalTheory_ArchFinSplit_exists_cm_adele_split
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Matrix TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Base F E), IsCMExt F E σ → ∃ Φ : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E ≃+* (InfinitePlace F → ℂ) × (E ⊗[F] Formalism.MainNotions.S.Af F), (∀ x : E, Φ (inclR (F := F) (AF F) x) = (fun w => (B.emb w).1 x, Formalism.UG.inclE (F := F) (Formalism.MainNotions.S.Af F) x)) ∧ (∀ z w, (Φ z).1 w = GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.piInf (B.emb w) z) ∧ (∀ z, Φ (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.cA σ z) = (fun w => star ((Φ z).1 w), Formalism.UG.sigR σ (Formalism.MainNotions.S.Af F) (Φ z).2)) ∧ (∀ (u : AF F) z, GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F u = 0 → (Φ z).2 = 0 → u • z = 0) ∧ (∀ (u : AF F) z, u.2 = 0 → (Φ z).1 = 0 → u • z = 0) ∧ Continuous (fun c : InfinitePlace F → ℂ => Φ.symm (c, 0)) ∧ ∀ U ∈ nhds (0 : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.AE F E), ∃ N : ℕ, 1 ≤ N ∧ ∀ y ∈ Formalism.MainNotions.S.IntAf F E, Φ.symm (0, (N : E ⊗[F] Formalism.MainNotions.S.Af F) * y) ∈ U := by
  first | exact @GlobalTheory.ArchFinSplit.exists_cm_adele_split | exact GlobalTheory.ArchFinSplit.exists_cm_adele_split | (intros; apply GlobalTheory.ArchFinSplit.exists_cm_adele_split <;> assumption)
end _root_.GlobalTheory.T
