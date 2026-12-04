-- Prove2me | solution 1 for GlobalTheory.Mem.AnisoQuotient.exists_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:24:15.179495+00:00
-- url     : https://prove2.me/submissions/8c4222d9-8ff3-4c13-9bc7-52a4885de98c

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_47.hex_66.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteClassSetHermitianUnitaryOpenLevel
import Definitions.hex_60.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsBoundedUnitary
import Theorems.hex_14.hex_9e.Thm_GlobalTheory_Mem_AnisoQuotient_exists_compact_mul
import Theorems.hex_3c.hex_99.Thm_GlobalTheory_Mem_AnisoQuotient_mt_mul_rat
import Theorems.hex_15.hex_5d.Thm_GlobalTheory_Mem_AnisoQuotient_exists_finite_part
import Theorems.hex_7d.hex_c4.Thm_GlobalTheory_Mem_AnisoQuotient_exists_real_part
import Theorems.hex_10.hex_95.Thm_GlobalTheory_AdeleCocompact_exists_compact_adele
import Theorems.hex_be.hex_6e.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_adeleRing_numberField
import Theorems.hex_f1.hex_85.Thm_GlobalTheory_DefiniteQuotient_gram_hermND
import Theorems.hex_3a.hex_10.Thm_GlobalTheory_Mem_ClassFinite_exists_compact_of_entries
import Theorems.hex_52.hex_e5.Thm_GlobalTheory_Member_exists_isInfFam_family
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_16.hex_2d.Thm_GlobalTheory_StabCompact_exists_compact_adele
import Theorems.hex_04.hex_cd.Thm_GlobalTheory_StabCompact_exists_compact_of_entries
import Theorems.hex_ce.hex_a6.Thm_GlobalTheory_VolHeckeCompare_exists_finite_part


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.AnisoQuotient
namespace GlobalTheory.Mem.AnisoQuotient
theorem _root_.solution : ∀ (D : D7) (V : HSp D), IsAniso V → ∃ K : Set (GA D V), IsCompact K ∧ ∀ g, ∃ γ ∈ GQ V, ∃ k ∈ K, g = γ * k := by
  intro D V hV
  obtain ⟨θ, hθ⟩ := GlobalTheory.Member.exists_isInfFam_family D
  haveI : IsModuleTopology (AF D.host.F) (AE D) := ⟨rfl⟩
  haveI : Module.Finite D.host.F D.host.E := Module.Finite.of_restrictScalars_finite ℚ _ _
  haveI : IsTopologicalRing (AE D) := IsModuleTopology.isTopologicalRing (AF D.host.F) _
  haveI : IsTopologicalGroup (GA D V) := inferInstanceAs (IsTopologicalGroup (HR (AF D.host.F) D.sp.cm.sig V.gram))
  haveI := GlobalTheory.AdelicUnitaryTop.t2Space_adeleRing_numberField D.host.F
  obtain ⟨C₁, hC₁, H₁⟩ := exists_finite_part D V
  obtain ⟨R, 𝓒, h𝓒, H₂⟩ := exists_real_part D V hV hθ
  obtain ⟨C₂, hC₂, hCe₂⟩ := GlobalTheory.StabCompact.exists_compact_adele D θ hθ R C₁ hC₁
  obtain ⟨C₃, hC₃, hCe₃⟩ := exists_compact_mul ((hC₂.insert 0).insert 1) (h𝓒.image fun M => M.map (incA D))
  obtain ⟨K, hK, hKe⟩ := GlobalTheory.StabCompact.exists_compact_of_entries (AF D.host.F) D.sp.cm.sig V.gram
    (GlobalTheory.DefiniteQuotient.gram_hermND V).2 C₃ hC₃
  refine ⟨K⁻¹, hK.inv, fun g => ?_⟩
  obtain ⟨γ, hγ, h₁⟩ := H₁ g⁻¹
  obtain ⟨u, hu, B, M, hM, hum, hBi, hBR⟩ := H₂ (g⁻¹ * γ)
  refine ⟨γ * u, mul_mem hγ hu, (g⁻¹ * γ * u)⁻¹, Set.inv_mem_inv.2 (hKe _ fun a b => ?_), by group⟩
  change mt V (g⁻¹ * γ * u) a b ∈ C₃
  rw [mt_mul_rat V _ _ hum]
  refine hCe₃ _ ⟨M, hM, rfl⟩ _ _ (fun a b => Or.inr (Or.inr (hCe₂ _ (h₁ B hBi a b) (hBR a b)))) (fun a b => ?_) a b
  rw [Matrix.one_apply]
  split_ifs
  exacts [Or.inl rfl, Or.inr (Or.inl rfl)]
end GlobalTheory.Mem.AnisoQuotient
