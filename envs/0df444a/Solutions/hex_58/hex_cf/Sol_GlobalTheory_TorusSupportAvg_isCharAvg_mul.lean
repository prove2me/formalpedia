-- Prove2me | solution 1 for GlobalTheory.TorusSupportAvg.isCharAvg_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:54:34.450804+00:00
-- url     : https://prove2.me/submissions/068cdecd-e373-4b5e-9d9b-b232a08de5a2

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_24.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergPreservesSchwartzB
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverage
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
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
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.TorusSupportAvg
variable {K V Ω : Type} [AddCommGroup K] [AddCommGroup V]
namespace GlobalTheory.TorusSupportAvg
theorem _root_.solution {ψ : AddChar K ℂ} {G : V →+ (Ω → K)} {h₁ h₂ : Ω → ℂ}
    (h1 : IsCharAvg ψ G h₁) (h2 : IsCharAvg ψ G h₂) : IsCharAvg ψ G (h₁ * h₂) := by
  obtain ⟨N₁, a₁, w₁, hs₁, hv₁⟩ := h1
  obtain ⟨N₂, a₂, w₂, hs₂, hv₂⟩ := h2
  refine ⟨N₁ * N₂, fun m => a₁ (finProdFinEquiv.symm m).1 * a₂ (finProdFinEquiv.symm m).2,
    fun m => w₁ (finProdFinEquiv.symm m).1 + w₂ (finProdFinEquiv.symm m).2, ?_, ?_⟩
  · rw [finProdFinEquiv.symm.sum_comp (fun p => a₁ p.1 * a₂ p.2), Fintype.sum_prod_type,
      ← Finset.sum_mul_sum, hs₁, hs₂, one_mul]
  · intro Y
    rw [finProdFinEquiv.symm.sum_comp (fun p => a₁ p.1 * a₂ p.2 * ψ (G (w₁ p.1 + w₂ p.2) Y)),
      Fintype.sum_prod_type, Pi.mul_apply, ← hv₁, ← hv₂, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [map_add, Pi.add_apply, AddChar.map_add_eq_mul]
    ring
end GlobalTheory.TorusSupportAvg
