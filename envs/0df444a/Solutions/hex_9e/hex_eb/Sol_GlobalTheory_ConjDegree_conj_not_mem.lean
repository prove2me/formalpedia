-- Prove2me | solution 1 for GlobalTheory.ConjDegree.conj_not_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:21.257272+00:00
-- url     : https://prove2.me/submissions/99fe4270-e909-48fc-94ae-095c93b86124

import Mathlib
import Definitions.hex_e8.hex_de.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_LtChar
import Definitions.hex_1e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjCongr
import Definitions.hex_15.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemFilPIffEvPt
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDvdNorm
import Definitions.hex_75.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugatePeriodMemFiltrationZero
import Definitions.hex_9b.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdDegreeOfNotMemFilTwo
import Definitions.hex_ab.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodRingEmbeddingProperties
import Definitions.hex_ca.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LtSeriesCoeffEqZero
import Definitions.hex_2e.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EvaluationPowerSeriesShift
import Definitions.hex_a5.hex_15.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodRingNoZeroDivisors
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PeriodTensorMapInjective
import Definitions.hex_fe.hex_24.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiedTensorInj
import Definitions.hex_f1.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffEqZeroOfStable
import Definitions.hex_c1.hex_58.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FontaineFormalismOfRegular
import Definitions.hex_0f.hex_79.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FrobeniusEigenFilOneIsUnitExactDegree
import Definitions.hex_29.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FontaineTIsUnitBcrisAndUniformizerBdRPlus
import Definitions.hex_6b.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalPeriodRingsDataUnramifiedLaws
import Definitions.hex_1d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodConjugateNotMemFiltrationOne
import Theorems.hex_f1.hex_bd.Thm_GlobalTheory_ConjDegree_om_mem
import Theorems.hex_25.hex_8b.Thm_GlobalTheory_ConjDegree_uj_mem
import Theorems.hex_cb.hex_e7.Thm_GlobalTheory_ConjDegree_norm_mem_two
import Theorems.hex_15.hex_f9.Thm_GlobalTheory_ConjDegree_norm_mem_one
import Theorems.hex_5f.hex_2e.Thm_GlobalTheory_ConjDegree_prod_not_mem_two
import Theorems.hex_4a.hex_0a.Thm_GlobalTheory_ConjDegree_conj_add
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_88.hex_38.Thm_GlobalTheory_AcrisK_exists_pow_mul
import Theorems.hex_e6.hex_24.Thm_GlobalTheory_AcrisK_frobB_toB
import Theorems.hex_bc.hex_e2.Thm_GlobalTheory_ConjPeriod_conj_inK
import Theorems.hex_3e.hex_14.Thm_GlobalTheory_ConjPeriod_conj_mem_Fil_zero
import Theorems.hex_0a.hex_00.Thm_GlobalTheory_MemLoc_InvCris_mem_range
import Theorems.hex_dc.hex_12.Thm_GlobalTheory_MemLoc_TFil_isUnit_l
import Theorems.hex_b4.hex_b5.Thm_GlobalTheory_RingBasics_isUnit_l
import Theorems.hex_bf.hex_88.Thm_GlobalTheory_prod_degree_of_not_mem_Fil_two
import Theorems.hex_19.hex_3c.Thm_PrimeIsUnit_Bridge_RingBasics_isUnit_l


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.PMC GlobalTheory.AinfK GlobalTheory.AcrisK GlobalTheory.BKReal GlobalTheory.ConjPeriod
open GlobalTheory.MemLoc GlobalTheory.ConjNorm Formalism.BasicNotions.Examples₂.LB GroundTheory.LocalField.FormalGroup
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.ConjDegree
variable {l : ℕ} [hl : Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
variable (T : LocTied l P AI) (K : FinExt l)
namespace GlobalTheory.ConjDegree
theorem _root_.solution {π : ↥(OL K)} (hπ : Irreducible π) (t : BK K) (h0 : t ≠ 0)
    (hφ : frobB K t = inK K (π : ↥K.1) * t) (h1 : conj T K 0 K.1.val (compat_zero T K) t ∈ (P.PD K).Fil 1)
    (j : ℕ) (s : ↥K.1 →ₐ[ℚ_[l]] Om l) (h : Compat T K j s) (hs : s ≠ K.1.val) :
    conj T K j s h t ∉ (P.PD K).Fil 1 := by
  obtain ⟨D, z, hz⟩ := exists_pow_mul t
  have hz0 : z ≠ 0 := fun e => h0 (((isUnit_l K).pow D).mul_right_eq_zero.1 (by rw [hz, e, map_zero]))
  have hφz : frobC K z = inI K π * z := toB_injective K (by
    rw [← frobB_toB, map_mul, ← hz, map_mul, map_pow, map_natCast, hφ, ← inK_oK, mul_left_comm]
    rfl)
  have hmem : ∀ (j : ℕ) (s : ↥K.1 →ₐ[ℚ_[l]] Om l) (h : Compat T K j s), conj T K j s h t ∈ (P.PD K).Fil 1 →
      conj T K j s h (toB K z) ∈ (P.PD K).Fil 1 := fun j s h hm => by
    rw [← hz, map_mul]
    exact mul_mem_left K (conj_mem_Fil_zero l P AI T K j s h _) hm
  have hN1 := norm_mem_one T K _ z (hmem _ _ _ h1)
  obtain ⟨hA, hB⟩ := GlobalTheory.prod_degree_of_not_mem_Fil_two l P K (Finset.range (fK K))
    (fun j => uj T j (Algebra.norm (Per.Acris l) z)) 0 (Finset.mem_range.2 (NeZero.pos (fK K)))
    (fun j _ => uj_mem T K j _) hN1 (prod_not_mem_two T K hπ z hz0 hφz hN1)
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hm
    rcases lt_or_ge j (fK K) with hj | hj
    · rcases eq_or_ne j 0 with rfl | hj0
      · exact hA (norm_mem_two T K _ h hs z (hmem _ _ _ h1) (hmem _ _ _ hm))
      · exact hB j (Finset.mem_range.2 hj) hj0 (norm_mem_one T K h z (hmem _ _ _ hm))
    · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hj
      refine ih i (Nat.lt_add_of_pos_right (NeZero.pos (fK K))) (compat_of_add T K h) ?_
      rw [conj_add, hφ, map_mul, conj_inK] at hm
      have hp : s (π : ↥K.1) ≠ 0 := (map_ne_zero s).2 fun e => hπ.ne_zero (Subtype.ext e)
      have := mul_mem_left K (om_mem T K (s (π : ↥K.1))⁻¹) hm
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ hp, map_one, one_mul] at this
end GlobalTheory.ConjDegree
