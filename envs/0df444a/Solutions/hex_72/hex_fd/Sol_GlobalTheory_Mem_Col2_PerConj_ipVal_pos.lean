-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PerConj.ipVal_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:21:44.293552+00:00
-- url     : https://prove2.me/submissions/d33cc61b-26f4-4fe0-b6ad-eafd25305d85

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Theorems.hex_9b.hex_6d.Thm_GlobalTheory_Mem_Col2_PerConj_exists_cev
import Theorems.hex_4a.hex_eb.Thm_GlobalTheory_Mem_Col2_PerConj_polOf_cev
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_b5.hex_5b.Thm_Formalism_GradedWeylDivisibility_hwNe
import Theorems.hex_58.hex_79.Thm_Formalism_L2_Col_ipFr_apply
import Theorems.hex_b0.hex_e8.Thm_Formalism_L2_DIV_ps_fockF_pos
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_42.hex_1e.Thm_GlobalTheory_AdeleBaseChange_map_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.PerConj
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms Matrix
open scoped ComplexOrder
variable {E K ι : Type} [Field E] [Field K] [Fintype ι] (emb : ι → E →+* K) (σ : K →+* ℂ) {n : ℕ} (lam : ι → DomWeight n)
namespace GlobalTheory.Mem.Col2.PerConj
theorem _root_.solution {z : Fr emb σ n → ℂ} (hz : z ∈ ValC (Gr emb σ n) lam) (h0 : z ≠ 0) : 0 < ipVal emb σ lam z z := by
  obtain ⟨P, -, rfl⟩ := exists_cev emb σ lam hz
  rw [ipVal, ipFr_apply, polOf_cev, nfAll]
  have hP : MvPolynomial.map (starRingEnd ℂ) P ≠ 0 := by
    intro h
    apply h0
    have : P = 0 := MvPolynomial.map_injective _ (starRingEnd ℂ).injective (by rw [h, map_zero])
    rw [this, map_zero]
  exact div_pos (ps_fockF_pos _ hP)
    (Finset.prod_pos fun τ _ => ps_fockF_pos _ (Formalism.GradedWeylDivisibility.hwNe ℂ n n le_rfl _))
end GlobalTheory.Mem.Col2.PerConj
