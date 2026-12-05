-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.PerConj.re_petersson_self_pos
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:03:42.904479+00:00
-- url     : https://prove2.me/submissions/7a9999ab-f964-4664-bf8b-ea630a140f37

import Mathlib
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_86.Def_Formalism_LocalToGlobal_Columns_CoefModB
import Definitions.hex_6f.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CevInjective
import Theorems.hex_72.hex_fd.Thm_GlobalTheory_Mem_Col2_PerConj_ipVal_pos
import Theorems.hex_9a.hex_39.Thm_GlobalTheory_Mem_Col2_PerConj_petersson_apply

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
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι] {R : Ranks}
  {I : ChainIn E K ι R} (Q : PerIn I) (emb : ι → E →+* K) (σ : K →+* ℂ)
variable {Q}
variable (hE : ∀ τ x, embAt σ emb τ (star x) = starRingEnd ℂ (embAt σ emb τ x))
include hE
omit hE
theorem solution (h : Q.Ok) (z : Q.S'.Cl → Fr emb σ (R.N R.m - 1) → ℂ) (hz : z ∈ Q.S'.Fi emb σ Q.sgT) (h0 : z ≠ 0) :
    0 < (Q.ipP emb σ h z z).re := by
  letI := Q.clFin h
  refine (Complex.lt_def.mp ?_ : (0 : ℂ).re < _ ∧ _).1
  rw [petersson_apply]
  have hw : ∀ c, 0 < Q.wt c := fun c => by
    haveI := h.step.fin_stab c.1 (Q.S'.rep c)
    exact inv_pos.2 (Nat.cast_pos.2 Nat.card_pos)
  obtain ⟨c, hc⟩ := Function.ne_iff.1 h0
  refine Finset.sum_pos' (fun c _ => ?_) ⟨c, Finset.mem_univ _, mul_pos (hw c) (ipVal_pos emb σ _ (hz c).1 hc)⟩
  by_cases h1 : z c = 0
  · simp [h1]
  · exact (mul_pos (hw c) (ipVal_pos emb σ _ (hz c).1 h1)).le
