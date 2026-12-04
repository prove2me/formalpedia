-- Prove2me | solution 1 for GlobalTheory.Mem.Col2.Law.tr_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:19:45.806279+00:00
-- url     : https://prove2.me/submissions/baf8602b-401f-4970-bdfb-1ffabd264a4c

import Mathlib
import Definitions.hex_ac.hex_55.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PredMemGamRanks
import Definitions.hex_c5.hex_1e.Def_Formalism_LocalToGlobal_Columns_PolyFnLemmas
import Definitions.hex_8c.hex_93.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExtUHInjective
import Theorems.hex_47.hex_67.Thm_GlobalTheory_Mem_Col2_Law_evV_rho
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_da.hex_d6.Thm_Formalism_L2_Col_span_evV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.Col Formalism.L2.DIV Matrix
open GlobalTheory.Mem.Col2.Law
open Formalism.L2.Forms
variable {E K ι : Type} [Field E] [NumberField E] [StarRing E] [Field K] [NumberField K] [StarRing K] [Fintype ι]
namespace GlobalTheory.Mem.Col2.Law
theorem _root_.solution {n : ℕ} (S : GStep E K n) (emb : ι → E →+* K) (σ : K →+* ℂ) (lam : ι → DomWeight n) (b : S.β) (g : S.G b)
    {F : Fr emb σ n → ℂ} (hF : F ∈ ValC (Gr emb σ n) lam) : S.tr emb σ b g F ∈ ValC (Gr emb σ n) lam := by

  rw [← span_evV emb (1 : Matrix (Fin n) (Fin n) E) lam σ] at hF ⊢
  have hle : Submodule.span ℂ (Set.range (evV emb (1 : Matrix (Fin n) (Fin n) E) lam σ)) ≤
      (Submodule.span ℂ (Set.range (evV emb (1 : Matrix (Fin n) (Fin n) E) lam σ))).comap
        (S.tr emb σ b g).toLinearMap := by
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, LinearEquiv.coe_coe, ← evV_rho S emb σ lam b g v]
    exact Submodule.subset_span ⟨S.rho emb lam b g v, rfl⟩
  exact hle hF
end GlobalTheory.Mem.Col2.Law
