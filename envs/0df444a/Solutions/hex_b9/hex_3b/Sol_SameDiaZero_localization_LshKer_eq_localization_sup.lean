-- Prove2me | solution 1 for SameDiaZero.localization_LshKer_eq_localization_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:11:42.423663+00:00
-- url     : https://prove2.me/submissions/983d07f7-39fb-4780-8dde-eb67fd464a7e

import Definitions.hex_67.hex_0f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CrossDiagonalMatching_Common
import Definitions.hex_46.hex_92.Def_Formalism_LocalToGlobal_GlobalTheory_UnramifiedDiagonal_DiaFun
import Definitions.hex_f0.hex_cd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnramifiedSameDiagonal_SameCommon
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open SameDiaZero
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0 Formalism.UG
open NumberField IsDedekindDomain Matrix CrossDiaZero
namespace SameDiaZero
theorem _root_.solution {R W : Type} [CommRing R] [AddCommGroup W] [Module R W] (P : Ideal R) [P.IsPrime]
    (L : Submodule R W) (y : W) (s : R) (hs : s ∉ P) :
    Formalism.HermitianLatticesTheory.localization₂ P (L ⊔ Submodule.span R {s • y}) = Formalism.HermitianLatticesTheory.localization₂ P (L ⊔ Submodule.span R {y}) := by
  have hS : s ∈ P.primeCompl := hs
  ext x
  change (∃ t ∈ P.primeCompl, t • x ∈ L ⊔ Submodule.span R {s • y}) ↔
    ∃ t ∈ P.primeCompl, t • x ∈ L ⊔ Submodule.span R {y}
  constructor
  · rintro ⟨t, ht, hx⟩
    refine ⟨t, ht, (sup_le_sup_left ?_ L) hx⟩
    rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.smul_mem _ s (Submodule.mem_span_singleton_self y)
  · rintro ⟨t, ht, hx⟩
    refine ⟨s * t, P.primeCompl.mul_mem hS ht, ?_⟩
    obtain ⟨l, hl, z, hz, he⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    rw [mul_smul, ← he, smul_add, smul_comm s c y]
    exact Submodule.add_mem_sup (L.smul_mem s hl)
      (Submodule.smul_mem _ c (Submodule.mem_span_singleton_self _))
end SameDiaZero
