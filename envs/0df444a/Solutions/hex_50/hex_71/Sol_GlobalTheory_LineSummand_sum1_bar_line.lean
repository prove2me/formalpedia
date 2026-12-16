-- Prove2me | solution 1 for GlobalTheory.LineSummand.sum1_bar_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T08:44:01.722511+00:00
-- url     : https://prove2.me/submissions/ffff4695-fef5-40eb-a7f1-4af94a798941

import Mathlib
import Definitions.hex_af.hex_80.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsExtendResidue
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
import Theorems.hex_7a.hex_2f.Thm_GlobalTheory_LineSummand_tmul_eq_zero_of_mem_smul_top
import Theorems.hex_8a.hex_65.Thm_GlobalTheory_LineSummand_line_summand

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open scoped TensorProduct
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.TotalFrame
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LineSummand
namespace GlobalTheory.LineSummand
theorem _root_.solution : ∀ (D : D7) (A : Amb D) (N j : ℕ) (S : Sig A N j) (κ : Lv A) (p : ℕ) (ct : At S κ p) (l : ct.Sum1),
  ∃ (M' : Submodule ct.kbar ct.LaBar) (n₀ : ct.LaBar), IsCompl l.bar M' ∧
    (∀ a, ∀ x ∈ l.bar, (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) a x ∈ l.bar) ∧ (∀ a, ∀ x ∈ M', (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) a x ∈ M') ∧
    l.bar = Submodule.span ct.kbar (Set.range fun a => (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) a n₀) ∧
    ∀ t : ct.kbar ⊗[ℤ] 𝓞 D.host.E, tensorAction (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La)) t n₀ = 0 → t = 0 := by
  intro D A N j S κ p ct l
  obtain ⟨l', hl'⟩ := l.2.1
  obtain ⟨e⟩ := l.2.2
  exact line_summand ct.kbar _ (fun x hx c => tmul_eq_zero_of_mem_smul_top (p := p) hx c) l.1 l' hl' e
end GlobalTheory.LineSummand
