-- Prove2me | solution 1 for P2M_PositivityTheory_HtPt_Famproj_factor_om__508f9c191959
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:17:16.981249+00:00
-- url     : https://prove2.me/submissions/cf0e8cdc-0944-4a28-bd9a-a80700c43d3d

import Mathlib
import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_ba.hex_e4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FamprojAlg
import Theorems.hex_eb.hex_0a.Thm_P2M_PositivityTheory_HtPt_Famproj_om__le_760c5ea5115d
import Theorems.hex_3b.hex_05.Thm_P2M_PositivityTheory_HtPt_Famproj_smul_mem_om__46cdba5b056e

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Famproj
open NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {A Ω : Type} [CommRing A] [Field Ω] [Algebra A Ω] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V] [Module A V] [IsScalarTower A Ω V]
  (D : HTChart A Ω c p R N V)
namespace PositivityTheory.HtPt.Famproj
theorem _root_.solution (m : Ideal A) [hm : m.IsPrime] (hp : (p : A) ∉ m) :
    ∃ (N : Type) (_ : AddCommGroup N) (_ : Module A N) (_ : Module.Projective A N)
      (f : D.om' →ₗ[A] N) (g : N →ₗ[A] D.om') (t : A), t ∉ m ∧ ∀ x, g (f x) = t • x :=
  ⟨D.om, inferInstance, inferInstance, D.om_proj, Submodule.inclusion (om'_le D),
    (((p : A) ^ R) • LinearMap.id : V →ₗ[A] V).restrict fun _ hx => smul_mem_om' D hx, (p : A) ^ R,
    fun h => hp (hm.mem_of_pow_mem _ h), fun _ => rfl⟩
end PositivityTheory.HtPt.Famproj
