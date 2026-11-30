-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.lam_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T20:34:50.193465+00:00
-- url     : https://prove2.me/submissions/6022c6dd-3760-4220-8a51-996980d70bbb

import Mathlib
import Definitions.hex_63.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepL
import Definitions.hex_de.hex_3d.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepW
import Theorems.hex_50.hex_d2.Thm_DiscreteGroups_sglob_LConv_form_eq_zero_of_self
import Theorems.hex_63.hex_46.Thm_DiscreteGroups_sglob_LConv_lam_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel GlobalTheory.LocLanglands GlobalTheory.Whittaker Topology
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.LConv
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {m : ℕ}
  {ψ : AddChar k Circle} (hψ : Continuous ψ) {I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ}
  {B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ}
include hψ
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution (hI : PosInt I) (hB : IsInvForm (rhoW ψ) B) {z : WT (m := m) ψ} (hz : B z z = 0)
    (g : GL (Fin m) k) : lam ψ hψ I B (rhoW ψ g z) = 0 := by
  obtain ⟨K, hK, hKy⟩ := exists_good_fix hψ (rhoW ψ g z) (rhoW ψ g z)
  rw [lam_eq hψ hI hB hK (fun κ hκ => (hKy κ hκ).1), lamK,
    form_eq_zero_of_self hB.1 hB.2.1 (by rw [hB.2.2]; exact hz), zero_div]
end DiscreteGroups.sglob.LConv
