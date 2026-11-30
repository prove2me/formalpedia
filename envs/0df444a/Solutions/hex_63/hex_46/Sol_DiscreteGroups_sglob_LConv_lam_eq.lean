-- Prove2me | solution 1 for DiscreteGroups.sglob.LConv.lam_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T20:27:48.00149+00:00
-- url     : https://prove2.me/submissions/c0b55426-01cb-4945-9cd7-2e6969fb9e68

import Mathlib
import Definitions.hex_5a.hex_b8.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepB
import Definitions.hex_63.hex_58.Def_Development_DiscreteGroups_GlobalIrreducibility_LConvSepL
import Theorems.hex_f2.hex_96.Thm_DiscreteGroups_sglob_LConv_lamK_eq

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
  {ψ : AddChar k Circle}
namespace DiscreteGroups.sglob.LConv
theorem _root_.solution (hψ : Continuous ψ) {I : (GL (Fin m) k → ℂ) →ₗ[ℂ] ℂ} (hI : PosInt I)
    {B : WT (m := m) ψ →ₗ⋆[ℂ] WT (m := m) ψ →ₗ[ℂ] ℂ} (hB : IsInvForm (rhoW ψ) B)
    {K : Subgroup (GL (Fin m) k)} (hK : Good ψ K) {y : WT (m := m) ψ} (hy : ∀ κ ∈ K, rhoW ψ κ y = y) :
    lam ψ hψ I B y = lamK ψ I B K y := by
  have h := Classical.choose_spec (exists_good_fix hψ y y)
  exact lamK_eq hψ hI hB h.1 hK (fun κ hκ => (h.2 κ hκ).1) hy
end DiscreteGroups.sglob.LConv
