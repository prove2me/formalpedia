-- Prove2me | solution 1 for Formalism.IndefR.PHeisFC.FD_sub_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:11:29.04235+00:00
-- url     : https://prove2.me/submissions/389ee594-9bb5-479f-bd3e-7f46c59a6560

import Definitions.hex_3a.hex_48.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFCA
import Definitions.hex_5a.hex_12.Def_Formalism_LocalToGlobal_IndefiniteReal_PHeisFC
import Theorems.hex_f6.hex_73.Thm_Formalism_HermitianLatticeCounting_P_GoodMap_comp
import Theorems.hex_37.hex_55.Thm_Formalism_IndefR_PHeisFC_fundamental_set_subset_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Heis
  IsDedekindDomain NumberField
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism Formalism.IndefR Formalism.IndefR.PHeisFC
variable {D : D7}
namespace Formalism.IndefR.PHeisFC
theorem _root_.solution (V W : HSp D) : ∃ K : Set (WA V W), IsCompact K ∧ FD V W ⊆ K := by
  obtain ⟨K0, hK0, hF0⟩ := fundamental_set_subset_compact (F := D.host.F)
  let g : (Fin V.rank → Fin W.rank → Fin (nE D) → AF D.host.F) → WA V W :=
    fun φ i j => (cE D.host.F D.host.E).symm (φ i j)
  have hg : Continuous g :=
    continuous_pi fun i => continuous_pi fun j =>
      (cE D.host.F D.host.E).symm.continuous.comp ((continuous_apply j).comp (continuous_apply i))
  refine ⟨g '' Set.univ.pi (fun _ => Set.univ.pi fun _ => Set.univ.pi fun _ => K0), ?_, ?_⟩
  · exact (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hK0).image hg
  · intro x hx
    refine ⟨fun i j => cE D.host.F D.host.E (x i j), ?_, ?_⟩
    · intro i _ j _ k _
      exact hF0 (hx i j k)
    · funext i j
      exact (cE D.host.F D.host.E).symm_apply_apply (x i j)
end Formalism.IndefR.PHeisFC
