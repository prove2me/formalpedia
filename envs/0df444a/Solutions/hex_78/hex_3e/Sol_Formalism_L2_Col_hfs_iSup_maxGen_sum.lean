-- Prove2me | solution 1 for Formalism.L2.Col.hfs_iSup_maxGen_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T00:16:10.776382+00:00
-- url     : https://prove2.me/submissions/ac153a15-c088-4bcc-bf3d-9dda0d273591

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
import Theorems.hex_f6.hex_4b.Thm_Formalism_L2_Col_hfs_mem_maxGen_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]
namespace Formalism.L2.Col
theorem _root_.solution [FiniteDimensional L W] {ι : Type} (s : Finset ι) (F : ι → Module.End L W) (c : ι → L)
    (hc : ∀ i ∈ s, ∀ j ∈ s, Commute (F i) (F j)) (hs : ∀ i ∈ s, ⨆ μ, (F i).maxGenEigenspace μ = ⊤) :
    ⨆ μ, (∑ i ∈ s, c i • F i).maxGenEigenspace μ = ⊤ := by
  have htop := Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
    (fun x : s => F x) (fun x y _ => hc x x.2 y y.2) (fun x => hs x x.2)
  rw [eq_top_iff, ← htop]
  refine iSup_le fun χ => le_trans ?_ (le_iSup _ (∑ x : s, c x * χ x))
  intro v hv
  have hv' : ∀ x : s, v ∈ (F x).maxGenEigenspace (χ x) := fun x => (Submodule.mem_iInf _).1 hv x
  rw [← Finset.sum_coe_sort s (fun i => c i • F i)]
  exact hfs_mem_maxGen_sum Finset.univ (fun x : s => F x) (fun x => c x) χ (fun x _ y _ => hc x x.2 y y.2)
    (fun x _ => hv' x)
end Formalism.L2.Col
