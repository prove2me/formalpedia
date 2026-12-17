-- Prove2me | solution 1 for GlobalTheory.LocM.HTm.imHT_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:05:27.524426+00:00
-- url     : https://prove2.me/submissions/cf415d2a-c7de-4446-a704-b80695a97384

import Mathlib
import Definitions.hex_45.hex_ea.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FibLatPreSubSpanSubLe
import Definitions.hex_0e.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelLabelExtendsOfOrthogonalToExtended
import Definitions.hex_cf.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsQuasicoherentDualOm
import Theorems.hex_c9.hex_26.Thm_GlobalTheory_LocM_HTm_mem_imHT
import Theorems.hex_a5.hex_de.Thm_Formalism_MainNotions_UnusedSlot33_HK_span_le
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d6.hex_19.Thm_GlobalTheory_HTSheaf_mem_spanSub_iff
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_27.hex_cc.Thm_P2M_GlobalTheory_KernelNoTorsion_torsionLift___104fe53c2c33


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace NumberField MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj CategoryTheory.MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions GlobalTheory.ShFam
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM)
open GlobalTheory.QCoh (IsFiniteQC freeModule freeBasis sectionsHom)
open GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.HTSheaf
open GlobalTheory.KernelNoTorsion (torsionLift torsionLift_ι)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.HTm
open EigenSplit (IsSplitting eigenSub baseChangeAction tensorAction)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E}
variable (Dw : Datum H)
variable {Dw} {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (Z : Mdl Y i₀)
variable {Z} {n : ℕ} (h : HTOn Z n)
namespace GlobalTheory.LocM.HTm
theorem _root_.solution {U : Z.X.Opens} (hU : IsAffineOpen U) :
    (imHT h).sec U = Submodule.span _ (Set.range fun t => resM _ le_top (h.1 t)) := by
  refine le_antisymm (fun s hs => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨a, rfl⟩ := (mem_spanSub_iff _ hU).1 hs
    exact sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)
  · rintro _ ⟨t, rfl⟩
    exact (imHT h).res_mem le_top (mem_imHT h t)
end GlobalTheory.LocM.HTm
