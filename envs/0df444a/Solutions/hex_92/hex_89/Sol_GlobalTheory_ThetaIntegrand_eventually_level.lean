-- Prove2me | solution 1 for GlobalTheory.ThetaIntegrand.eventually_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:46.423322+00:00
-- url     : https://prove2.me/submissions/7215516c-e3eb-471e-9b94-61f06e6bdcb6

import Mathlib
import Definitions.hex_4a.hex_ca.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_PinnedIntegrability
import Definitions.hex_75.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoundUnitary
import Definitions.hex_30.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegrandIntegrable
import Theorems.hex_12.hex_fa.Thm_GlobalTheory_ThetaIntegrand_eventually_princ
import Theorems.hex_bd.hex_d5.Thm_GlobalTheory_ThetaIntegrand_levFn_eq_one
import Theorems.hex_79.hex_1e.Thm_Formalism_L2_DIV_Kg_le_lev
import Theorems.hex_ce.hex_ba.Thm_Formalism_L2_DIV_mem_princAt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum
open scoped TensorProduct Topology ComplexOrder
open GlobalTheory GlobalTheory.ThetaIntegrand
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.ThetaIntegrand
theorem _root_.solution (V : HSp D) (β : GL (Fin V.rank) (Lev.EAf D)) (L : LevDat D.host.E ℂ V.rank) :
    ∀ᶠ κ in 𝓝 (1 : GA D V), ∃ h : (finHom V).rangeRestrict κ ∈ (levEnv V β L).J, (levEnv V β L).χ ⟨_, h⟩ = 1 := by
  classical
  filter_upwards [eventually_princ V β (L.Pg ∪ L.Q)] with κ hh
  obtain ⟨h1, h2, h3⟩ := hh
  have hk : finE V κ ∈ lev D.sp.cm V.gram β (flag1L L) :=
    Kg_le_lev (D := flag1L L) (T := L.Pg ∪ L.Q) Finset.subset_union_left Finset.subset_union_right
      ⟨⟨h1, h2⟩, Subgroup.mem_iInf.2 fun PP => Subgroup.mem_iInf.2 fun hP => mem_princAt.2 ⟨h2, h3 PP hP⟩⟩
  exact ⟨hk, levFn_eq_one β (finE V κ) (flag1L L) (fun PP hP => h3 PP (Finset.mem_union_left _ hP))
    fun PP hP => h3 PP (Finset.mem_union_right _ hP)⟩
end GlobalTheory.ThetaIntegrand
