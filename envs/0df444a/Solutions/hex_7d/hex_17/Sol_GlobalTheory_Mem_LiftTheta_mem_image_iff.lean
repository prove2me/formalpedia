-- Prove2me | solution 1 for GlobalTheory.Mem.LiftTheta.mem_image_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:21:53.753167+00:00
-- url     : https://prove2.me/submissions/cceef4ce-5101-4efe-b6b5-f29f17beaf2c

import Mathlib
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_96.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LiftMatrixComputesLiftRational
import Theorems.hex_8c.hex_9d.Thm_Formalism_IndefR_Arith_FormsL_Mj_sub_Wgood
import Theorems.hex_dd.hex_23.Thm_Formalism_IndefR_Arith_FormsL_mem_Mcoord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH NumberField IsDedekindDomain Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.DivisionValues
open Formalism.IndefR.Cx
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftTheta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat D A Ks) (F : Face D A)
namespace GlobalTheory.Mem.LiftTheta
theorem _root_.solution (b : Bool) (i : Fin D.R.m) (y : (R.HW i (sg0 D A)).H) :
    y ∈ (R.FW i).j (sg0 D A) '' ((R.FW i).Mj (F.lvl b).P (F.lvl b).ψ⁻¹ (fun g => (idemOf A.X).coeff g) : Set _) ↔
      ∃ x ∈ (R.toCx F).M b i, goodForm R F b i x = y := by
  constructor
  · rintro ⟨f, hf, rfl⟩
    have hW : f ∈ R.WL F b i := (R.FW i).Mj_sub_Wgood _ _ _ hf
    have hs : ∑ k, (Module.finBasis D.what₂.LL (R.WL F b i)).repr ⟨f, hW⟩ k • R.bL F b i k = f := by
      have h := congrArg (R.WL F b i).subtype ((Module.finBasis D.what₂.LL (R.WL F b i)).sum_repr ⟨f, hW⟩)
      rw [map_sum] at h
      exact h
    refine ⟨fun k => (Module.finBasis D.what₂.LL (R.WL F b i)).repr ⟨f, hW⟩ k, ((R.FW i).mem_Mcoord _ _ _ _ _).2 ?_, ?_⟩
    · rw [hs]; exact hf
    · exact congrArg ((R.FW i).j (sg0 D A)) hs
  · rintro ⟨x, hx, rfl⟩
    exact ⟨_, ((R.FW i).mem_Mcoord _ _ _ _ _).1 hx, rfl⟩
end GlobalTheory.Mem.LiftTheta
