-- Prove2me | solution 1 for GlobalTheory.Mem.LiftForms.mem_Zl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:28:04.2369+00:00
-- url     : https://prove2.me/submissions/4668a80c-9085-4027-9be0-ee5320b62515

import Mathlib
import Definitions.hex_5e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRangeMulVec
import Definitions.hex_e2.hex_62.Def_Formalism_LocalToGlobal_Divisibility_RowSideTie
import Definitions.hex_f6.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMtTieCoord
import Theorems.hex_23.hex_2b.Thm_Formalism_L2_Col_LocOp_adjoint
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range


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
open scoped InnerProductSpace Matrix
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.LiftForms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable {R : RealDat D A Ks} {F : Face D A}
namespace GlobalTheory.Mem.LiftForms
theorem _root_.solution (i : Fin D.R.m) (t : T) (f : (A.MtCSD i t).Forms) (hf : f ∈ (R.toCx F).zs.Zl i t) :
    R.jV i t f ∈ (LinearMap.ker (R.thG i t))ᗮ := by
  have h1 : (R.toCx F).jL i t f ∈ LinearMap.range (LinearMap.adjoint ((R.toCx F).θ' i t)) := hf
  rw [← LinearMap.orthogonal_ker] at h1
  intro u hu
  have h2 := h1 (Tw.mk (twAt D.what₂.embLL A.v0) u) hu
  have h3 : cj (twAt D.what₂.embLL A.v0) (inner ℂ u (R.jV i t f)) = 0 := h2
  exact (map_eq_zero _).1 h3
end GlobalTheory.Mem.LiftForms
