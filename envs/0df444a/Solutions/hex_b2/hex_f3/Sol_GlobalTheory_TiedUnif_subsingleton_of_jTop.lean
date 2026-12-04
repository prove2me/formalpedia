-- Prove2me | solution 1 for GlobalTheory.TiedUnif.subsingleton_of_jTop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:16:54.412982+00:00
-- url     : https://prove2.me/submissions/c542a07a-78dd-4e25-9ed7-23dcbdde185a

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_b5.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_RhoGeo
import Definitions.hex_be.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LUnifOfRhoGeoEquivAll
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
open NumberField Module MeasureTheory
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.L2.Pj
  Formalism.IndefR.FWT
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TiedUnif
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
  {T : CoreJ D} [Algebra T.Q.c.F D.what₂.LL] {R : RealDat D A T.Q.c.F} {κ : ∀ i : Fin D.R.m, WeightFamilies.Wt D ((i : ℕ) + 1)}
  {v₀ : ∀ (i : Fin D.R.m) (σ : D.what₂.LL →+* ℂ), (R.MW i σ).Vec}
namespace GlobalTheory.TiedUnif
theorem _root_.solution (hu : JUnif T R κ v₀) {i : Fin D.R.m} {σ : D.what₂.LL →+* ℂ} (h : jTop T R κ v₀ i σ = 0) :
    Subsingleton (R.HW i σ).H := by
  have h1 := (hu i σ).2
  rw [h] at h1
  refine subsingleton_of_forall_eq 0 fun x => ?_
  have hx : x ∈ Submodule.span ℂ (Set.range (0 : Cu T κ i →ₛₗ[res T σ] (R.HW i σ).H)) := h1 ▸ Submodule.mem_top
  refine (Submodule.mem_bot ℂ).1 ((Submodule.span_le.2 ?_ : _ ≤ (⊥ : Submodule ℂ _)) hx)
  rintro _ ⟨f, rfl⟩
  exact (Submodule.mem_bot ℂ).2 rfl
end GlobalTheory.TiedUnif
