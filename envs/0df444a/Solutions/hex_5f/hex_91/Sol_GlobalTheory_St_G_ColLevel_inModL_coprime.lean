-- Prove2me | solution 1 for GlobalTheory.St.G.ColLevel.inModL_coprime
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:09:03.498565+00:00
-- url     : https://prove2.me/submissions/b5c99aa9-d194-4ea6-bb12-634f87f335ce

import Mathlib
import Definitions.hex_a9.hex_84.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LevelMatchIff
import Definitions.hex_66.hex_a4.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FrLink
import Definitions.hex_ac.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicColumnLatticeEqSpanPartTransportedFrameStatement
import Definitions.hex_11.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsCoprimeProjectionAdelicLatticeIntoColumnsStatement
import Definitions.hex_46.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ColumnsGroupFixesAdelicLatticeIffColumnsLatticeStatement
import Definitions.hex_3b.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemColumnLevelIffMemLinkedFrameLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.ColDict GlobalTheory.St GlobalTheory.St.G
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.St GlobalTheory.St.G GlobalTheory.St.G.ColLevel
variable {A : Type} [CommRing A] {O : Subring A} {n : ℕ}
theorem solution {Λ : Submodule O (Fin n → A)} {m C : ℕ} (hc : Nat.Coprime C m)
    {S : Set (Fin n → A)} {x : Fin n → A} (hx : x ∈ Λ) (h : InModL Λ m S ((C : A) • x)) :
    InModL Λ m S x := by
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.2 hc
  have h1 : (a : A) * (C : A) + (b : A) * (m : A) = 1 := by exact_mod_cast congrArg (Int.cast : ℤ → A) hab
  obtain ⟨s, hs, z, hz, e⟩ := h
  refine ⟨(a : O) • s, Submodule.smul_mem _ _ hs, (a : O) • z + (b : O) • x,
    Λ.add_mem (Λ.smul_mem _ hz) (Λ.smul_mem _ hx), ?_⟩
  funext i
  have hi := congrFun e i
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Subring.smul_def, SubringClass.coe_intCast] at hi ⊢
  linear_combination (a : A) * hi - x i * h1
