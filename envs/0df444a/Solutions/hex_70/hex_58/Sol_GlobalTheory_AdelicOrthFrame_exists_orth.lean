-- Prove2me | solution 1 for GlobalTheory.AdelicOrthFrame.exists_orth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T02:00:58.396898+00:00
-- url     : https://prove2.me/submissions/47abe67c-e720-4d7d-a05f-ef1a61faaf5b

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_d7.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralChangeBaseFrameOrthonormal
import Theorems.hex_69.hex_63.Thm_GlobalTheory_AdelicOrthFrame_ev_ext
import Theorems.hex_55.hex_bc.Thm_GlobalTheory_AdelicOrthFrame_ev_sigR
import Theorems.hex_85.hex_f4.Thm_GlobalTheory_AdelicOrthFrame_exists_of_components
import Theorems.hex_0e.hex_aa.Thm_GlobalTheory_AdelicOrthFrame_ev_mem_locLattice
import Theorems.hex_dc.hex_fd.Thm_GlobalTheory_AdelicOrthFrame_frame_loc
import Theorems.hex_18.hex_3e.Thm_GlobalTheory_AdelicOrthFrame_one_entry_mem
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_b5.hex_4b.Thm_GlobalTheory_PlaceComp_unramified
import Theorems.hex_ef.hex_95.Thm_GlobalTheory_SelfDualGenus_exists_orthonormal_frame


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.AdelicOrthFrame
open GlobalTheory.SelfDualGenus ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [local instance] IsCMField.starRing
local notation "𝔽" => maximalRealSubfield E
local notation "𝔸" => E ⊗[maximalRealSubfield E] Formalism.L2.Herm.Af (maximalRealSubfield E)
local notation "𝕆" => Formalism.L2.Herm.intAf (maximalRealSubfield E) E
variable {n : ℕ}
namespace GlobalTheory.AdelicOrthFrame
theorem _root_.solution (hc : CMData 𝔽 E) {G : Matrix (Fin n) (Fin n) E} (hG : ∀ a b, cc (G a b) = G b a) (hd : G.det ≠ 0)
    {Λ : Submodule (𝓞 E) (Fin n → E)} (hL : ReciprocityTheory.MultiplicativeHeights.IsLattice Λ)
    (hsd : ∀ x, x ∈ Λ ↔ ∀ y ∈ Λ, IsIntegral ℤ (herm Gᵀ x y)) {β : GL (Fin n) 𝔸} (hβ : Formalism.L2.DIV.IsFrame β Λ) :
    ∃ u : GL (Fin n) 𝕆, Formalism.UG.cT (Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af 𝔽)) (β * Formalism.L2.DIV.intGL 𝔽 E n u).val *
      G.map (Formalism.UG.inclE (F := 𝔽) (Formalism.L2.Herm.Af 𝔽)) * (β * Formalism.L2.DIV.intGL 𝔽 E n u).val = 1 := by
  have := GlobalTheory.PlaceComp.unramified hc
  choose h h1 h2 using exists_orthonormal_frame (G := Gᵀ) (fun a b => hG b a) (by rwa [Matrix.det_transpose]) hL hsd
  have ha : ∀ i j v, ((β⁻¹).1.map (ev v) * (h v).1) i j ∈ locOrder v := fun i j v =>
    frame_loc v hβ (x := fun k => (h v).1 k j) ((h2 v _).2 fun k => by
      have := one_entry_mem (locOrder v) k j
      rwa [← Units.inv_mul (h v)] at this) i
  have hb : ∀ i j v, (((h v)⁻¹).1 * β.1.map (ev v)) i j ∈ locOrder v := fun i j v =>
    (h2 v _).1 (ev_mem_locLattice v (x := fun k => β.1 k j) ((hβ _).2 fun k => by
      have := one_entry_mem 𝕆 k j
      rwa [← Units.inv_mul β] at this)) i
  choose A hA using fun i j => exists_of_components _ (ha i j)
  choose B hB using fun i j => exists_of_components _ (hb i j)
  have ext : ∀ M M' : Matrix (Fin n) (Fin n) 𝔸, (∀ v, M.map (ev v) = M'.map (ev v)) → M = M' := fun M M' H =>
    Matrix.ext fun i j => ev_ext fun v => congrFun (congrFun (H v) i) j
  let A' : Matrix (Fin n) (Fin n) 𝕆 := A
  let B' : Matrix (Fin n) (Fin n) 𝕆 := B
  have eA : ∀ v, (A'.map (Subring.subtype 𝕆)).map (ev v) = (β⁻¹).1.map (ev v) * (h v).1 :=
    fun v => Matrix.ext fun i j => hA i j v
  have eB : ∀ v, (B'.map (Subring.subtype 𝕆)).map (ev v) = ((h v)⁻¹).1 * β.1.map (ev v) :=
    fun v => Matrix.ext fun i j => hB i j v
  have o : ∀ v, (1 : Matrix (Fin n) (Fin n) 𝔸).map (ev v) = 1 := fun v => Matrix.map_one _ (map_zero _) (map_one _)
  have p1 : A' * B' = 1 := by
    apply Matrix.map_injective (f := Subring.subtype 𝕆) Subtype.val_injective
    change (A' * B').map _ = Matrix.map 1 _
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _)]
    refine ext _ _ fun v => ?_
    rw [Matrix.map_mul, eA, eB, Matrix.mul_assoc, ← Matrix.mul_assoc (h v).1, Units.mul_inv, Matrix.one_mul,
      ← Matrix.map_mul, Units.inv_mul]
  refine ⟨⟨A', B', p1, mul_eq_one_comm.1 p1⟩, ext _ _ fun v => ?_⟩
  have e : (β * Formalism.L2.DIV.intGL 𝔽 E n ⟨A', B', p1, mul_eq_one_comm.1 p1⟩).val.map (ev v) = (h v).1 := by
    change (β.1 * A'.map (Subring.subtype 𝕆)).map (ev v) = _
    rw [Matrix.map_mul, eA, ← Matrix.mul_assoc, ← Matrix.map_mul, Units.mul_inv, o, Matrix.one_mul]
  have e2 : ∀ M : Matrix (Fin n) (Fin n) 𝔸, (Formalism.UG.cT (Formalism.UG.sigR hc.sig (Formalism.L2.Herm.Af 𝔽)) M).map (ev v) =
      ((M.map (ev v)).map (locConj v))ᵀ := fun M => Matrix.ext fun i j => ev_sigR hc v _
  have h3 := congrArg Matrix.transpose (h1 v)
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, ← Matrix.mul_assoc,
    Matrix.transpose_one] at h3
  rw [Matrix.map_mul, Matrix.map_mul, e2, e, o]
  exact h3
end GlobalTheory.AdelicOrthFrame
