-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.TC.locBil
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T00:00:40.710768+00:00
-- url     : https://prove2.me/submissions/88a3d549-7392-4a13-90ac-03fc6aaef713

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_a4.hex_c8.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ThConstLoc
import Theorems.hex_c4.hex_a4.Thm_GlobalTheory_ThK_Dbl_TC_boxL_ker
import Theorems.hex_95.hex_ec.Thm_GlobalTheory_ThK_Dbl_TC_mem_range_boxL
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
namespace GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Box
variable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
end Box
end GlobalTheory.ThK.Dbl.TC
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Mat
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] {n n' d : ℕ}
end Mat
end GlobalTheory.ThK.Dbl.TC
end
end
section
noncomputable section
namespace GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
section Mat
variable {k : Type} [Field k] [TopologicalSpace k] [IsTopologicalRing k] {n n' d : ℕ}
end Mat
end GlobalTheory.ThK.Dbl.TC
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.TC
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
theorem solution (hL : LocDist) {F : Type} [Field F] [NumberField F] (v : Pl F) {n n' d : ℕ} (e : Fin n ⊕ Fin n' ≃ Fin d)
    (ξ : (Fv F v)ˣ →* ℂˣ) (hξ : ∀ t : ℝ, 0 < t → (ξ (unifAt v) : ℂ) ≠ t)
    (β : SB (Matrix (Fin n) (Fin d) (Fv F v)) →ₗ[ℂ] SB (Matrix (Fin n') (Fin d) (Fv F v)) →ₗ[ℂ] ℂ)
    (hβ : ∀ a b (h : GL (Fin d) (Fv F v)), β ⟨_, sb_right a.2 h⟩ ⟨_, sb_right b.2 h⟩ = ξ (Matrix.GeneralLinearGroup.det h) * β a b)
    (a b) (g : GL (Fin n) (Fv F v)) : β ⟨_, sb_left a.2 g⟩ b = ξ (Matrix.GeneralLinearGroup.det g) * β a b := by
  obtain ⟨q, hq⟩ := (boxL (A := Matrix (Fin n) (Fin d) (Fv F v)) (B := Matrix (Fin n') (Fin d) (Fv F v))).exists_leftInverse_of_injective boxL_ker
  let l := TensorProduct.lift β ∘ₗ q ∘ₗ LinearMap.funLeft ℂ ℂ (rowsH (k := Fv F v) e).symm
  have hl : ∀ x, l (fun y => boxL x (rowsH e y)) = TensorProduct.lift β x := fun x => by
    have : LinearMap.funLeft ℂ ℂ (rowsH (k := Fv F v) e).symm (fun y => boxL x (rowsH e y)) = boxL x := funext fun y => by
      simp [LinearMap.funLeft_apply]
    simp only [l, LinearMap.comp_apply, this]
    rw [← LinearMap.comp_apply q, hq, LinearMap.id_apply]
  let G : Matrix (Fin d) (Fin d) (Fv F v) := Matrix.reindex e e (Matrix.fromBlocks g.1 0 0 1)
  have hG : G.det = g.1.det := by simp [G]
  let G' := Matrix.GeneralLinearGroup.mkOfDetNeZero G (hG ▸ g.det_ne_zero)
  have key := (hL F v d d ξ hξ l (fun φ hφ h => ?_)).2 rfl (fun y => boxL (a ⊗ₜ b) (rowsH e y))
    (sb_comp (f := fun z => a.1 z.1 * b.1 z.2) ⟨(a.2.1.comp_continuous continuous_fst).mul (b.2.1.comp_continuous continuous_snd),
      HasCompactSupport.intro (a.2.2.prod b.2.2) fun z hz => ?_⟩ _) G'
  · rw [hl, show Matrix.GeneralLinearGroup.det G' = Matrix.GeneralLinearGroup.det g from Units.ext hG] at key
    rw [← TensorProduct.lift.tmul, ← hl, ← TensorProduct.lift.tmul, ← key]
    congr 1
    funext y
    have : rowsH e (G * y) = (g.1 * (rowsH e y).1, (rowsH e y).2) := by
      ext i j <;> simp [rowsH, G, Matrix.mul_apply, ← e.sum_comp, Matrix.one_apply]
    exact (congrArg (boxL (a ⊗ₜ b)) this).symm
  · obtain ⟨x, hx⟩ := mem_range_boxL (sb_comp hφ (rowsH e).symm)
    obtain rfl : φ = fun y => boxL x (rowsH e y) := funext fun y => by simp [hx]
    clear hx hφ
    induction x using TensorProduct.induction_on with
    | zero => simp [← Pi.zero_def]
    | add x y hx hy =>
      simp only [map_add, Pi.add_apply]
      rw [← Pi.add_def, ← Pi.add_def, map_add, map_add, hx, hy, mul_add]
    | tmul a b =>
      rw [hl, TensorProduct.lift.tmul, ← hβ, ← TensorProduct.lift.tmul, ← hl]
      rfl
  · by_cases h : z.1 ∈ tsupport a.1
    · rw [image_eq_zero_of_notMem_tsupport (f := b.1) fun h' => hz ⟨h, h'⟩, mul_zero]
    · rw [image_eq_zero_of_notMem_tsupport h, zero_mul]
