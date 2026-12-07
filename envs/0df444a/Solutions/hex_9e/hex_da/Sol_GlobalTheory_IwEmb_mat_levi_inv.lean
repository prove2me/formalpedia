-- Prove2me | solution 1 for GlobalTheory.IwEmb.mat_levi_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:57:40.779522+00:00
-- url     : https://prove2.me/submissions/c0de7ae8-e9d3-4014-961b-fd3b91d4f682

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a0.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEmbeddingExistsDoublingConfiguration
import Definitions.hex_56.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalClosedBis
import Theorems.hex_50.hex_03.Thm_GlobalTheory_IwEmb_leviM_mul_leviM
import Theorems.hex_cf.hex_c1.Thm_GlobalTheory_IwEmb_eq_leviM
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_ab.hex_97.Thm_GlobalTheory_InertTrivial_Gen_inv_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.IwEmb
open Matrix GlobalTheory.LeviElem Topology
variable {R0 A : Type} [CommRing R0] [CommRing A] [Algebra R0 A] [TopologicalSpace A] [IsTopologicalRing A] [T2Space A]
  {b : ℕ} {x y : Fin (b + 2) → A} {ι : Matrix (Fin (b + 2)) (Fin b) A} {Q : Matrix (Fin b ⊕ Fin 2) (Fin (b + 2)) A}
namespace GlobalTheory.IwEmb
theorem _root_.solution (c : A →ₐ[R0] A) (J : Matrix (Fin (b + 2)) (Fin (b + 2)) A) (J₁ : Matrix (Fin b) (Fin b) A)
    (hQP : Q * frame x y ι = 1) (m : Aˣ → UG c J₁ → UG c J)
    (hm : ∀ l g₀, (m l g₀).1.1 *ᵥ x = l.1 • x ∧ (m l g₀).1.1 *ᵥ y = c (l⁻¹).1 • y ∧ (m l g₀).1.1 * ι = ι * g₀.1.1)
    (l : Aˣ) (g₀ : UG c J₁) :
    (m l g₀).1.1 = leviM x y ι Q g₀.1.1 l.1 (c (l⁻¹).1) ∧
      ((m l g₀)⁻¹).1.1 = leviM x y ι Q (g₀⁻¹).1.1 (l⁻¹).1 (c l.1) := by
  have h1 : (m l g₀).1.1 = leviM x y ι Q g₀.1.1 l.1 (c (l⁻¹).1) :=
    eq_leviM hQP (hm l g₀).1 (hm l g₀).2.1 (hm l g₀).2.2
  refine ⟨h1, ?_⟩
  show (((m l g₀).1)⁻¹ : GL (Fin (b + 2)) A).1 = _
  refine Units.inv_eq_of_mul_eq_one_right ?_
  rw [h1]
  refine leviM_mul_leviM hQP (Units.mul_inv g₀.1) (Units.mul_inv l) ?_
  rw [← map_mul, Units.inv_mul, map_one]
end GlobalTheory.IwEmb
