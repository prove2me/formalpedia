-- Prove2me | solution 1 for Formalism.L2.Ker.finite_div_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T00:03:31.807061+00:00
-- url     : https://prove2.me/submissions/19379ee7-ad59-46f3-b0ea-d3650ffa295c

import Mathlib
import Definitions.hex_a8.hex_04.Def_Formalism_LocalToGlobal_KernelLattices_ColInst
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_f1.hex_20.Def_Formalism_LocalToGlobal_Columns_CyclotomicIsCyclotomicExtension
import Definitions.hex_30.hex_6d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ColInst
import Theorems.hex_90.hex_04.Thm_Formalism_L2_Ker_mem_mulLat
import Theorems.hex_af.hex_77.Thm_Formalism_L2_Ker_mem_divLat
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_CoordAt_sub_mem
import Theorems.hex_88.hex_29.Thm_Formalism_L2_Th1_A_IsDer_map_natCast
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Host Formalism.FrobeniusOrbits
namespace Formalism.L2.Ker
theorem _root_.solution {E : Type} [Field E] [NumberField E] {H : Type} [AddCommGroup H] [Module (𝓞 E) H] [Module E H] [IsScalarTower (𝓞 E) E H]
    (M : Submodule (𝓞 E) H) (cA cB : ℕ) (hA : 0 < cA) (F : Set H) (hF : F.Finite)
    (hFM : ∀ x ∈ M, ∃ f ∈ F, ∃ y ∈ M, x = f + ((cA * cB : ℕ) : 𝓞 E) • y) :
    Finite (↥(divLat cA M) ⧸ (mulLat cB M).comap (divLat cA M).subtype) := by
  have hA0 : (cA : E) ≠ 0 := by exact_mod_cast hA.ne'
  have hcast : ∀ z : H, (cA : 𝓞 E) • ((cA : E)⁻¹ • z) = z := fun z => by
    rw [← algebraMap_smul E (cA : 𝓞 E), map_natCast, smul_smul, mul_inv_cancel₀ hA0, one_smul]
  have : Finite ↥(F ∩ (M : Set H)) := (hF.inter_of_left _).to_subtype
  let φ : ↥(F ∩ (M : Set H)) → (↥(divLat cA M) ⧸ (mulLat cB M).comap (divLat cA M).subtype) := fun f =>
    Submodule.Quotient.mk ⟨(cA : E)⁻¹ • (f : H), (mem_divLat cA M _).2 (by rw [hcast]; exact f.2.2)⟩
  refine Finite.of_surjective φ fun z => ?_
  obtain ⟨⟨x, hx⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ z
  obtain ⟨f, hf, y, hy, hxy⟩ := hFM _ ((mem_divLat cA M x).1 hx)
  have hfM : f ∈ M := by
    have : f = (cA : 𝓞 E) • x - ((cA * cB : ℕ) : 𝓞 E) • y := by rw [hxy]; abel
    rw [this]
    exact M.sub_mem ((mem_divLat cA M x).1 hx) (M.smul_mem _ hy)
  refine ⟨⟨f, hf, hfM⟩, ?_⟩
  rw [Submodule.Quotient.eq, Submodule.mem_comap]
  show (cA : E)⁻¹ • f - x ∈ mulLat cB M
  refine (mem_mulLat _ M _).2 ⟨-y, M.neg_mem hy, ?_⟩
  have h1 : x = (cA : E)⁻¹ • ((cA : 𝓞 E) • x) := by
    rw [← algebraMap_smul E (cA : 𝓞 E), map_natCast, smul_smul, inv_mul_cancel₀ hA0, one_smul]
  rw [h1, hxy, smul_add, Nat.cast_mul, mul_smul, ← algebraMap_smul E (cA : 𝓞 E) ((cB : 𝓞 E) • y), map_natCast, smul_smul,
    inv_mul_cancel₀ hA0, one_smul, smul_neg]
  abel
end Formalism.L2.Ker
