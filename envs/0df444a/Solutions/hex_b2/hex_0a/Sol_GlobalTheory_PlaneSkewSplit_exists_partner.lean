-- Prove2me | solution 1 for GlobalTheory.PlaneSkewSplit.exists_partner
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:29:28.260554+00:00
-- url     : https://prove2.me/submissions/8acd6cb1-2b2b-4358-8929-6f787c307163

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfDualSkewHermitianLatticeSplitsHyperbolicPlan
import Theorems.hex_43.hex_5d.Thm_Formalism_FrobeniusOrbits_Inertia_algebraMap_smul
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
noncomputable section
open GlobalTheory GlobalTheory.PlaneSkewSplit
variable {F E : Type} [Field F] [Field E] [Algebra F E]
namespace GlobalTheory.PlaneSkewSplit
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (n : ℕ) (φ : (Fin n → E) →ₗ[E] E)
    (L : Submodule (𝓞 E) (Fin n → E)), L.FG → (∃ z ∈ L, φ z ≠ 0) →
    ∃ y₀ : Fin n → E, φ y₀ = 1 ∧ ∀ z ∈ L, φ z • y₀ ∈ L := by
  intro E _ _ n φ L hL hne
  let φO : (Fin n → E) →ₗ[𝓞 E] E := φ.restrictScalars (𝓞 E)
  let I : Submodule (𝓞 E) E := L.map φO
  let If : FractionalIdeal (𝓞 E)⁰ E := ⟨I, FractionalIdeal.isFractional_of_fg (hL.map φO)⟩
  have hIf : ∀ e, e ∈ If ↔ e ∈ I := fun e => Iff.rfl
  have hI0 : If ≠ 0 := by
    intro h
    obtain ⟨z, hz, hφz⟩ := hne
    have hm : φ z ∈ If := (hIf _).2 ⟨z, hz, rfl⟩
    rw [h, FractionalIdeal.mem_zero_iff] at hm
    exact hφz hm
  let T : Submodule (𝓞 E) (Fin n → E) :=
    { carrier := {w | ∀ z ∈ L, φ z • w ∈ L}
      add_mem' := fun {a b} ha hb z hz => by rw [smul_add]; exact L.add_mem (ha z hz) (hb z hz)
      zero_mem' := fun z _ => by rw [smul_zero]; exact L.zero_mem
      smul_mem' := fun c w hw z hz => by rw [smul_comm]; exact L.smul_mem c (hw z hz) }
  have hle : ((If⁻¹ : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) * I ≤ T.map φO := by
    rw [Submodule.mul_le]
    intro m hm e he
    obtain ⟨z', hz', rfl⟩ := he
    refine ⟨m • z', ?_, ?_⟩
    · intro z hz
      have h1 := (FractionalIdeal.mem_inv_iff hI0).1 hm (φ z) ((hIf _).2 ⟨z, hz, rfl⟩)
      obtain ⟨a, ha⟩ := (FractionalIdeal.mem_one_iff _).1 h1
      have : φ z • m • z' = a • z' := by
        rw [smul_smul, mul_comm, ← ha, algebraMap_smul]
      rw [this]
      exact L.smul_mem a hz'
    · show φ (m • z') = m * φ z'
      rw [map_smul, smul_eq_mul]
  have h1 : (1 : E) ∈ ((If⁻¹ : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) * I := by
    have : ((If⁻¹ * If : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) = ((If⁻¹ : FractionalIdeal (𝓞 E)⁰ E) : Submodule (𝓞 E) E) * I :=
      FractionalIdeal.coe_mul _ _
    rw [← this, inv_mul_cancel₀ hI0]
    exact (FractionalIdeal.mem_one_iff _).2 ⟨1, map_one _⟩
  obtain ⟨y₀, hy₀T, hy₀⟩ := hle h1
  exact ⟨y₀, hy₀, hy₀T⟩
end GlobalTheory.PlaneSkewSplit
